import ShannonInvestigations.CubicDeletion.ChannelRate

/-!
# `χ²`-Mutual Information, Exact Finite-Horizon Collision Identity, and Quenched-Mask Jensen

Establishes:
1. `chi2MI_nonneg` and `chi2MI_id_eq_support_card_sub_one`.
2. `chi2_collision_identity`: exact backward-induction proof of Sun Theorem 2(a) on finite
   `(Fin N → α) × (Fin m → β)` for strictly monotone masks `t, t' : Fin m → Fin N`.
3. `quenched_mask_jensen`: pure finite-sum quenched-mask Jensen inequality bounding
   `KL_nats (jointLaw PX W P_mask) (prodLaw PX W)` by
   `∑ tstar, P_mask tstar * Real.log (W_mask tstar)`.
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators

/-! ### Part 1: Basic Properties of `chi2MI` -/

/-- `χ²`-mutual information is always nonnegative for any `(PX, W)`. -/
theorem chi2MI_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W) :
    0 ≤ chi2MI PX W := by
  unfold chi2MI
  rw [sub_nonneg, Finset.sum_comm]
  calc (1 : ℝ) = ∑ y : β, PY PX W y := (PY_isProb hPX hW).2.symm
    _ ≤ ∑ y : β, ∑ x : α, PX x * (W x y) ^ 2 / PY PX W y := by
        refine Finset.sum_le_sum fun y _ => ?_
        rcases eq_or_lt_of_le (PY_nonneg hPX hW y) with hy0 | hy_pos
        · rw [← hy0]
          exact Finset.sum_nonneg fun x _ =>
            div_nonneg (mul_nonneg (hPX.1 x) (sq_nonneg _)) le_rfl
        · rw [← Finset.sum_div, le_div_iff₀ hy_pos]
          have hvar : 0 ≤ ∑ x : α, PX x * (W x y - PY PX W y) ^ 2 :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) (sq_nonneg _)
          have hexp :
              (∑ x : α, PX x * (W x y - PY PX W y) ^ 2) =
                (∑ x : α, PX x * (W x y) ^ 2) - (PY PX W y) ^ 2 := by
            have h1 : ∀ x : α,
                PX x * (W x y - PY PX W y) ^ 2 =
                  PX x * (W x y) ^ 2 - 2 * PY PX W y * (PX x * W x y) +
                    (PY PX W y) ^ 2 * PX x := fun x => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            change (∑ x : α, PX x * (W x y) ^ 2) - 2 * PY PX W y * PY PX W y +
              (PY PX W y) ^ 2 * ∑ x : α, PX x = _
            rw [hPX.2]
            ring
          nlinarith

/-- For the noiseless identity channel, `I_{χ²}(PX, id) = |supp(PX)| - 1`. -/
theorem chi2MI_id_eq_support_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    (PX : α → ℝ) (_hPX : IsProb PX) :
    chi2MI PX idChannel =
      ((Finset.univ.filter (fun x : α => PX x ≠ 0)).card : ℝ) - 1 := by
  have hPY : ∀ y : α, PY PX idChannel y = PX y := by
    intro y
    unfold PY idChannel
    have h1 : ∀ x : α, PX x * (if x = y then (1 : ℝ) else 0) = if x = y then PX x else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [h1]
    simp
  unfold chi2MI
  congr 1
  have hinner : ∀ x : α,
      (∑ y : α, PX x * (idChannel x y) ^ 2 / PY PX idChannel y) =
        if PX x ≠ 0 then (1 : ℝ) else 0 := by
    intro x
    simp_rw [hPY]
    have h1 : ∀ y : α,
        PX x * (idChannel x y) ^ 2 / PX y = if y = x then PX x / PX x else 0 := by
      intro y
      unfold idChannel
      by_cases h : y = x
      · subst h; simp
      · have h' : x ≠ y := Ne.symm h; simp [h, h']
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hx : PX x = 0
    · simp [hx]
    · simp [hx]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

/-! ### Part 2: Exact Finite-Horizon `χ²` Collision Identity (Sun Theorem 2(a)) -/

/-- Equivalence isolating coordinate `k : Fin N` from a tuple `x : Fin N → α`. -/
private def splitAtEquiv {N : ℕ} {α : Type*} (k : Fin N) :
    (Fin N → α) ≃ α × (↥(Finset.univ.erase k) → α) where
  toFun x := (x k, fun i => x i.1)
  invFun p i := if h : i = k then p.1 else p.2 ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
  left_inv x := by
    funext i
    by_cases h : i = k <;> simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i i
      have hne : i.1 ≠ k := (Finset.mem_erase.mp i.2).1
      simp [hne]

private lemma prod_splitAtEquiv_symm {N : ℕ} {α : Type*} (k : Fin N)
    (f : α → ℝ) (a : α) (xrest : ↥(Finset.univ.erase k) → α) :
    (∏ i : Fin N, f ((splitAtEquiv k).symm (a, xrest) i)) =
      f a * ∏ i : ↥(Finset.univ.erase k), f (xrest i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · simp [splitAtEquiv]
  · rw [← Finset.prod_coe_sort (Finset.univ.erase k)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne : i.1 ≠ k := (Finset.mem_erase.mp i.2).1
    simp [splitAtEquiv, hne]

/-- Exact finite-horizon `χ²` collision identity (Sun Theorem 2(a)):
for strictly monotone `t, t' : Fin m → Fin N`,
`E_{X^N} ∑_{y^m} ∏_j W(X_{t_j}, y_j) W(X_{t'_j}, y_j) / P_Y(y_j) = (1 + I_{χ²})^{|j : t_j = t'_j|}`. -/
theorem chi2_collision_identity {α β : Type*} [Fintype α] [Fintype β]
    {N m : ℕ} (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (t t' : Fin m → Fin N) (ht : StrictMono t) (ht' : StrictMono t') :
    ∑ x : Fin N → α, ∑ y : Fin m → β,
      (∏ i : Fin N, PX (x i)) *
        (∏ j : Fin m, W (x (t j)) (y j) * W (x (t' j)) (y j) / PY PX W (y j)) =
      (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t j = t' j)).card := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Finset.filter_empty, Finset.card_empty, pow_zero]
    simp_rw [Fintype.sum_unique]
    exact hPX.prod_sum_eq_one N
  | succ m ih =>
    let t_init : Fin m → Fin N := fun j => t j.castSucc
    let t'_init : Fin m → Fin N := fun j => t' j.castSucc
    have ht_init : StrictMono t_init := fun i j hij => ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have ht'_init : StrictMono t'_init := fun i j hij => ht' (Fin.castSucc_lt_castSucc_iff.mpr hij)
    let k : Fin N := t (Fin.last m)
    let k' : Fin N := t' (Fin.last m)
    let kmax : Fin N := max k k'
    have ht_lt : ∀ j : Fin m, t_init j ≠ kmax := fun j =>
      ne_of_lt (lt_of_lt_of_le (ht (Fin.castSucc_lt_last j)) (le_max_left k k'))
    have ht'_lt : ∀ j : Fin m, t'_init j ≠ kmax := fun j =>
      ne_of_lt (lt_of_lt_of_le (ht' (Fin.castSucc_lt_last j)) (le_max_right k k'))
    -- Split `y : Fin (m + 1) → β` into `(y_init, y_last)` via `Fin.snocEquiv`
    have hsplit_y : ∀ x : Fin N → α,
        (∑ y : Fin (m + 1) → β,
          (∏ i : Fin N, PX (x i)) *
            (∏ j : Fin (m + 1), W (x (t j)) (y j) * W (x (t' j)) (y j) / PY PX W (y j))) =
        (∏ i : Fin N, PX (x i)) *
          (∑ y_init : Fin m → β,
            ∏ j : Fin m, W (x (t_init j)) (y_init j) * W (x (t'_init j)) (y_init j) /
              PY PX W (y_init j)) *
          (∑ b : β, W (x k) b * W (x k') b / PY PX W b) := by
      intro x
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      let eY : (Fin m → β) × β ≃ (Fin (m + 1) → β) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun y => (Fin.init y, y (Fin.last m))
          left_inv := fun ⟨yi, b⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun y => by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [Fin.snoc_last]
            · intro i; simp [Fin.init, Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y_init _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [eY, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, t_init, t'_init, k, k']
    simp_rw [hsplit_y]
    -- Isolate `x kmax` using `splitAtEquiv kmax`
    rw [← Equiv.sum_comp (splitAtEquiv kmax).symm, Fintype.sum_prod_type_right]
    let initProd : (↥(Finset.univ.erase kmax) → α) → ℝ := fun xrest =>
      ∑ y_init : Fin m → β,
        ∏ j : Fin m,
          W (xrest ⟨t_init j, Finset.mem_erase.mpr ⟨ht_lt j, Finset.mem_univ _⟩⟩) (y_init j) *
            W (xrest ⟨t'_init j, Finset.mem_erase.mpr ⟨ht'_lt j, Finset.mem_univ _⟩⟩) (y_init j) /
            PY PX W (y_init j)
    have hinit_indep : ∀ (xrest : ↥(Finset.univ.erase kmax) → α) (a : α),
        (∑ y_init : Fin m → β,
          ∏ j : Fin m,
            W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
              W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
              PY PX W (y_init j)) =
        initProd xrest := by
      intro xrest a
      refine Finset.sum_congr rfl fun y_init _ => Finset.prod_congr rfl fun j _ => ?_
      simp [splitAtEquiv, ht_lt j, ht'_lt j]
    -- Reassembly lemma: `∑ xrest, (∏ i, PX (xrest i)) * initProd xrest = (1 + I2)^card_init`
    have hreassemble :
        (∑ xrest : ↥(Finset.univ.erase kmax) → α,
          (∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) =
        (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t_init j = t'_init j)).card := by
      rw [← ih t_init t'_init ht_init ht'_init]
      rw [← Equiv.sum_comp (splitAtEquiv kmax).symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun xrest _ => ?_
      have h1 : ∀ a : α,
          (∑ y_init : Fin m → β,
            (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
              (∏ j : Fin m,
                W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                  W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                  PY PX W (y_init j))) =
          PX a * ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by
        intro a
        rw [← Finset.mul_sum, prod_splitAtEquiv_symm, hinit_indep]
        ring
      simp_rw [h1, ← Finset.sum_mul, hPX.2, one_mul]
    -- Compute the filter card on `Fin (m + 1)` vs `Fin m`
    have hcard_split :
        (Finset.univ.filter (fun j : Fin (m + 1) => t j = t' j)).card =
          (Finset.univ.filter (fun j : Fin m => t_init j = t'_init j)).card +
            if k = k' then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    -- Split into collision (`k = k'`) vs non-collision (`k ≠ k'`)
    by_cases hkk : k = k'
    · have hkmax_eq : kmax = k := by simp [kmax, hkk]
      have hinner : ∀ xrest : ↥(Finset.univ.erase kmax) → α,
          (∑ a : α,
            (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
              (∑ y_init : Fin m → β,
                ∏ j : Fin m,
                  W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                    W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                    PY PX W (y_init j)) *
              (∑ b : β,
                W ((splitAtEquiv kmax).symm (a, xrest) k) b *
                  W ((splitAtEquiv kmax).symm (a, xrest) k') b / PY PX W b)) =
          (1 + chi2MI PX W) * ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by
        intro xrest
        have hstep : ∀ a : α,
            (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
              (∑ y_init : Fin m → β,
                ∏ j : Fin m,
                  W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                    W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                    PY PX W (y_init j)) *
              (∑ b : β,
                W ((splitAtEquiv kmax).symm (a, xrest) k) b *
                  W ((splitAtEquiv kmax).symm (a, xrest) k') b / PY PX W b) =
            (∑ b : β, PX a * (W a b) ^ 2 / PY PX W b) *
              ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by
          intro a
          rw [prod_splitAtEquiv_symm, hinit_indep]
          have hxk : (splitAtEquiv kmax).symm (a, xrest) k = a := by
            simp [splitAtEquiv, hkmax_eq]
          have hxk' : (splitAtEquiv kmax).symm (a, xrest) k' = a := by
            rw [← hkk]; exact hxk
          rw [hxk, hxk']
          have hsum_b : PX a * (∑ b : β, W a b * W a b / PY PX W b) =
              ∑ b : β, PX a * (W a b) ^ 2 / PY PX W b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          calc (PX a * ∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest *
                ∑ b : β, W a b * W a b / PY PX W b
              = (PX a * ∑ b : β, W a b * W a b / PY PX W b) *
                ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by ring
            _ = _ := by rw [hsum_b]
        simp_rw [hstep, ← Finset.sum_mul]
        congr 1
        unfold chi2MI
        ring
      simp_rw [hinner, ← Finset.mul_sum, hreassemble, hcard_split]
      simp only [hkk, ↓reduceIte, pow_succ]
      ring
    · -- Non-collision: `k ≠ k'`, so one of `k, k'` equals `kmax` and the other is strictly smaller
      have hinner : ∀ xrest : ↥(Finset.univ.erase kmax) → α,
          (∑ a : α,
            (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
              (∑ y_init : Fin m → β,
                ∏ j : Fin m,
                  W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                    W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                    PY PX W (y_init j)) *
              (∑ b : β,
                W ((splitAtEquiv kmax).symm (a, xrest) k) b *
                  W ((splitAtEquiv kmax).symm (a, xrest) k') b / PY PX W b)) =
          (∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest := by
        intro xrest
        -- Helper lemma for the single-step cancellation when one side is `a` and the other is `x0`
        have hcancel : ∀ x0 : α, PX x0 ≠ 0 →
            (∑ a : α, PX a * ∑ b : β, W a b * W x0 b / PY PX W b) = 1 := by
          intro x0 hx0
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hb : ∀ b : β,
              (∑ a : α, PX a * (W a b * W x0 b / PY PX W b)) = W x0 b := by
            intro b
            have hfac : ∀ a : α,
                PX a * (W a b * W x0 b / PY PX W b) =
                  (PX a * W a b) * (W x0 b / PY PX W b) := fun a => by ring
            simp_rw [hfac, ← Finset.sum_mul]
            change PY PX W b * (W x0 b / PY PX W b) = W x0 b
            by_cases hpy : PY PX W b = 0
            · rw [hpy, zero_mul, W_eq_zero_of_PY_eq_zero hPX hW hx0 hpy]
            · field_simp
          simp_rw [hb]
          exact (hW x0).2
        rcases lt_or_gt_of_ne hkk with hlt | hgt
        · -- `k < k'`, so `kmax = k'` and `k ≠ kmax`
          have hkmax_eq : kmax = k' := max_eq_right hlt.le
          have hk_ne : k ≠ kmax := by rw [hkmax_eq]; exact hkk
          let k_sub : ↥(Finset.univ.erase kmax) := ⟨k, Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩⟩
          by_cases hpx : PX (xrest k_sub) = 0
          · have hprod0 : (∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k_sub) hpx
            rw [hprod0, zero_mul]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [prod_splitAtEquiv_symm, hprod0]; ring
          · have hstep : ∀ a : α,
                (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
                  (∑ y_init : Fin m → β,
                    ∏ j : Fin m,
                      W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                        W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                        PY PX W (y_init j)) *
                  (∑ b : β,
                    W ((splitAtEquiv kmax).symm (a, xrest) k) b *
                      W ((splitAtEquiv kmax).symm (a, xrest) k') b / PY PX W b) =
                (PX a * ∑ b : β, W a b * W (xrest k_sub) b / PY PX W b) *
                  ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by
              intro a
              rw [prod_splitAtEquiv_symm, hinit_indep]
              have hxk' : (splitAtEquiv kmax).symm (a, xrest) k' = a := by
                simp [splitAtEquiv, hkmax_eq]
              have hxk : (splitAtEquiv kmax).symm (a, xrest) k = xrest k_sub := by
                simp [splitAtEquiv, hk_ne, k_sub]
              rw [hxk, hxk']
              have hcomm : (∑ b : β, W (xrest k_sub) b * W a b / PY PX W b) =
                  ∑ b : β, W a b * W (xrest k_sub) b / PY PX W b :=
                Finset.sum_congr rfl fun b _ => by ring
              rw [hcomm]
              ring
            simp_rw [hstep, ← Finset.sum_mul, hcancel (xrest k_sub) hpx, one_mul]
        · -- `k' < k`, so `kmax = k` and `k' ≠ kmax`
          have hkmax_eq : kmax = k := max_eq_left hgt.le
          have hk'_ne : k' ≠ kmax := by rw [hkmax_eq]; exact Ne.symm hkk
          let k'_sub : ↥(Finset.univ.erase kmax) :=
            ⟨k', Finset.mem_erase.mpr ⟨hk'_ne, Finset.mem_univ k'⟩⟩
          by_cases hpx : PX (xrest k'_sub) = 0
          · have hprod0 : (∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k'_sub) hpx
            rw [hprod0, zero_mul]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [prod_splitAtEquiv_symm, hprod0]; ring
          · have hstep : ∀ a : α,
                (∏ i : Fin N, PX ((splitAtEquiv kmax).symm (a, xrest) i)) *
                  (∑ y_init : Fin m → β,
                    ∏ j : Fin m,
                      W ((splitAtEquiv kmax).symm (a, xrest) (t_init j)) (y_init j) *
                        W ((splitAtEquiv kmax).symm (a, xrest) (t'_init j)) (y_init j) /
                        PY PX W (y_init j)) *
                  (∑ b : β,
                    W ((splitAtEquiv kmax).symm (a, xrest) k) b *
                      W ((splitAtEquiv kmax).symm (a, xrest) k') b / PY PX W b) =
                (PX a * ∑ b : β, W a b * W (xrest k'_sub) b / PY PX W b) *
                  ((∏ i : ↥(Finset.univ.erase kmax), PX (xrest i)) * initProd xrest) := by
              intro a
              rw [prod_splitAtEquiv_symm, hinit_indep]
              have hxk : (splitAtEquiv kmax).symm (a, xrest) k = a := by
                simp [splitAtEquiv, hkmax_eq]
              have hxk' : (splitAtEquiv kmax).symm (a, xrest) k' = xrest k'_sub := by
                simp [splitAtEquiv, hk'_ne, k'_sub]
              rw [hxk, hxk']
              ring
            simp_rw [hstep, ← Finset.sum_mul, hcancel (xrest k'_sub) hpx, one_mul]
      simp_rw [hinner, hreassemble, hcard_split]
      simp only [hkk, ite_false, add_zero]

/-! ### Part 3: Quenched-Mask Jensen Inequality -/

/-- Pure finite-sum Jensen inequality for `Real.log`: for any finite probability distribution `p`
and nonnegative function `f` with `∑ p i * f i > 0`, `∑_{p i ≠ 0} p i * log (f i) ≤ log (∑ p i * f i)`. -/
lemma sum_mul_log_le_log_sum {ι : Type*} [Fintype ι] {p f : ι → ℝ}
    (hp : IsProb p) (hf : ∀ i, p i ≠ 0 → 0 < f i) :
    (∑ i : ι, if p i = 0 then 0 else p i * Real.log (f i)) ≤
      Real.log (∑ i : ι, p i * f i) := by
  let c : ℝ := ∑ i : ι, p i * f i
  have hc_pos : 0 < c := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, p i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : ι, p i = 0 := Finset.sum_eq_zero fun i _ => h i
      linarith [hp.2]
    have hp0 : 0 < p i₀ := lt_of_le_of_ne (hp.1 i₀) (Ne.symm hi₀)
    have hf0 : 0 < f i₀ := hf i₀ hi₀
    calc 0 < p i₀ * f i₀ := mul_pos hp0 hf0
      _ ≤ ∑ i : ι, p i * f i := Finset.single_le_sum (f := fun i : ι => p i * f i) (fun i _ => by
          by_cases hpi : p i = 0
          · simp [hpi]
          · exact mul_nonneg (hp.1 i) (hf i hpi).le) (Finset.mem_univ i₀)
  have hpoint : ∀ i : ι,
      (if p i = 0 then 0 else p i * Real.log (f i)) ≤
        p i * (Real.log c - 1) + (p i * f i) / c := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · simp only [hpi, ↓reduceIte]
      have hfi : 0 < f i := hf i hpi
      have hlog : Real.log (f i / c) ≤ f i / c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hfi hc_pos)
      rw [Real.log_div hfi.ne' hc_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hp.1 i)
      have hr : p i * (f i / c - 1) = (p i * f i) / c - p i := by ring
      linarith
  calc (∑ i : ι, if p i = 0 then 0 else p i * Real.log (f i))
      ≤ ∑ i : ι, (p i * (Real.log c - 1) + (p i * f i) / c) :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = (∑ i : ι, p i) * (Real.log c - 1) + (∑ i : ι, p i * f i) / c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    _ = Real.log c := by
        rw [hp.2, one_mul]
        change Real.log c - 1 + c / c = Real.log c
        rw [div_self hc_pos.ne']
        ring

/-- Quenched-mask Jensen inequality (pure finite sums, zero `MeasureTheory`):
for any `P_mask` supported on strictly monotone maps `Fin m → Fin N`,
`KL_nats (jointLaw PX W P_mask) (prodLaw PX W) ≤ ∑ tstar, P_mask tstar * log (W_mask tstar)`. -/
theorem quenched_mask_jensen {α β : Type*} [Fintype α] [Fintype β]
    {N m : ℕ} (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (P_mask : (Fin m → Fin N) → ℝ) (hP_mask : IsProb P_mask)
    (h_mono : ∀ t, P_mask t ≠ 0 → StrictMono t) :
    KL_nats (jointLaw PX W P_mask) (prodLaw PX W) ≤
      ∑ tstar : Fin m → Fin N, P_mask tstar *
        Real.log (∑ t : Fin m → Fin N, P_mask t *
          (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) := by
  let J := jointLaw PX W P_mask
  let Q := prodLaw (M := N) (ℓ := m) PX W
  let p_t (tstar : Fin m → Fin N) (xy : (Fin N → α) × (Fin m → β)) : ℝ :=
    (∏ i : Fin N, PX (xy.1 i)) * ∏ j : Fin m, W (xy.1 (tstar j)) (xy.2 j)
  have hp_t_isProb : ∀ tstar : Fin m → Fin N, IsProb (p_t tstar) := by
    intro tstar
    refine ⟨fun xy => mul_nonneg (hPX.prod_nonneg xy.1)
      (Finset.prod_nonneg fun j _ => (hW _).1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin N → α,
        (∑ y : Fin m → β, p_t tstar (x, y)) = ∏ i : Fin N, PX (x i) := by
      intro x
      simp only [p_t, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (j : Fin m) (b : β) => W (x (tstar j)) b)]
      simp_rw [fun j => (hW (x (tstar j))).2, Finset.prod_const_one, mul_one]
    simp_rw [hinner]
    exact hPX.prod_sum_eq_one N
  have hJ_eq : ∀ xy, J xy = ∑ tstar : Fin m → Fin N, P_mask tstar * p_t tstar xy := by
    intro xy
    simp only [J, jointLaw, p_t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tstar _ => by ring
  -- Expand `KL_nats J Q` by substituting `J xy = ∑ tstar, P_mask tstar * p_t tstar xy`
  have hKL_expand : KL_nats J Q =
      ∑ tstar : Fin m → Fin N, P_mask tstar *
        ∑ xy : (Fin N → α) × (Fin m → β),
          if p_t tstar xy = 0 then 0 else p_t tstar xy * Real.log (J xy / Q xy) := by
    unfold KL_nats
    have h1 : ∀ xy : (Fin N → α) × (Fin m → β),
        (if J xy = 0 then 0 else J xy * Real.log (J xy / Q xy)) =
        ∑ tstar : Fin m → Fin N,
          P_mask tstar * (if p_t tstar xy = 0 then 0 else p_t tstar xy * Real.log (J xy / Q xy)) := by
      intro xy
      by_cases hJ0 : J xy = 0
      · simp only [hJ0, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun tstar _ => ?_
        by_cases hpm : P_mask tstar = 0
        · simp [hpm]
        · have hpt0 : p_t tstar xy = 0 := by
            by_contra hne
            have hpm_pos : 0 < P_mask tstar := lt_of_le_of_ne (hP_mask.1 tstar) (Ne.symm hpm)
            have hpt_pos : 0 < p_t tstar xy :=
              lt_of_le_of_ne ((hp_t_isProb tstar).1 xy) (Ne.symm hne)
            have hJ_pos : 0 < J xy := by
              rw [hJ_eq]
              calc 0 < P_mask tstar * p_t tstar xy := mul_pos hpm_pos hpt_pos
                _ ≤ ∑ t : Fin m → Fin N, P_mask t * p_t t xy :=
                    Finset.single_le_sum
                      (fun t _ => mul_nonneg (hP_mask.1 t) ((hp_t_isProb t).1 xy))
                      (Finset.mem_univ tstar)
            linarith
          simp [hpt0]
      · simp only [hJ0, ↓reduceIte]
        rw [hJ_eq xy, Finset.sum_mul]
        refine Finset.sum_congr rfl fun tstar _ => ?_
        by_cases hpt : p_t tstar xy = 0
        · simp [hpt]
        · simp only [hpt, ↓reduceIte]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tstar _ => by rw [← Finset.mul_sum]
  rw [hKL_expand]
  refine Finset.sum_le_sum fun tstar _ => ?_
  by_cases hpm : P_mask tstar = 0
  · simp [hpm]
  · have hpm_pos : 0 < P_mask tstar := lt_of_le_of_ne (hP_mask.1 tstar) (Ne.symm hpm)
    refine mul_le_mul_of_nonneg_left ?_ hpm_pos.le
    have htstar_mono : StrictMono tstar := h_mono tstar hpm
    -- Check positivity of `J xy / Q xy` whenever `p_t tstar xy ≠ 0`
    have hratio_pos : ∀ xy : (Fin N → α) × (Fin m → β), p_t tstar xy ≠ 0 → 0 < J xy / Q xy := by
      rintro ⟨x, y⟩ hpt_ne
      have hpt_pos : 0 < p_t tstar (x, y) :=
        lt_of_le_of_ne ((hp_t_isProb tstar).1 (x, y)) (Ne.symm hpt_ne)
      have hJ_pos : 0 < J (x, y) := by
        rw [hJ_eq]
        calc 0 < P_mask tstar * p_t tstar (x, y) := mul_pos hpm_pos hpt_pos
          _ ≤ ∑ t : Fin m → Fin N, P_mask t * p_t t (x, y) :=
              Finset.single_le_sum
                (fun t _ => mul_nonneg (hP_mask.1 t) ((hp_t_isProb t).1 (x, y)))
                (Finset.mem_univ tstar)
      have hPX_pos : 0 < ∏ i : Fin N, PX (x i) := by
        by_contra hle
        have h0 : ∏ i : Fin N, PX (x i) = 0 := le_antisymm (not_lt.mp hle) (hPX.prod_nonneg x)
        simp [p_t, h0] at hpt_ne
      have hW_pos : 0 < ∏ j : Fin m, W (x (tstar j)) (y j) := by
        by_contra hle
        have h0 : ∏ j : Fin m, W (x (tstar j)) (y j) = 0 :=
          le_antisymm (not_lt.mp hle) (Finset.prod_nonneg fun j _ => (hW _).1 _)
        simp [p_t, h0] at hpt_ne
      have hPY_pos : 0 < ∏ j : Fin m, PY PX W (y j) := by
        refine Finset.prod_pos fun j _ => ?_
        have hxi_pos : 0 < PX (x (tstar j)) := by
          by_contra hle
          have h0 : PX (x (tstar j)) = 0 := le_antisymm (not_lt.mp hle) (hPX.1 _)
          have hp0 : ∏ i : Fin N, PX (x i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (tstar j)) h0
          linarith
        have hwj_pos : 0 < W (x (tstar j)) (y j) := by
          by_contra hle
          have h0 : W (x (tstar j)) (y j) = 0 := le_antisymm (not_lt.mp hle) ((hW _).1 _)
          have hp0 : ∏ j' : Fin m, W (x (tstar j')) (y j') = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) h0
          linarith
        exact PY_pos_of_mul_pos hPX hW hxi_pos hwj_pos
      exact div_pos hJ_pos (mul_pos hPX_pos hPY_pos)
    -- Apply finite log-Jensen to `p_t tstar` and `f := fun xy => J xy / Q xy`
    have hjensen := sum_mul_log_le_log_sum (hp_t_isProb tstar) hratio_pos
    -- Evaluate `∑ xy, p_t tstar xy * (J xy / Q xy)` via `chi2_collision_identity`
    have hsum_eq : (∑ xy : (Fin N → α) × (Fin m → β), p_t tstar xy * (J xy / Q xy)) =
        ∑ t : Fin m → Fin N, P_mask t *
          (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card := by
      have hterm : ∀ xy : (Fin N → α) × (Fin m → β),
          p_t tstar xy * (J xy / Q xy) =
          ∑ t : Fin m → Fin N, P_mask t *
            ((∏ i : Fin N, PX (xy.1 i)) *
              (∏ j : Fin m, W (xy.1 (t j)) (xy.2 j) * W (xy.1 (tstar j)) (xy.2 j) /
                PY PX W (xy.2 j))) := by
        rintro ⟨x, y⟩
        by_cases hpt0 : p_t tstar (x, y) = 0
        · rw [hpt0, zero_mul]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          have hzero : (∏ i : Fin N, PX (x i)) * (∏ j : Fin m, W (x (tstar j)) (y j)) = 0 := hpt0
          have hr : (∏ i : Fin N, PX (x i)) *
              (∏ j : Fin m, W (x (t j)) (y j) * W (x (tstar j)) (y j) / PY PX W (y j)) =
              ((∏ i : Fin N, PX (x i)) * ∏ j : Fin m, W (x (tstar j)) (y j)) *
                (∏ j : Fin m, W (x (t j)) (y j) / PY PX W (y j)) := by
            have hp1 : (∏ j : Fin m, W (x (t j)) (y j) * W (x (tstar j)) (y j) / PY PX W (y j)) =
                (∏ j : Fin m, W (x (tstar j)) (y j)) *
                  ∏ j : Fin m, W (x (t j)) (y j) / PY PX W (y j) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => by ring
            rw [hp1]; ring
          rw [hr, hzero, zero_mul, mul_zero]
        · have hPX_ne : (∏ i : Fin N, PX (x i)) ≠ 0 := by
            intro h0; apply hpt0; simp [p_t, h0]
          have hW_ne : (∏ j : Fin m, W (x (tstar j)) (y j)) ≠ 0 := by
            intro h0; apply hpt0; simp [p_t, h0]
          have hPY_ne : (∏ j : Fin m, PY PX W (y j)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
            have hxi : 0 < PX (x (tstar j)) := by
              have hne : PX (x (tstar j)) ≠ 0 := fun h0 =>
                hPX_ne (Finset.prod_eq_zero (Finset.mem_univ (tstar j)) h0)
              exact lt_of_le_of_ne (hPX.1 _) (Ne.symm hne)
            have hwj : 0 < W (x (tstar j)) (y j) := by
              have hne : W (x (tstar j)) (y j) ≠ 0 := fun h0 =>
                hW_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
              exact lt_of_le_of_ne ((hW _).1 _) (Ne.symm hne)
            exact (PY_pos_of_mul_pos hPX hW hxi hwj).ne'
          simp only [p_t, J, Q, jointLaw, prodLaw]
          rw [mul_div_mul_left _ _ hPX_ne, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hprod_eq :
              (∏ j : Fin m, W (x (t j)) (y j) * W (x (tstar j)) (y j) / PY PX W (y j)) =
              (∏ j : Fin m, W (x (tstar j)) (y j)) *
                (∏ j : Fin m, W (x (t j)) (y j)) / (∏ j : Fin m, PY PX W (y j)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun j _ => by ring
          rw [hprod_eq]
          ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      by_cases ht0 : P_mask t = 0
      · simp [ht0]
      · congr 1
        exact chi2_collision_identity PX W hPX hW t tstar (h_mono t ht0) htstar_mono
    rwa [hsum_eq] at hjensen

end ShannonInvestigations.CubicDeletionRate
