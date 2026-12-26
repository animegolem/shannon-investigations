import ShannonInvestigations.CubicDeletion.ChannelRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Matched-Filter Donsker–Varadhan Engine (`SI-07d`, Parts 1–2)

Self-contained finite-space proofs of:
1. Symmetric-interval Hoeffding's lemma (`hoeffding_lemma_finite`) via `exp`-convexity and
   `cosh z ≤ exp (z^2 / 2)`.
2. Finite Donsker–Varadhan variational inequality (`donsker_varadhan_finite`) and Gibbs
   nonnegativity (`kl_nats_nonneg`).
3. Single-coordinate Matched-Filter DV lower bound (`matched_filter_dv_single_coord`, `ℓ = 1`).
4. Product-KL superadditivity (`kl_product_superadditive`) and the exact injective `Y`-marginal
   product identity (`jointLaw_y_marginal_eq_prod`).
5. Multi-coordinate Matched-Filter DV lower bound (`matched_filter_dv_lower_bound`).

Zero `sorry`, zero `MeasureTheory`, pure finite sums.
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators

/-! ### Part 1: Basic Finite-Probability Helpers -/

lemma isProb_pi {α : Type*} [Fintype α] {M : ℕ} {PX : α → ℝ} (hPX : IsProb PX) :
    IsProb (fun x : Fin M → α => ∏ i : Fin M, PX (x i)) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hPX.1 (x i), ?_⟩
  rw [← Fintype.prod_sum (fun (_ : Fin M) (a : α) => PX a)]
  simp [hPX.2]

lemma isProb_PY {α β : Type*} [Fintype α] [Fintype β] {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) :
    IsProb (PY PX W) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) ((hW x).1 y), ?_⟩
  unfold PY
  rw [Finset.sum_comm]
  have h1 : ∀ x : α, ∑ y : β, PX x * W x y = PX x := fun x => by
    rw [← Finset.mul_sum, (hW x).2, mul_one]
  simp_rw [h1]
  exact hPX.2

lemma isProb_prod {α β : Type*} [Fintype α] [Fintype β] {P : α → ℝ} {Q : β → ℝ}
    (hP : IsProb P) (hQ : IsProb Q) :
    IsProb (fun ab : α × β => P ab.1 * Q ab.2) := by
  refine ⟨fun ab => mul_nonneg (hP.1 ab.1) (hQ.1 ab.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hQ.2, mul_one]
  exact hP.2

lemma sum_pi_eval {α : Type*} [Fintype α] {M : ℕ} {PX : α → ℝ} (hPX : IsProb PX)
    (t : Fin M) (F : α → ℝ) :
    ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * F (x t) = ∑ a : α, PX a * F a := by
  let H : Fin M → α → ℝ := fun i a => if i = t then PX a * F a else PX a
  have hprod : ∀ x : Fin M → α, (∏ i : Fin M, PX (x i)) * F (x t) = ∏ i : Fin M, H i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => PX (x i)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun i => H i (x i)) (Finset.mem_univ t)]
    have hrest :
        ∏ i ∈ Finset.univ.erase t, H i (x i) = ∏ i ∈ Finset.univ.erase t, PX (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [H, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [H, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum H, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  have hrest : ∏ i ∈ Finset.univ.erase t, ∑ a : α, H i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ t := (Finset.mem_erase.mp hi).1
    simp [H, hne, hPX.2]
  rw [hrest, mul_one]
  simp [H]

lemma sum_pi_eval_two {α : Type*} [Fintype α] {M : ℕ} {PX : α → ℝ} (hPX : IsProb PX)
    {s t : Fin M} (hst : s ≠ t) (F G : α → ℝ) :
    ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (F (x s) * G (x t)) =
      (∑ a : α, PX a * F a) * (∑ b : α, PX b * G b) := by
  let H : Fin M → α → ℝ := fun i a =>
    if i = s then PX a * F a else if i = t then PX a * G a else PX a
  have hprod :
      ∀ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (F (x s) * G (x t)) = ∏ i : Fin M, H i (x i) := by
    intro x
    have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => PX (x i)) (Finset.mem_univ s),
      ← Finset.mul_prod_erase (Finset.univ.erase s) (fun i => PX (x i)) ht_mem,
      ← Finset.mul_prod_erase Finset.univ (fun i => H i (x i)) (Finset.mem_univ s),
      ← Finset.mul_prod_erase (Finset.univ.erase s) (fun i => H i (x i)) ht_mem]
    have hrest :
        ∏ i ∈ (Finset.univ.erase s).erase t, H i (x i) =
          ∏ i ∈ (Finset.univ.erase s).erase t, PX (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [H, his, hit]
    rw [hrest]
    simp only [H, ↓reduceIte, hst.symm]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum H]
  have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase (Finset.univ.erase s) _ ht_mem]
  have hrest : ∏ i ∈ (Finset.univ.erase s).erase t, ∑ a : α, H i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hit : i ≠ t := (Finset.mem_erase.mp hi).1
    have his : i ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [H, his, hit, hPX.2]
  rw [hrest, mul_one]
  simp [H, hst.symm]

/-- Marginalizing `∏ i, PX (x i) * ∏ j, W (x (t j)) (y j)` over `x` yields `∏ j, PY PX W (y j)`
whenever `t : Fin ℓ → Fin M` is injective. -/
lemma sum_pi_prod_injective {α β : Type*} [Fintype α] [Fintype β] {M ℓ : ℕ}
    {PX : α → ℝ} (hPX : IsProb PX) (W : α → β → ℝ)
    {t : Fin ℓ → Fin M} (ht : Function.Injective t) (y : Fin ℓ → β) :
    ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (∏ j : Fin ℓ, W (x (t j)) (y j)) =
      ∏ j : Fin ℓ, PY PX W (y j) := by
  classical
  let H : Fin M → α → ℝ := fun i a =>
    if h : ∃ j : Fin ℓ, t j = i then PX a * W a (y h.choose) else PX a
  have hH_at : ∀ (j : Fin ℓ) (a : α), H (t j) a = PX a * W a (y j) := by
    intro j a
    have hex : ∃ j' : Fin ℓ, t j' = t j := ⟨j, rfl⟩
    simp only [H, hex, ↓reduceDIte]
    have hch : hex.choose = j := ht hex.choose_spec
    rw [hch]
  have hH_out : ∀ {i : Fin M} (a : α), i ∉ Finset.univ.image t → H i a = PX a := by
    intro i a hi
    have hnot : ¬ ∃ j : Fin ℓ, t j = i := by
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_image_of_mem t (Finset.mem_univ j))
    simp [H, hnot]
  have hprod : ∀ x : Fin M → α,
      (∏ i : Fin M, PX (x i)) * (∏ j : Fin ℓ, W (x (t j)) (y j)) = ∏ i : Fin M, H i (x i) := by
    intro x
    let S : Finset (Fin M) := Finset.univ.image t
    rw [← Finset.prod_sdiff (Finset.subset_univ S),
      ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun i => H i (x i))]
    have hout : ∏ i ∈ Finset.univ \ S, H i (x i) = ∏ i ∈ Finset.univ \ S, PX (x i) := by
      refine Finset.prod_congr rfl fun i hi => hH_out (x i) (Finset.mem_sdiff.mp hi).2
    have hin :
        ∏ i ∈ S, H i (x i) =
          (∏ i ∈ S, PX (x i)) * (∏ j : Fin ℓ, W (x (t j)) (y j)) := by
      simp only [S]
      rw [Finset.prod_image (fun a _ b _ hab => ht hab),
        Finset.prod_image (fun a _ b _ hab => ht hab),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => hH_at j (x (t j))
    rw [hout, hin]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum H]
  let S : Finset (Fin M) := Finset.univ.image t
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hout : ∏ i ∈ Finset.univ \ S, ∑ a : α, H i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h1 : ∀ a : α, H i a = PX a := fun a => hH_out a (Finset.mem_sdiff.mp hi).2
    simp_rw [h1]
    exact hPX.2
  rw [hout, one_mul]
  simp only [S]
  rw [Finset.prod_image (fun a _ b _ hab => ht hab)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp_rw [hH_at j]
  rfl

/-- Exact `Y`-marginal product identity under injective mask distributions. -/
theorem jointLaw_y_marginal_eq_prod {α β : Type*} [Fintype α] [Fintype β] {M ℓ : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX)
    (P_mask : (Fin ℓ → Fin M) → ℝ) (hP_mask : IsProb P_mask)
    (h_inj : ∀ t, P_mask t ≠ 0 → Function.Injective t) (y : Fin ℓ → β) :
    ∑ x : Fin M → α, jointLaw PX W P_mask (x, y) = ∏ j : Fin ℓ, PY PX W (y j) := by
  unfold jointLaw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t : Fin ℓ → Fin M,
      ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j)) =
        P_mask t * ∏ j : Fin ℓ, PY PX W (y j) := by
    intro t
    by_cases ht0 : P_mask t = 0
    · simp [ht0]
    · have hpull :
          (∑ x : Fin M → α,
            (∏ i : Fin M, PX (x i)) * (P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j))) =
          P_mask t *
            ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * ∏ j : Fin ℓ, W (x (t j)) (y j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull, sum_pi_prod_injective hPX W (h_inj t ht0) y]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hP_mask.2, one_mul]

lemma isProb_margPos {M ℓ : ℕ} {P_mask : (Fin ℓ → Fin M) → ℝ} (hP_mask : IsProb P_mask)
    (j : Fin ℓ) :
    IsProb (fun t : Fin M => margPos P_mask t j) := by
  refine ⟨fun t => Finset.sum_nonneg fun m _ => by split_ifs <;> [exact hP_mask.1 m; exact le_rfl], ?_⟩
  unfold margPos
  rw [Finset.sum_comm]
  have h1 : ∀ m : Fin ℓ → Fin M, (∑ t : Fin M, if m j = t then P_mask m else 0) = P_mask m := by
    intro m
    simp
  simp_rw [h1]
  exact hP_mask.2

/-! ### Part 2: Symmetric-Interval Hoeffding's Lemma -/

lemma hasDerivAt_cosh_real (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have heq : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_neg u).exp
  convert (h1.add h2).div_const 2 using 1
  ring

lemma hasDerivAt_sinh_real (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have heq : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_neg u).exp
  convert (h1.sub h2).div_const 2 using 1
  ring

lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Elementary inequality `sinh z ≤ z * cosh z` for `z ≥ 0`. -/
lemma sinh_le_mul_cosh_of_nonneg {z : ℝ} (hz : 0 ≤ z) : Real.sinh z ≤ z * Real.cosh z := by
  let g : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * Real.sinh u) u := fun u => by
    have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh u + u * Real.sinh u) u :=
      (hasDerivAt_id u).mul (hasDerivAt_cosh_real u)
    have h2 := h1.sub (hasDerivAt_sinh_real u)
    convert h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hg_deriv u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        exact mul_nonneg hu0 (sinh_nonneg_of_nonneg hu0))
  have h0 : g 0 ≤ g z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Global Gaussian upper bound `cosh z ≤ exp (z^2 / 2)` for all `z : ℝ`. -/
lemma cosh_le_exp_sq_div_two (z : ℝ) : Real.cosh z ≤ Real.exp (z ^ 2 / 2) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 z with hz | hz
    · exact hnonneg z hz
    · have := hnonneg (-z) (neg_nonneg.mpr hz)
      simpa [Real.cosh_neg] using this
  intro u hu
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := fun x => by
    have hpow : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert (hsq.div_const 2).neg using 1
      ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := hpow.exp
    convert hexp.mul (hasDerivAt_cosh_real x) using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hh_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        have hsub : Real.sinh x - x * Real.cosh x ≤ 0 :=
          sub_nonpos.mpr (sinh_le_mul_cosh_of_nonneg hx0)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub)
  have hle : h u ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [h, sq, mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  rw [← mul_assoc, ← Real.exp_add, show u ^ 2 / 2 + -(u * u / 2) = 0 by ring, Real.exp_zero,
    one_mul, mul_one] at hmul
  exact hmul

/-- Finite-space Hoeffding's lemma on symmetric `[-K, K]`. -/
theorem hoeffding_lemma_finite {α : Type*} [Fintype α] (P : α → ℝ) (hP : IsProb P)
    (f : α → ℝ) (K t : ℝ) (hK : 0 ≤ K)
    (hmean : ∑ x : α, P x * f x = 0) (hbdd : ∀ x : α, |f x| ≤ K) :
    ∑ x : α, P x * Real.exp (t * f x) ≤ Real.exp (t ^ 2 * K ^ 2 / 2) := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hf0 : ∀ x : α, f x = 0 := fun x => abs_nonpos_iff.mp (hbdd x)
    simp [hf0, hP.2]
  · have h2K : 0 < 2 * K := by linarith
    have hpt : ∀ x : α,
        Real.exp (t * f x) ≤
          ((K - f x) / (2 * K)) * Real.exp (-(t * K)) +
            ((K + f x) / (2 * K)) * Real.exp (t * K) := by
      intro x
      have habs := abs_le.mp (hbdd x)
      have ha : 0 ≤ (K - f x) / (2 * K) := div_nonneg (by linarith) h2K.le
      have hb : 0 ≤ (K + f x) / (2 * K) := div_nonneg (by linarith) h2K.le
      have hab : (K - f x) / (2 * K) + (K + f x) / (2 * K) = 1 := by
        field_simp; ring
      have hcomb : ((K - f x) / (2 * K)) * (-(t * K)) + ((K + f x) / (2 * K)) * (t * K) =
          t * f x := by
        field_simp; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-(t * K))) (Set.mem_univ (t * K)) ha hb hab
      simpa only [smul_eq_mul, hcomb] using hconv
    have hsum_le :
        ∑ x : α, P x * Real.exp (t * f x) ≤
          ∑ x : α, P x *
            (((K - f x) / (2 * K)) * Real.exp (-(t * K)) +
              ((K + f x) / (2 * K)) * Real.exp (t * K)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hP.1 x)
    have hrhs :
        (∑ x : α, P x *
          (((K - f x) / (2 * K)) * Real.exp (-(t * K)) +
            ((K + f x) / (2 * K)) * Real.exp (t * K))) = Real.cosh (t * K) := by
      have hsplit : ∀ x : α,
          P x * (((K - f x) / (2 * K)) * Real.exp (-(t * K)) +
            ((K + f x) / (2 * K)) * Real.exp (t * K)) =
          P x * ((Real.exp (t * K) + Real.exp (-(t * K))) / 2) +
            (P x * f x) * ((Real.exp (t * K) - Real.exp (-(t * K))) / (2 * K)) := by
        intro x
        field_simp [hK_pos.ne']
        ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hP.2, hmean,
        one_mul, zero_mul, add_zero, Real.cosh_eq]
    calc ∑ x : α, P x * Real.exp (t * f x)
        ≤ Real.cosh (t * K) := hrhs ▸ hsum_le
      _ ≤ Real.exp ((t * K) ^ 2 / 2) := cosh_le_exp_sq_div_two (t * K)
      _ = Real.exp (t ^ 2 * K ^ 2 / 2) := by congr 1; ring

/-! ### Part 3: Finite Donsker–Varadhan Inequality & Product-KL Superadditivity -/

/-- Finite Donsker–Varadhan variational inequality in nats. -/
theorem donsker_varadhan_finite {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : IsProb P) (hQ : IsProb Q) (hsupp : ∀ ω, P ω ≠ 0 → Q ω ≠ 0)
    (φ : Ω → ℝ) (hmgf : ∑ ω : Ω, Q ω * Real.exp (φ ω) ≤ 1) :
    ∑ ω : Ω, P ω * φ ω ≤ KL_nats P Q := by
  have hpt : ∀ ω : Ω,
      P ω * φ ω - (if P ω = 0 then 0 else P ω * Real.log (P ω / Q ω)) ≤
        Q ω * Real.exp (φ ω) - P ω := by
    intro ω
    rcases eq_or_lt_of_le (hP.1 ω) with hp0 | hp_pos
    · simp only [← hp0, zero_mul, ↓reduceIte, sub_self, sub_zero]
      exact mul_nonneg (hQ.1 ω) (Real.exp_pos _).le
    · have hq_pos : 0 < Q ω := lt_of_le_of_ne (hQ.1 ω) (Ne.symm (hsupp ω hp_pos.ne'))
      have hr_pos : 0 < Q ω * Real.exp (φ ω) / P ω :=
        div_pos (mul_pos hq_pos (Real.exp_pos _)) hp_pos
      have hlog := Real.log_le_sub_one_of_pos hr_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hlog_eq :
          Real.log (Q ω * Real.exp (φ ω) / P ω) = φ ω - Real.log (P ω / Q ω) := by
        rw [Real.log_div (mul_pos hq_pos (Real.exp_pos _)).ne' hp_pos.ne',
          Real.log_mul hq_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      have hrhs_eq : P ω * (Q ω * Real.exp (φ ω) / P ω - 1) = Q ω * Real.exp (φ ω) - P ω := by
        field_simp [hp_pos.ne']
      rw [hlog_eq, hrhs_eq] at hmul
      simp only [hp_pos.ne', ↓reduceIte]
      linarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hP.2] at hsum
  unfold KL_nats
  linarith

/-- Gibbs' inequality: `KL_nats P Q ≥ 0`. -/
theorem kl_nats_nonneg {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : IsProb P) (hQ : IsProb Q) (hsupp : ∀ ω, P ω ≠ 0 → Q ω ≠ 0) :
    0 ≤ KL_nats P Q := by
  have h := donsker_varadhan_finite P Q hP hQ hsupp (fun _ => 0) (by simp [hQ.2])
  simpa using h

/-- Product-KL superadditivity: `KL(Q || R^⊗ℓ) ≥ ∑ j, KL(Q_j || R)` via 1-line Gibbs. -/
theorem kl_product_superadditive {β : Type*} [Fintype β] [DecidableEq β] {ℓ : ℕ}
    (Q : (Fin ℓ → β) → ℝ) (R : β → ℝ) (hQ : IsProb Q) (hR : IsProb R)
    (hsupp : ∀ y : Fin ℓ → β, Q y ≠ 0 → (∏ j : Fin ℓ, R (y j)) ≠ 0) :
    let margQ (j : Fin ℓ) (b : β) : ℝ := ∑ y : Fin ℓ → β, if y j = b then Q y else 0
    ∑ j : Fin ℓ, KL_nats (margQ j) R ≤ KL_nats Q (fun y => ∏ j : Fin ℓ, R (y j)) := by
  intro margQ
  have hmarg_prob : ∀ j : Fin ℓ, IsProb (margQ j) := fun j => by
    refine ⟨fun b => Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hQ.1 y; exact le_rfl], ?_⟩
    simp only [margQ]
    rw [Finset.sum_comm]
    have h1 : ∀ y : Fin ℓ → β, (∑ b : β, if y j = b then Q y else 0) = Q y := fun y => by simp
    simp_rw [h1]
    exact hQ.2
  let prodMarg : (Fin ℓ → β) → ℝ := fun y => ∏ j : Fin ℓ, margQ j (y j)
  have hprodMarg_prob : IsProb prodMarg := by
    refine ⟨fun y => Finset.prod_nonneg fun j _ => (hmarg_prob j).1 (y j), ?_⟩
    simp only [prodMarg]
    rw [← Fintype.prod_sum (fun j b => margQ j b)]
    exact Finset.prod_eq_one fun j _ => (hmarg_prob j).2
  have hmarg_pos_of_Q : ∀ (y : Fin ℓ → β) (j : Fin ℓ), Q y ≠ 0 → 0 < margQ j (y j) := by
    intro y j hy
    have hy_pos : 0 < Q y := lt_of_le_of_ne (hQ.1 y) (Ne.symm hy)
    have hle : Q y ≤ margQ j (y j) := by
      have := Finset.single_le_sum
        (f := fun y' : Fin ℓ → β => if y' j = y j then Q y' else 0)
        (fun y' _ => by split_ifs <;> [exact hQ.1 y'; exact le_rfl])
        (Finset.mem_univ y)
      simpa using this
    linarith
  have hsupp_marg : ∀ y : Fin ℓ → β, Q y ≠ 0 → prodMarg y ≠ 0 := fun y hy =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (hmarg_pos_of_Q y j hy).ne'
  have hR_pos_of_Q : ∀ (y : Fin ℓ → β) (j : Fin ℓ), Q y ≠ 0 → 0 < R (y j) := by
    intro y j hy
    have hne := Finset.prod_ne_zero_iff.mp (hsupp y hy) j (Finset.mem_univ j)
    exact lt_of_le_of_ne (hR.1 (y j)) (Ne.symm hne)
  have hdiff :
      KL_nats Q (fun y => ∏ j : Fin ℓ, R (y j)) - KL_nats Q prodMarg =
        ∑ j : Fin ℓ, KL_nats (margQ j) R := by
    unfold KL_nats
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ y : Fin ℓ → β,
        (if Q y = 0 then 0 else Q y * Real.log (Q y / ∏ j : Fin ℓ, R (y j))) -
          (if Q y = 0 then 0 else Q y * Real.log (Q y / prodMarg y)) =
        ∑ j : Fin ℓ, if Q y = 0 then 0 else Q y * Real.log (margQ j (y j) / R (y j)) := by
      intro y
      by_cases hy : Q y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have hy_pos : 0 < Q y := lt_of_le_of_ne (hQ.1 y) (Ne.symm hy)
        have hR_prod_pos : 0 < ∏ j : Fin ℓ, R (y j) :=
          Finset.prod_pos fun j _ => hR_pos_of_Q y j hy
        have hM_prod_pos : 0 < prodMarg y :=
          Finset.prod_pos fun j _ => hmarg_pos_of_Q y j hy
        rw [← Finset.mul_sum, ← mul_sub,
          Real.log_div hy_pos.ne' hR_prod_pos.ne',
          Real.log_div hy_pos.ne' hM_prod_pos.ne']
        congr 1
        have hlog_prod :
            Real.log (prodMarg y) - Real.log (∏ j : Fin ℓ, R (y j)) =
              ∑ j : Fin ℓ, Real.log (margQ j (y j) / R (y j)) := by
          simp only [prodMarg]
          rw [Real.log_prod (fun j _ => (hmarg_pos_of_Q y j hy).ne'),
            Real.log_prod (fun j _ => (hR_pos_of_Q y j hy).ne'),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_div (hmarg_pos_of_Q y j hy).ne' (hR_pos_of_Q y j hy).ne']
        linarith
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgroup :
        (∑ y : Fin ℓ → β, if Q y = 0 then 0 else Q y * Real.log (margQ j (y j) / R (y j))) =
          ∑ b : β, ∑ y : Fin ℓ → β,
            if y j = b then (if Q y = 0 then 0 else Q y * Real.log (margQ j b / R b)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y j)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ (y j)) h
    rw [hgroup]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hmb : margQ j b = 0
    · simp only [hmb, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyb : y j = b
      · have hQy0 : Q y = 0 := by
          by_contra hne
          have hpos := hmarg_pos_of_Q y j hne
          rw [hyb, hmb] at hpos
          exact lt_irrefl 0 hpos
        simp [hyb, hQy0]
      · simp [hyb]
    · simp only [hmb, ↓reduceIte]
      have hfactor :
          (∑ y : Fin ℓ → β,
            if y j = b then (if Q y = 0 then 0 else Q y * Real.log (margQ j b / R b)) else 0) =
          (∑ y : Fin ℓ → β, if y j = b then Q y else 0) * Real.log (margQ j b / R b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : y j = b <;> by_cases h2 : Q y = 0 <;> simp [h1, h2]
      exact hfactor
  have hnonneg : 0 ≤ KL_nats Q prodMarg := kl_nats_nonneg Q prodMarg hQ hprodMarg_prob hsupp_marg
  linarith

/-! ### Part 4: Single-Coordinate and Multi-Coordinate Matched-Filter DV Lower Bounds -/

/-- Part 1 of `EndToEndCubicLowerProp`: `ℓ = 1` Matched-Filter Donsker–Varadhan lower bound. -/
theorem matched_filter_dv_single_coord {α β : Type*} [Fintype α] [Fintype β] {M : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (_hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    (p : Fin M → ℝ) (hp : IsProb p) :
    let joint1 (xy : (Fin M → α) × β) : ℝ :=
      (∏ i : Fin M, PX (xy.1 i)) * ∑ t : Fin M, p t * W (xy.1 t) xy.2
    let prod1 (xy : (Fin M → α) × β) : ℝ :=
      (∏ i : Fin M, PX (xy.1 i)) * PY PX W xy.2
    KL_nats joint1 prod1 ≥ (γ / Kf) ^ 2 / 2 * ∑ t : Fin M, (p t) ^ 2 := by
  intro joint1 prod1
  have hPX_pi : IsProb (fun x : Fin M → α => ∏ i : Fin M, PX (x i)) := isProb_pi hPX
  have hPY : IsProb (PY PX W) := isProb_PY hPX hW
  have hprod1 : IsProb prod1 := isProb_prod hPX_pi hPY
  have hjoint1 : IsProb joint1 := by
    refine ⟨fun xy => mul_nonneg (hPX_pi.1 xy.1)
      (Finset.sum_nonneg fun t _ => mul_nonneg (hp.1 t) ((hW (xy.1 t)).1 xy.2)), ?_⟩
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin M → α, ∑ y : β, joint1 (x, y) = ∏ i : Fin M, PX (x i) := fun x => by
      simp only [joint1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ t : Fin M, ∑ y : β, p t * W (x t) y = p t := fun t => by
        rw [← Finset.mul_sum, (hW (x t)).2, mul_one]
      simp_rw [h1]
      rw [hp.2, mul_one]
    simp_rw [hinner]
    exact hPX_pi.2
  have hsupp : ∀ xy : (Fin M → α) × β, joint1 xy ≠ 0 → prod1 xy ≠ 0 := by
    rintro ⟨x, y⟩ hne
    simp only [joint1] at hne
    have hpx_ne : (∏ i : Fin M, PX (x i)) ≠ 0 := left_ne_zero_of_mul hne
    have hsum_ne : (∑ t : Fin M, p t * W (x t) y) ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨t, _, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hW_pos : 0 < W (x t) y :=
      lt_of_le_of_ne ((hW (x t)).1 y) (Ne.symm (right_ne_zero_of_mul ht_ne))
    have hPXt_ne : PX (x t) ≠ 0 := Finset.prod_ne_zero_iff.mp hpx_ne t (Finset.mem_univ t)
    have hPXt_pos : 0 < PX (x t) := lt_of_le_of_ne (hPX.1 (x t)) (Ne.symm hPXt_ne)
    have hPY_pos : 0 < PY PX W y := by
      have hle : PX (x t) * W (x t) y ≤ PY PX W y :=
        Finset.single_le_sum (fun a _ => mul_nonneg (hPX.1 a) ((hW a).1 y)) (Finset.mem_univ (x t))
      linarith [mul_pos hPXt_pos hW_pos]
    exact mul_ne_zero hpx_ne hPY_pos.ne'
  let lam : ℝ := γ / Kf ^ 2
  let S2 : ℝ := ∑ t : Fin M, (p t) ^ 2
  let φ : (Fin M → α) × β → ℝ := fun xy =>
    lam * g xy.2 * (∑ t : Fin M, p t * f (xy.1 t)) -
      (1 / 2) * lam ^ 2 * Kf ^ 2 * (g xy.2) ^ 2 * S2
  have hmgf : ∑ xy : (Fin M → α) × β, prod1 xy * Real.exp (φ xy) ≤ 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : β,
        ∑ x : Fin M → α, prod1 (x, y) * Real.exp (φ (x, y)) ≤ PY PX W y := by
      intro y
      let c : ℝ := (1 / 2) * lam ^ 2 * Kf ^ 2 * (g y) ^ 2 * S2
      have hrewrite :
          (∑ x : Fin M → α, prod1 (x, y) * Real.exp (φ (x, y))) =
            PY PX W y * Real.exp (-c) *
              ∑ x : Fin M → α,
                ∏ t : Fin M, (PX (x t) * Real.exp ((lam * g y * p t) * f (x t))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hexp :
            Real.exp (φ (x, y)) =
              Real.exp (-c) * ∏ t : Fin M, Real.exp ((lam * g y * p t) * f (x t)) := by
          simp only [φ, c, sub_eq_add_neg, Real.exp_add, ← Real.exp_sum]
          rw [mul_comm]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hexp, Finset.prod_mul_distrib]
        simp only [prod1]
        ring
      rw [hrewrite, ← Fintype.prod_sum (fun (t : Fin M) (a : α) =>
        PX a * Real.exp ((lam * g y * p t) * f a))]
      have hhoeff :
          (∏ t : Fin M, ∑ a : α, PX a * Real.exp ((lam * g y * p t) * f a)) ≤ Real.exp c := by
        have hprod_le :
            ∀ (s : Finset (Fin M)),
              (∏ t ∈ s, ∑ a : α, PX a * Real.exp ((lam * g y * p t) * f a)) ≤
                ∏ t ∈ s, Real.exp ((lam * g y * p t) ^ 2 * Kf ^ 2 / 2) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons t s hts ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul
              (hoeffding_lemma_finite PX hPX f Kf (lam * g y * p t) hKf.le hf_mean hf_bdd)
              ih
              (Finset.prod_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
                mul_nonneg (hPX.1 a) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        calc (∏ t : Fin M, ∑ a : α, PX a * Real.exp ((lam * g y * p t) * f a))
            ≤ ∏ t : Fin M, Real.exp ((lam * g y * p t) ^ 2 * Kf ^ 2 / 2) := hprod_le Finset.univ
          _ = Real.exp (∑ t : Fin M, (lam * g y * p t) ^ 2 * Kf ^ 2 / 2) :=
              (Real.exp_sum _ _).symm
          _ = Real.exp c := by
              congr 1
              simp only [c, S2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
      have hmul := mul_le_mul_of_nonneg_left hhoeff
        (mul_nonneg (hPY.1 y) (Real.exp_pos (-c)).le)
      calc PY PX W y * Real.exp (-c) *
            ∏ t : Fin M, ∑ a : α, PX a * Real.exp ((lam * g y * p t) * f a)
          ≤ PY PX W y * Real.exp (-c) * Real.exp c := hmul
        _ = PY PX W y := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc ∑ y : β, ∑ x : Fin M → α, prod1 (x, y) * Real.exp (φ (x, y))
        ≤ ∑ y : β, PY PX W y := Finset.sum_le_sum fun y _ => hinner y
      _ = 1 := hPY.2
  have hexp_eval : ∑ xy : (Fin M → α) × β, joint1 xy * φ xy = (γ / Kf) ^ 2 / 2 * S2 := by
    have hsplit :
        (∑ xy : (Fin M → α) × β, joint1 xy * φ xy) =
          (lam * ∑ x : Fin M → α, ∑ y : β,
            joint1 (x, y) * (g y * ∑ t : Fin M, p t * f (x t))) -
          ((1 / 2) * lam ^ 2 * Kf ^ 2 * S2) *
            (∑ x : Fin M → α, ∑ y : β, joint1 (x, y) * (g y) ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp only [φ, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    have hterm1 :
        (∑ x : Fin M → α, ∑ y : β, joint1 (x, y) * (g y * ∑ s : Fin M, p s * f (x s))) =
          γ * S2 := by
      have hexpand : ∀ x : Fin M → α, ∀ y : β,
          joint1 (x, y) * (g y * ∑ s : Fin M, p s * f (x s)) =
            ∑ t : Fin M, ∑ s : Fin M,
              p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) := by
        intro x y
        simp only [joint1]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      have h4 :
          (∑ y : β, ∑ x : Fin M → α, ∑ t : Fin M, ∑ s : Fin M,
            p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s)))) =
          ∑ t : Fin M, ∑ s : Fin M, p t * p s *
            ∑ y : β, ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s)) := by
        calc (∑ y : β, ∑ x : Fin M → α, ∑ t : Fin M, ∑ s : Fin M,
              p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))))
            = ∑ y : β, ∑ t : Fin M, ∑ x : Fin M → α, ∑ s : Fin M,
                p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ t : Fin M, ∑ y : β, ∑ x : Fin M → α, ∑ s : Fin M,
                p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) :=
              Finset.sum_comm
          _ = ∑ t : Fin M, ∑ y : β, ∑ s : Fin M, ∑ x : Fin M → α,
                p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) := by
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ t : Fin M, ∑ s : Fin M, ∑ y : β, ∑ x : Fin M → α,
                p t * p s * ((∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) := by
              refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
          _ = ∑ t : Fin M, ∑ s : Fin M, p t * p s *
                ∑ y : β, ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s)) := by
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
              simp_rw [← Finset.mul_sum]
      rw [h4]
      have hts : ∀ t s : Fin M,
          (∑ y : β, ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s))) =
            if s = t then γ else 0 := by
        intro t s
        by_cases hst : s = t
        · subst hst
          simp only [↓reduceIte]
          have heval : ∀ y : β,
              (∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (W (x s) y * g y * f (x s))) =
                ∑ a : α, PX a * (W a y * g y * f a) := fun y =>
            sum_pi_eval hPX s (fun a => W a y * g y * f a)
          simp_rw [heval]
          rw [Finset.sum_comm]
          rw [← hcorr]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
        · simp only [hst, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hrew : ∀ x : Fin M → α,
              (∏ i : Fin M, PX (x i)) * (W (x t) y * g y * f (x s)) =
                (∏ i : Fin M, PX (x i)) * (f (x s) * (W (x t) y * g y)) := fun x => by ring
          simp_rw [hrew]
          rw [sum_pi_eval_two hPX hst f (fun b => W b y * g y), hf_mean, zero_mul]
      simp_rw [hts]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hterm2 :
        (∑ x : Fin M → α, ∑ y : β, joint1 (x, y) * (g y) ^ 2) = 1 := by
      rw [Finset.sum_comm]
      have hmarg : ∀ y : β, (∑ x : Fin M → α, joint1 (x, y)) = PY PX W y := by
        intro y
        simp only [joint1, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin M,
            (∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (p t * W (x t) y)) =
              p t * PY PX W y := fun t => by
          have hpull :
              (∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (p t * W (x t) y)) =
                p t * ∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * W (x t) y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hpull, sum_pi_eval hPX t (fun a => W a y)]
          rfl
        simp_rw [h1]
        rw [← Finset.sum_mul, hp.2, one_mul]
      have hpull : ∀ y : β,
          (∑ x : Fin M → α, joint1 (x, y) * (g y) ^ 2) = (∑ x : Fin M → α, joint1 (x, y)) * (g y) ^ 2 :=
        fun y => (Finset.sum_mul _ _ _).symm
      simp_rw [hpull, hmarg]
      exact hg_var
    rw [hsplit, hterm1, hterm2, mul_one]
    have hKf_ne : Kf ≠ 0 := hKf.ne'
    simp only [lam]
    field_simp [hKf_ne]
    ring
  have hdv := donsker_varadhan_finite joint1 prod1 hjoint1 hprod1 hsupp φ hmgf
  linarith

/-- Part 2 of `EndToEndCubicLowerProp`: multi-coordinate Matched-Filter DV lower bound and
exact `Y`-marginal product identity under injective mask distributions. -/
theorem matched_filter_dv_lower_bound {α β : Type*} [Fintype α] [Fintype β] {M ℓ : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    (P_mask : (Fin ℓ → Fin M) → ℝ) (hP_mask : IsProb P_mask)
    (h_inj : ∀ t, P_mask t ≠ 0 → Function.Injective t) :
    (∀ y : Fin ℓ → β,
      ∑ x : Fin M → α, jointLaw PX W P_mask (x, y) = ∏ j : Fin ℓ, PY PX W (y j)) ∧
    KL_nats (jointLaw PX W P_mask) (prodLaw PX W) ≥
      (γ / Kf) ^ 2 / 2 * ∑ j : Fin ℓ, ∑ t : Fin M, (margPos P_mask t j) ^ 2 := by
  classical
  refine ⟨jointLaw_y_marginal_eq_prod PX W hPX P_mask hP_mask h_inj, ?_⟩
  have hPY : IsProb (PY PX W) := isProb_PY hPX hW
  let pX : (Fin M → α) → ℝ := fun x => ∏ i : Fin M, PX (x i)
  let Qx : (Fin M → α) → (Fin ℓ → β) → ℝ := fun x y =>
    ∑ t : Fin ℓ → Fin M, P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j)
  have hKL_decomp :
      KL_nats (jointLaw PX W P_mask) (prodLaw PX W) =
        ∑ x : Fin M → α, pX x * KL_nats (Qx x) (fun y => ∏ j : Fin ℓ, PY PX W (y j)) := by
    unfold KL_nats jointLaw prodLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [pX, Qx]
    by_cases hpx : (∏ i : Fin M, PX (x i)) = 0
    · simp [hpx]
    · by_cases hq : (∑ t : Fin ℓ → Fin M, P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j)) = 0
      · simp [hq]
      · have hmul_ne :
            (∏ i : Fin M, PX (x i)) *
              (∑ t : Fin ℓ → Fin M, P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j)) ≠ 0 :=
          mul_ne_zero hpx hq
        simp only [hmul_ne, hq, ↓reduceIte]
        rw [mul_div_mul_left _ _ hpx]
        ring
  have hQx_prob : ∀ x : Fin M → α, IsProb (Qx x) := fun x => by
    refine ⟨fun y => Finset.sum_nonneg fun t _ => mul_nonneg (hP_mask.1 t)
      (Finset.prod_nonneg fun j _ => (hW (x (t j))).1 (y j)), ?_⟩
    simp only [Qx]
    rw [Finset.sum_comm]
    have h1 : ∀ t : Fin ℓ → Fin M,
        ∑ y : Fin ℓ → β, P_mask t * ∏ j : Fin ℓ, W (x (t j)) (y j) = P_mask t := fun t => by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j b => W (x (t j)) b)]
      simp [(hW _).2]
    simp_rw [h1]
    exact hP_mask.2
  have hQx_marg : ∀ (x : Fin M → α) (j : Fin ℓ) (b : β),
      (∑ y : Fin ℓ → β, if y j = b then Qx x y else 0) =
        ∑ s : Fin M, margPos P_mask s j * W (x s) b := by
    intro x j b
    simp only [Qx]
    have hite : ∀ y : Fin ℓ → β,
        (if y j = b then ∑ t : Fin ℓ → Fin M, P_mask t * ∏ k : Fin ℓ, W (x (t k)) (y k) else 0) =
        ∑ t : Fin ℓ → Fin M, P_mask t * (if y j = b then ∏ k : Fin ℓ, W (x (t k)) (y k) else 0) := by
      intro y
      by_cases hy : y j = b <;> simp [hy]
    simp_rw [hite]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin ℓ → Fin M,
        (∑ y : Fin ℓ → β, P_mask t * (if y j = b then ∏ k : Fin ℓ, W (x (t k)) (y k) else 0)) =
          P_mask t * W (x (t j)) b := by
      intro t
      rw [← Finset.mul_sum]
      congr 1
      let F : Fin ℓ → β → ℝ := fun k c =>
        if k = j then (if c = b then W (x (t j)) b else 0) else W (x (t k)) c
      have hprodF : ∀ y : Fin ℓ → β,
          (if y j = b then ∏ k : Fin ℓ, W (x (t k)) (y k) else 0) = ∏ k : Fin ℓ, F k (y k) := by
        intro y
        rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (y k)) (Finset.mem_univ j)]
        have hrest :
            ∏ k ∈ Finset.univ.erase j, F k (y k) =
              ∏ k ∈ Finset.univ.erase j, W (x (t k)) (y k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          simp [F, (Finset.mem_erase.mp hk).1]
        rw [hrest]
        by_cases hy : y j = b
        · simp only [hy, F, ↓reduceIte]
          rw [← hy, Finset.mul_prod_erase Finset.univ (fun k => W (x (t k)) (y k)) (Finset.mem_univ j)]
        · simp [F, hy]
      simp_rw [hprodF]
      rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ k ∈ Finset.univ.erase j, ∑ c : β, F k c = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [F, hne, (hW _).2]
      rw [hrest, mul_one]
      simp [F]
    simp_rw [hinner]
    simp only [margPos, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (t j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ (t j)) h
  have hsuper :
      (∑ j : Fin ℓ, ∑ x : Fin M → α,
        pX x * KL_nats (fun b => ∑ s : Fin M, margPos P_mask s j * W (x s) b) (PY PX W)) ≤
      KL_nats (jointLaw PX W P_mask) (prodLaw PX W) := by
    rw [hKL_decomp, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    by_cases hpx : pX x = 0
    · simp [hpx]
    · have hpx_pos : 0 ≤ pX x := Finset.prod_nonneg fun i _ => hPX.1 (x i)
      refine mul_le_mul_of_nonneg_left ?_ hpx_pos
      have hsupp_x : ∀ y : Fin ℓ → β, Qx x y ≠ 0 → (∏ j : Fin ℓ, PY PX W (y j)) ≠ 0 := by
        intro y hy
        obtain ⟨t, _, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        have hWprod_ne : (∏ j : Fin ℓ, W (x (t j)) (y j)) ≠ 0 := right_ne_zero_of_mul ht_ne
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        have hW_ne : W (x (t j)) (y j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hWprod_ne j (Finset.mem_univ j)
        have hW_pos : 0 < W (x (t j)) (y j) :=
          lt_of_le_of_ne ((hW (x (t j))).1 (y j)) (Ne.symm hW_ne)
        have hPX_ne : PX (x (t j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hpx (t j) (Finset.mem_univ (t j))
        have hPX_pos : 0 < PX (x (t j)) := lt_of_le_of_ne (hPX.1 (x (t j))) (Ne.symm hPX_ne)
        have hle : PX (x (t j)) * W (x (t j)) (y j) ≤ PY PX W (y j) :=
          Finset.single_le_sum (fun a _ => mul_nonneg (hPX.1 a) ((hW a).1 (y j)))
            (Finset.mem_univ (x (t j)))
        linarith [mul_pos hPX_pos hW_pos]
      have hsup := kl_product_superadditive (Qx x) (PY PX W) (hQx_prob x) hPY hsupp_x
      have heq_marg :
          (∑ j : Fin ℓ, KL_nats (fun b => ∑ y : Fin ℓ → β, if y j = b then Qx x y else 0) (PY PX W)) =
          ∑ j : Fin ℓ, KL_nats (fun b => ∑ s : Fin M, margPos P_mask s j * W (x s) b) (PY PX W) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        funext b
        exact hQx_marg x j b
      linarith
  have hcoord : ∀ j : Fin ℓ,
      (γ / Kf) ^ 2 / 2 * (∑ t : Fin M, (margPos P_mask t j) ^ 2) ≤
        ∑ x : Fin M → α,
          pX x * KL_nats (fun b => ∑ s : Fin M, margPos P_mask s j * W (x s) b) (PY PX W) := by
    intro j
    have h1 := matched_filter_dv_single_coord PX W hPX hW f g Kf γ hKf hγ
      hf_mean hf_bdd hg_mean hg_var hcorr (fun s => margPos P_mask s j) (isProb_margPos hP_mask j)
    have hKL1 :
        KL_nats
          (fun xy : (Fin M → α) × β =>
            (∏ i : Fin M, PX (xy.1 i)) * ∑ s : Fin M, margPos P_mask s j * W (xy.1 s) xy.2)
          (fun xy : (Fin M → α) × β => (∏ i : Fin M, PX (xy.1 i)) * PY PX W xy.2) =
        ∑ x : Fin M → α,
          pX x * KL_nats (fun b => ∑ s : Fin M, margPos P_mask s j * W (x s) b) (PY PX W) := by
      unfold KL_nats
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [pX]
      by_cases hpx : (∏ i : Fin M, PX (x i)) = 0
      · simp [hpx]
      · by_cases hq : (∑ s : Fin M, margPos P_mask s j * W (x s) b) = 0
        · simp [hq]
        · have hmul_ne :
              (∏ i : Fin M, PX (x i)) * (∑ s : Fin M, margPos P_mask s j * W (x s) b) ≠ 0 :=
            mul_ne_zero hpx hq
          simp only [hmul_ne, hq, ↓reduceIte]
          rw [mul_div_mul_left _ _ hpx]
          ring
    linarith
  have hsum_coord :
      (γ / Kf) ^ 2 / 2 * ∑ j : Fin ℓ, ∑ t : Fin M, (margPos P_mask t j) ^ 2 ≤
        ∑ j : Fin ℓ, ∑ x : Fin M → α,
          pX x * KL_nats (fun b => ∑ s : Fin M, margPos P_mask s j * W (x s) b) (PY PX W) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcoord j
  linarith

end ShannonInvestigations.CubicDeletionRate
