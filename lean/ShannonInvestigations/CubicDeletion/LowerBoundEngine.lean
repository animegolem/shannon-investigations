import ShannonInvestigations.Statements.CubicDeletionRateStatement
import ShannonInvestigations.HighDeletion.FiniteInfo
import ShannonInvestigations.CubicDeletion.MatchedFilterDV
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Cubic Deletion Lower Bound Engine (`SI-07d`, Parts 3–6 & Finite-Block Channel Bound)

Self-contained proofs (zero `sorry`, zero `MeasureTheory`, standard axioms only) of:
1. Dithered-grid increment mean and variance bound (`dithered_increment_mean`,
   `dithered_increment_var_bound`).
2. Negative Binomial exact moments and Chebyshev–Cauchy–Schwarz collision lower bound
   (`chebyshev_cs_collision_lower`).
3. Discrete Jacobi `θ₃` Gibbs entropy bound (`discrete_gibbs_theta3_entropy_bound`).
4. Tier 1 all-`a` arithmetic lower bound (`cubic_lower_bound_all_a_tier1`, constant `1/800`).
5. Test-pair Cauchy–Schwarz (`test_pair_kappa_le_one`) and fair-binary witness
   (`fair_binary_test_pair`).
6. Finite-block channel mutual-information lower bound (`iidDelMutualInfoNats_tier1_finite_block_lower`).
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators

/-! ### Part 1: Dithered-Grid Mean and Variance Bound -/

/-- Bijection `θ ↦ (t0 + θ) mod h` on `Fin h`. -/
def finModShift (h t0 : ℕ) (hh : 0 < h) : Fin h ≃ Fin h where
  toFun θ := ⟨(t0 + θ.val) % h, Nat.mod_lt _ hh⟩
  invFun s := ⟨(s.val + (h - t0 % h)) % h, Nat.mod_lt _ hh⟩
  left_inv θ := by
    ext
    dsimp only
    have hlt : θ.val < h := θ.isLt
    have hm : t0 % h < h := Nat.mod_lt t0 hh
    have h1 : ((t0 + θ.val) % h + (h - t0 % h)) % h = (t0 + θ.val + (h - t0 % h)) % h := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : t0 + θ.val + (h - t0 % h) = (t0 / h + 1) * h + θ.val := by
      have hdiv := Nat.div_add_mod t0 h
      rw [add_mul, one_mul, mul_comm (t0 / h) h]
      omega
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  right_inv s := by
    ext
    dsimp only
    have hlt : s.val < h := s.isLt
    have hm : t0 % h < h := Nat.mod_lt t0 hh
    have h1 : (t0 + (s.val + (h - t0 % h)) % h) % h = (t0 + (s.val + (h - t0 % h))) % h := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : t0 + (s.val + (h - t0 % h)) = (t0 / h + 1) * h + s.val := by
      have hdiv := Nat.div_add_mod t0 h
      rw [add_mul, one_mul, mul_comm (t0 / h) h]
      omega
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Pointwise decomposition of a dithered grid increment `(t0 + N + θ)/h - (t0 + θ)/h`. -/
lemma dithered_increment_pointwise (h t0 N : ℕ) (hh : 0 < h) (θ : Fin h) :
    (((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ) =
      ((N / h : ℕ) : ℝ) + (if h ≤ (t0 + θ.val) % h + N % h then (1 : ℝ) else 0) := by
  have h1 : t0 + θ.val = h * ((t0 + θ.val) / h) + (t0 + θ.val) % h := (Nat.div_add_mod _ _).symm
  have h2 : N = h * (N / h) + N % h := (Nat.div_add_mod _ _).symm
  have hsum : t0 + N + θ.val =
      h * ((t0 + θ.val) / h + N / h) + ((t0 + θ.val) % h + N % h) := by
    rw [mul_add]; omega
  have hrem_lt : (t0 + θ.val) % h + N % h < 2 * h := by
    have ha := Nat.mod_lt (t0 + θ.val) hh
    have hb := Nat.mod_lt N hh
    omega
  have hdiv : (t0 + N + θ.val) / h =
      (t0 + θ.val) / h + N / h + ((t0 + θ.val) % h + N % h) / h := by
    rw [hsum, Nat.mul_add_div hh]
  have hcarry : ((t0 + θ.val) % h + N % h) / h =
      if h ≤ (t0 + θ.val) % h + N % h then 1 else 0 := by
    split_ifs with hc
    · have : ((t0 + θ.val) % h + N % h) / h = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      exact this
    · exact Nat.div_eq_of_lt (by omega)
  rw [hdiv, hcarry]
  split_ifs <;> push_cast <;> ring

/-- Exact mean of the dithered grid increment: `E_Θ[(t0 + N + Θ)/h - (t0 + Θ)/h] = N / h`. -/
theorem dithered_increment_mean (h t0 N : ℕ) (hh : 0 < h) :
    (1 / (h : ℝ)) * ∑ θ : Fin h,
      ((((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ)) =
      (N : ℝ) / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  simp_rw [dithered_increment_pointwise h t0 N hh]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcarry_sum :
      (∑ θ : Fin h, if h ≤ (t0 + θ.val) % h + N % h then (1 : ℝ) else 0) = ((N % h : ℕ) : ℝ) := by
    rw [← Equiv.sum_comp (finModShift h t0 hh).symm]
    have hrew : ∀ s : Fin h,
        (if h ≤ (t0 + ((finModShift h t0 hh).symm s).val) % h + N % h then (1 : ℝ) else 0) =
          if h - N % h ≤ s.val then (1 : ℝ) else 0 := by
      intro s
      have happly := (finModShift h t0 hh).apply_symm_apply s
      have hval : (t0 + ((finModShift h t0 hh).symm s).val) % h = s.val :=
        congrArg Fin.val happly
      rw [hval]
      have hmod : N % h < h := Nat.mod_lt N hh
      have hiff : h ≤ s.val + N % h ↔ h - N % h ≤ s.val := by omega
      exact if_congr hiff rfl rfl
    simp_rw [hrew]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun s : Fin h => h - N % h ≤ s.val)).card = N % h := by
      have hmod : N % h < h := Nat.mod_lt N hh
      have hbij : (Finset.univ.filter (fun s : Fin h => h - N % h ≤ s.val)).card =
          (Finset.Ico (h - N % h) h).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_Ico.mpr ⟨hs, s.isLt⟩
        · intro s₁ _ s₂ _ h12; exact Fin.ext h12
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          exact ⟨⟨k, hk2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk1, rfl⟩
      rw [hbij, Nat.card_Ico]
      omega
    exact_mod_cast hcard
  rw [hcarry_sum]
  have hN : (N : ℝ) = (h : ℝ) * ((N / h : ℕ) : ℝ) + ((N % h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N h).symm
  field_simp [hh_pos.ne']
  linarith

/-- Part 3 of `EndToEndCubicLowerProp`: exact `r/h * (1 - r/h) ≤ 1/4` dithered variance bound. -/
theorem dithered_increment_var_bound (h t0 N : ℕ) (hh : 0 < h) :
    (1 / (h : ℝ)) * ∑ θ : Fin h,
      ((((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ) -
        (N : ℝ) / (h : ℝ)) ^ 2 ≤ 1 / 4 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hN : (N : ℝ) = (h : ℝ) * ((N / h : ℕ) : ℝ) + ((N % h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N h).symm
  have hterm : ∀ θ : Fin h,
      ((((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ) - (N : ℝ) / (h : ℝ)) ^ 2 =
        ((if h ≤ (t0 + θ.val) % h + N % h then (1 : ℝ) else 0) - ((N % h : ℕ) : ℝ) / (h : ℝ)) ^ 2 := by
    intro θ
    rw [dithered_increment_pointwise h t0 N hh θ]
    congr 1
    field_simp [hh_pos.ne']
    linarith
  simp_rw [hterm]
  rw [← Equiv.sum_comp (finModShift h t0 hh).symm]
  set r : ℕ := N % h
  have hr_lt : r < h := Nat.mod_lt N hh
  have hrew : ∀ s : Fin h,
      ((if h ≤ (t0 + ((finModShift h t0 hh).symm s).val) % h + r then (1 : ℝ) else 0) -
        (r : ℝ) / (h : ℝ)) ^ 2 =
      if h - r ≤ s.val then (1 - (r : ℝ) / (h : ℝ)) ^ 2 else (-(r : ℝ) / (h : ℝ)) ^ 2 := by
    intro s
    have hval : (t0 + ((finModShift h t0 hh).symm s).val) % h = s.val :=
      congrArg Fin.val ((finModShift h t0 hh).apply_symm_apply s)
    rw [hval]
    have hiff : h ≤ s.val + r ↔ h - r ≤ s.val := by omega
    by_cases hc : h - r ≤ s.val
    · have hc' : h ≤ s.val + r := hiff.mpr hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬ h ≤ s.val + r := fun h' => hc (hiff.mp h')
      simp only [hc, hc', ↓reduceIte]
      ring
  simp_rw [hrew]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard1 : (Finset.univ.filter (fun s : Fin h => h - r ≤ s.val)).card = r := by
    have hbij : (Finset.univ.filter (fun s : Fin h => h - r ≤ s.val)).card =
        (Finset.Ico (h - r) h).card := by
      refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_Ico.mpr ⟨hs, s.isLt⟩
      · intro s₁ _ s₂ _ h12; exact Fin.ext h12
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        exact ⟨⟨k, hk2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk1, rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  have hcard2 : (Finset.univ.filter (fun s : Fin h => ¬ h - r ≤ s.val)).card = h - r := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun s : Fin h => h - r ≤ s.val))
        (Finset.univ.filter (fun s : Fin h => ¬ h - r ≤ s.val)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion :
        (Finset.univ.filter (fun s : Fin h => h - r ≤ s.val)) ∪
        (Finset.univ.filter (fun s : Fin h => ¬ h - r ≤ s.val)) = Finset.univ := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsum_c : (Finset.univ.filter (fun s : Fin h => h - r ≤ s.val)).card +
        (Finset.univ.filter (fun s : Fin h => ¬ h - r ≤ s.val)).card = h := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [hcard1] at hsum_c
    omega
  rw [hcard1, hcard2]
  have hcast : ((h - r : ℕ) : ℝ) = (h : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt.le
  rw [hcast]
  have hvar_eq :
      (1 / (h : ℝ)) * ((r : ℝ) * (1 - (r : ℝ) / (h : ℝ)) ^ 2 +
        ((h : ℝ) - (r : ℝ)) * (-(r : ℝ) / (h : ℝ)) ^ 2) =
      ((r : ℝ) / (h : ℝ)) * (1 - (r : ℝ) / (h : ℝ)) := by
    field_simp [hh_pos.ne']
    ring
  rw [hvar_eq]
  nlinarith [sq_nonneg ((r : ℝ) / (h : ℝ) - 1 / 2)]

/-- Shifted second-moment bound for the dithered increment around any real center `c`. -/
lemma dithered_increment_second_moment (h t0 N : ℕ) (hh : 0 < h) (c : ℝ) :
    (1 / (h : ℝ)) * ∑ θ : Fin h,
      ((((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ) - c) ^ 2 ≤
      1 / 4 + ((N : ℝ) / (h : ℝ) - c) ^ 2 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let M : Fin h → ℝ := fun θ =>
    (((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ)
  let μ : ℝ := (N : ℝ) / (h : ℝ)
  have hexp : ∀ θ : Fin h, (M θ - c) ^ 2 =
      (M θ - μ) ^ 2 + 2 * (μ - c) * (M θ - μ) + (μ - c) ^ 2 := fun θ => by ring
  have hmean : (1 / (h : ℝ)) * ∑ θ : Fin h, (M θ - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hm := dithered_increment_mean h t0 N hh
    have h2 : (1 / (h : ℝ)) * ((h : ℝ) * μ) = μ := by field_simp [hh_pos.ne']
    linarith
  have hsum_eq :
      (1 / (h : ℝ)) * ∑ θ : Fin h, (M θ - c) ^ 2 =
        (1 / (h : ℝ)) * ∑ θ : Fin h, (M θ - μ) ^ 2 + (μ - c) ^ 2 := by
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, mul_add]
    have hcross : (1 / (h : ℝ)) * (2 * (μ - c) * ∑ θ : Fin h, (M θ - μ)) = 0 := by
      have : (1 / (h : ℝ)) * (2 * (μ - c) * ∑ θ : Fin h, (M θ - μ)) =
          2 * (μ - c) * ((1 / (h : ℝ)) * ∑ θ : Fin h, (M θ - μ)) := by ring
      rw [this, hmean, mul_zero]
    have hconst : (1 / (h : ℝ)) * ((h : ℝ) * (μ - c) ^ 2) = (μ - c) ^ 2 := by
      field_simp [hh_pos.ne']
    rw [hcross, hconst, add_zero]
  rw [hsum_eq]
  linarith [dithered_increment_var_bound h t0 N hh]

/-! ### Part 2: Negative Binomial Moments & Chebyshev–Cauchy–Schwarz Collision Bound -/

/-- Negative Binomial PMF `Pr(S_j - j = s) = C(j + s - 1, j - 1) a^j (1 - a)^s` for `j ≥ 1`. -/
noncomputable def negBinPMF (j : ℕ) (a : ℝ) (s : ℕ) : ℝ :=
  ((Nat.choose (j + s - 1) (j - 1) : ℝ)) * a ^ j * (1 - a) ^ s

lemma negBinPMF_nonneg (j : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℕ) :
    0 ≤ negBinPMF j a s := by
  unfold negBinPMF
  positivity

/-- Hockey-stick identity: `∑_{k=0}^s C(j + k - 1, j - 1) = C(j + s, j)` for `j ≥ 1`. -/
lemma sum_range_choose_hockey (j s : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (j + k - 1) (j - 1) = Nat.choose (j + s) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction s with
  | zero =>
    simp [Nat.choose_self]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + (s + 1) - 1 = m + 1 + s := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2, show m + 1 + (s + 1) = (m + 1 + s) + 1 by omega, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

/-- Exact normalization `HasSum (negBinPMF j a) 1` for all `j ≥ 1` and `a ∈ (0, 1)`. -/
lemma hasSum_negBinPMF (j : ℕ) (hj : 1 ≤ j) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (negBinPMF j a) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction m with
  | zero =>
    have h1 : negBinPMF 1 a = fun s => a * (1 - a) ^ s := by
      funext s
      simp [negBinPMF]
    rw [h1]
    have hgeom : HasSum (fun s : ℕ => (1 - a) ^ s) (1 - (1 - a))⁻¹ :=
      hasSum_geometric_of_lt_one (by linarith) (by linarith)
    have hmul := hgeom.mul_left a
    have heq : a * (1 - (1 - a))⁻¹ = 1 := by
      have ha_ne : a ≠ 0 := ha0.ne'
      rw [show (1 : ℝ) - (1 - a) = a by ring]
      exact mul_inv_cancel₀ ha_ne
    rwa [heq] at hmul
  | succ m ih =>
    have hbase : HasSum (negBinPMF 1 a) 1 := by
      have h1 : negBinPMF 1 a = fun s => a * (1 - a) ^ s := by
        funext s; simp [negBinPMF]
      rw [h1]
      have hgeom := (hasSum_geometric_of_lt_one (r := 1 - a) (by linarith) (by linarith)).mul_left a
      have heq : a * (1 - (1 - a))⁻¹ = 1 := by
        rw [show (1 : ℝ) - (1 - a) = a by ring]
        exact mul_inv_cancel₀ ha0.ne'
      rwa [heq] at hgeom
    have hnorm1 : Summable (fun s : ℕ => ‖negBinPMF (m + 1) a s‖) := by
      have heq : (fun s => ‖negBinPMF (m + 1) a s‖) = negBinPMF (m + 1) a := by
        funext s
        exact Real.norm_of_nonneg (negBinPMF_nonneg _ ha0.le ha1.le s)
      rw [heq]
      exact ih.summable
    have hnorm2 : Summable (fun s : ℕ => ‖negBinPMF 1 a s‖) := by
      have heq : (fun s => ‖negBinPMF 1 a s‖) = negBinPMF 1 a := by
        funext s
        exact Real.norm_of_nonneg (negBinPMF_nonneg _ ha0.le ha1.le s)
      rw [heq]
      exact hbase.summable
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, hbase.tsum_eq, mul_one] at hcauchy
    have hconv : ∀ s : ℕ,
        ∑ k ∈ Finset.range (s + 1), negBinPMF (m + 1) a k * negBinPMF 1 a (s - k) =
          negBinPMF (m + 2) a s := by
      intro s
      have hterm : ∀ k ∈ Finset.range (s + 1),
          negBinPMF (m + 1) a k * negBinPMF 1 a (s - k) =
            ((Nat.choose (m + 1 + k - 1) m : ℝ)) * (a ^ (m + 2) * (1 - a) ^ s) := by
        intro k hk
        have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [negBinPMF, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          one_mul, pow_one, Nat.add_sub_cancel]
        have hpow : (1 - a) ^ k * (1 - a) ^ (s - k) = (1 - a) ^ s := by
          rw [← pow_add, Nat.add_sub_of_le hks]
        have hapow : a ^ (m + 1) * a = a ^ (m + 2) := by ring
        calc (Nat.choose (m + 1 + k - 1) m : ℝ) * a ^ (m + 1) * (1 - a) ^ k *
              (a * (1 - a) ^ (s - k))
            = (Nat.choose (m + 1 + k - 1) m : ℝ) * ((a ^ (m + 1) * a) *
                ((1 - a) ^ k * (1 - a) ^ (s - k))) := by ring
          _ = (Nat.choose (m + 1 + k - 1) m : ℝ) * (a ^ (m + 2) * (1 - a) ^ s) := by
              rw [hpow, hapow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hhock := sum_range_choose_hockey (m + 1) s (by omega)
      have hcast : (∑ k ∈ Finset.range (s + 1), (Nat.choose (m + 1 + k - 1) m : ℝ)) =
          (Nat.choose (m + 1 + s) (m + 1) : ℝ) := by
        exact_mod_cast hhock
      rw [hcast]
      simp only [negBinPMF, show m + 2 + s - 1 = m + 1 + s by omega,
        show m + 2 - 1 = m + 1 by omega]
      ring
    simpa only [hconv] using hcauchy

/-- Absorption identity for binomial coefficients: `s * C(j + s - 1, j - 1) = j * C(j + s - 1, j)`. -/
lemma mul_choose_negBin_absorption (j s : ℕ) (hj : 1 ≤ j) (hs : 1 ≤ s) :
    s * Nat.choose (j + s - 1) (j - 1) = j * Nat.choose (j + s - 1) j := by
  have h1 := Nat.choose_succ_right_eq (j + s - 1) (j - 1)
  have hj1 : j - 1 + 1 = j := by omega
  have hsub : j + s - 1 - (j - 1) = s := by omega
  rw [hj1, hsub] at h1
  linarith

/-- Pointwise absorption for `negBinPMF`: `(s + 1) * negBinPMF j a (s + 1) = (j*(1-a)/a) * negBinPMF (j+1) a s`. -/
lemma succ_mul_negBinPMF (j : ℕ) (hj : 1 ≤ j) {a : ℝ} (ha0 : 0 < a) (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * negBinPMF j a (s + 1) =
      ((j : ℝ) * (1 - a) / a) * negBinPMF (j + 1) a s := by
  unfold negBinPMF
  have habs : ((s + 1 : ℕ) : ℝ) * (Nat.choose (j + (s + 1) - 1) (j - 1) : ℝ) =
      (j : ℝ) * (Nat.choose (j + (s + 1) - 1) j : ℝ) := by
    exact_mod_cast mul_choose_negBin_absorption j (s + 1) hj (by omega)
  have hidx1 : j + (s + 1) - 1 = j + 1 + s - 1 := by omega
  have hidx2 : j + 1 - 1 = j := by omega
  rw [hidx1] at habs
  rw [hidx1, hidx2]
  have ha_ne : a ≠ 0 := ha0.ne'
  calc ((s + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + s - 1) (j - 1) : ℝ) * a ^ j * (1 - a) ^ (s + 1))
      = (((s + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + s - 1) (j - 1) : ℝ)) *
          (a ^ j * (1 - a) ^ (s + 1)) := by ring
    _ = ((j : ℝ) * (Nat.choose (j + 1 + s - 1) j : ℝ)) * (a ^ j * (1 - a) ^ (s + 1)) := by
        rw [habs]
    _ = ((j : ℝ) * (1 - a) / a) *
          ((Nat.choose (j + 1 + s - 1) j : ℝ) * a ^ (j + 1) * (1 - a) ^ s) := by
        rw [pow_succ, pow_succ]
        field_simp [ha_ne]

/-- Exact first moment of `negBinPMF j a`: `∑' s, s * negBinPMF j a s = j * (1 - a) / a`. -/
lemma hasSum_negBinPMF_mean (j : ℕ) (hj : 1 ≤ j) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun s : ℕ => (s : ℝ) * negBinPMF j a s) ((j : ℝ) * (1 - a) / a) := by
  have hshift : HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * negBinPMF j a (s + 1))
      ((j : ℝ) * (1 - a) / a) := by
    have h1 := (hasSum_negBinPMF (j + 1) (by omega) ha0 ha1).mul_left ((j : ℝ) * (1 - a) / a)
    rw [mul_one] at h1
    simpa only [← succ_mul_negBinPMF j hj ha0] using h1
  have h0 : HasSum (fun s : ℕ => (s : ℝ) * negBinPMF j a s) ((j : ℝ) * (1 - a) / a) :=
    (hasSum_nat_add_iff' 1).mp (by
      simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using hshift)
  exact h0

/-- Exact second moment of `negBinPMF j a`: `∑' s, s^2 * negBinPMF j a s = (j*(1-a)/a)^2 + j*(1-a)/a^2`. -/
lemma hasSum_negBinPMF_sq (j : ℕ) (hj : 1 ≤ j) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun s : ℕ => (s : ℝ) ^ 2 * negBinPMF j a s)
      (((j : ℝ) * (1 - a) / a) ^ 2 + (j : ℝ) * (1 - a) / a ^ 2) := by
  have h1 := hasSum_negBinPMF_mean (j + 1) (by omega) ha0 ha1
  have h2 := hasSum_negBinPMF (j + 1) (by omega) ha0 ha1
  have hsum_succ : HasSum (fun s : ℕ => ((s : ℝ) + 1) * negBinPMF (j + 1) a s)
      (((j + 1 : ℕ) : ℝ) * (1 - a) / a + 1) := by
    have hadd := h1.add h2
    refine hadd.congr_fun fun s => by ring
  have hmul := hsum_succ.mul_left ((j : ℝ) * (1 - a) / a)
  have hshift : HasSum (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ 2) * negBinPMF j a (s + 1))
      (((j : ℝ) * (1 - a) / a) * ((((j + 1 : ℕ) : ℝ) * (1 - a) / a) + 1)) := by
    refine hmul.congr_fun fun s => ?_
    have habs := succ_mul_negBinPMF j hj ha0 s
    symm
    calc ((j : ℝ) * (1 - a) / a) * (((s : ℝ) + 1) * negBinPMF (j + 1) a s)
        = ((s : ℝ) + 1) * (((j : ℝ) * (1 - a) / a) * negBinPMF (j + 1) a s) := by ring
      _ = ((s : ℝ) + 1) * (((s + 1 : ℕ) : ℝ) * negBinPMF j a (s + 1)) := by rw [← habs]
      _ = (((s + 1 : ℕ) : ℝ) ^ 2) * negBinPMF j a (s + 1) := by push_cast; ring
  have h0 : HasSum (fun s : ℕ => (s : ℝ) ^ 2 * negBinPMF j a s)
      (((j : ℝ) * (1 - a) / a) * ((((j + 1 : ℕ) : ℝ) * (1 - a) / a) + 1)) :=
    (hasSum_nat_add_iff' 1).mp (by
      simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, sub_zero] using hshift)
  have hrhs :
      ((j : ℝ) * (1 - a) / a) * ((((j + 1 : ℕ) : ℝ) * (1 - a) / a) + 1) =
      ((j : ℝ) * (1 - a) / a) ^ 2 + (j : ℝ) * (1 - a) / a ^ 2 := by
    push_cast
    field_simp [ha0.ne']
    ring
  rwa [hrhs] at h0

/-- Exact variance of `S_j = j + NegBin(j, a)`: `E[(j + s - j/a)^2] = j*(1-a)/a^2`. -/
lemma hasSum_negBinPMF_var (j : ℕ) (hj : 1 ≤ j) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun s : ℕ => ((j + s : ℝ) - (j : ℝ) / a) ^ 2 * negBinPMF j a s)
      ((j : ℝ) * (1 - a) / a ^ 2) := by
  let μ : ℝ := (j : ℝ) * (1 - a) / a
  have h0 := hasSum_negBinPMF j hj ha0 ha1
  have h1 := hasSum_negBinPMF_mean j hj ha0 ha1
  have h2 := hasSum_negBinPMF_sq j hj ha0 ha1
  have hcomb := (h2.sub (h1.mul_left (2 * μ))).add (h0.mul_left (μ ^ 2))
  have hval : (μ ^ 2 + (j : ℝ) * (1 - a) / a ^ 2 - 2 * μ * μ) + μ ^ 2 * 1 =
      (j : ℝ) * (1 - a) / a ^ 2 := by ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun s => ?_
  have hdiff : (j + s : ℝ) - (j : ℝ) / a = (s : ℝ) - μ := by
    simp only [μ]
    field_simp [ha0.ne']
    ring
  rw [hdiff]
  ring

lemma unifPlusNegBinPMF_eq (h j : ℕ) (a : ℝ) (y : ℕ) :
    unifPlusNegBinPMF h j a y =
      (1 / (h : ℝ)) * ∑ r : Fin h, if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0 := by
  unfold unifPlusNegBinPMF negBinPMF
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hle
  · have hidx : y - r.val - 1 = j + (y - j - r.val) - 1 := by omega
    rw [hidx]
  · rfl

lemma unifPlusNegBinPMF_nonneg (h j : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (y : ℕ) :
    0 ≤ unifPlusNegBinPMF h j a y := by
  rw [unifPlusNegBinPMF_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
  split_ifs
  · exact negBinPMF_nonneg j ha0 ha1 _
  · exact le_rfl

lemma hasSum_unifPlusNegBinPMF (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (unifPlusNegBinPMF h j a) 1 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hshift : ∀ r : Fin h,
      HasSum (fun y : ℕ => if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0) 1 := by
    intro r
    have hnb := hasSum_negBinPMF j hj ha0 ha1
    have hsh : HasSum (fun y : ℕ =>
        if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0)
        (∑ y ∈ Finset.range (j + r.val),
          (if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0) + 1) := by
      refine (hasSum_nat_add_iff' (j + r.val)).mp ?_
      rw [add_sub_cancel_left]
      refine hnb.congr_fun fun s => ?_
      have hle : j + r.val ≤ s + (j + r.val) := by omega
      have hsub : s + (j + r.val) - j - r.val = s := by omega
      simp [hle, hsub]
    have hzero : ∑ y ∈ Finset.range (j + r.val),
        (if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hlt : ¬ j + r.val ≤ y := by
          have := Finset.mem_range.mp hy; omega
        simp [hlt]
    rw [hzero, zero_add] at hsh
    exact hsh
  have hsum := (hasSum_sum (s := (Finset.univ : Finset (Fin h))) fun r _ => hshift r).mul_left
    (1 / (h : ℝ))
  have hrhs : (1 / (h : ℝ)) * ∑ _r : Fin h, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hh_pos.ne']
  rw [hrhs] at hsum
  refine hsum.congr_fun fun y => unifPlusNegBinPMF_eq h j a y

lemma unifPlusNegBinPMF_le_one (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : ℕ) :
    unifPlusNegBinPMF h j a y ≤ 1 := by
  have hs := hasSum_unifPlusNegBinPMF h j hh hj ha0 ha1
  calc unifPlusNegBinPMF h j a y
      ≤ ∑' y' : ℕ, unifPlusNegBinPMF h j a y' :=
        hs.summable.le_tsum y (fun k _ => unifPlusNegBinPMF_nonneg h j ha0.le ha1.le k)
    _ = 1 := hs.tsum_eq

lemma summable_unifPlusNegBinPMF_sq (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Summable (fun y : ℕ => (unifPlusNegBinPMF h j a y) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun y => sq_nonneg _) (fun y => ?_)
    (hasSum_unifPlusNegBinPMF h j hh hj ha0 ha1).summable
  have h0 := unifPlusNegBinPMF_nonneg h j ha0.le ha1.le y
  have h1 := unifPlusNegBinPMF_le_one h j hh hj ha0 ha1 y
  nlinarith

/-- Part 4 of `EndToEndCubicLowerProp`: Chebyshev + Cauchy–Schwarz collision lower bound. -/
theorem chebyshev_cs_collision_lower (h j : ℕ) (a lam : ℝ)
    (hh : 1 ≤ h) (hj : 1 ≤ j) (ha0 : 0 < a) (ha1 : a < 1) (hlam : 1 < lam) :
    ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 ≥
      (1 - 1 / lam ^ 2) ^ 2 / ((h : ℝ) + 2 * lam * Real.sqrt (j : ℝ) / a) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by linarith
  let μ : ℝ := (j : ℝ) / a
  let rj : ℝ := lam * Real.sqrt (j : ℝ) / a
  have hrj_pos : 0 < rj := by positivity
  let lo : ℕ := Nat.ceil (μ - rj)
  let hi : ℕ := Nat.floor (μ + (h : ℝ) - 1 + rj)
  let I : Finset ℕ := Finset.Icc lo hi
  -- Step 1: Cardinality bound `|I| ≤ h + 2 * rj`
  have hcard_le : (I.card : ℝ) ≤ (h : ℝ) + 2 * rj := by
    by_cases hle : lo ≤ hi
    · have hcard : (I.card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
        simp only [I, Nat.card_Icc]
        rw [Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one]
        ring
      have hhi_le : (hi : ℝ) ≤ μ + (h : ℝ) - 1 + rj :=
        Nat.floor_le (by
          have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
          linarith [div_pos hj_pos ha0])
      rw [hcard]
      rcases le_or_gt 0 (μ - rj) with hμr | hμr
      · have hlo_ge : μ - rj ≤ (lo : ℝ) := Nat.le_ceil (μ - rj)
        linarith
      · have hlo0 : (lo : ℝ) = 0 := by
          simp only [lo]
          exact_mod_cast Nat.ceil_eq_zero.mpr hμr.le
        linarith
    · have hemp : I = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      linarith
  -- Step 2: Chebyshev lower bound on the probability mass inside `I`
  let good : ℕ → Prop := fun s => |((j + s : ℝ) - μ)| ≤ rj
  have hcheb : 1 - 1 / lam ^ 2 ≤
      ∑' s : ℕ, if good s then negBinPMF j a s else 0 := by
    have hnb_sum := hasSum_negBinPMF j hj ha0 ha1
    have hvar_sum := hasSum_negBinPMF_var j hj ha0 ha1
    have hbad_summ : Summable (fun s : ℕ => if good s then 0 else negBinPMF j a s) :=
      Summable.of_nonneg_of_le
        (fun s => by split_ifs <;> [exact le_rfl; exact negBinPMF_nonneg j ha0.le ha1.le s])
        (fun s => by split_ifs <;> [exact negBinPMF_nonneg j ha0.le ha1.le s; exact le_rfl])
        hnb_sum.summable
    have hgood_summ : Summable (fun s : ℕ => if good s then negBinPMF j a s else 0) :=
      Summable.of_nonneg_of_le
        (fun s => by split_ifs <;> [exact negBinPMF_nonneg j ha0.le ha1.le s; exact le_rfl])
        (fun s => by split_ifs <;> [exact le_rfl; exact negBinPMF_nonneg j ha0.le ha1.le s])
        hnb_sum.summable
    have hsplit : (∑' s : ℕ, if good s then negBinPMF j a s else 0) +
        (∑' s : ℕ, if good s then 0 else negBinPMF j a s) = 1 := by
      rw [← hgood_summ.tsum_add hbad_summ]
      have heq : (fun s : ℕ => (if good s then negBinPMF j a s else 0) +
          (if good s then 0 else negBinPMF j a s)) = negBinPMF j a := by
        funext s; split_ifs <;> ring
      rw [heq, hnb_sum.tsum_eq]
    have hbad_le : (∑' s : ℕ, if good s then 0 else negBinPMF j a s) ≤ 1 / lam ^ 2 := by
      have hpt : ∀ s : ℕ, (if good s then 0 else negBinPMF j a s) ≤
          (1 / rj ^ 2) * (((j + s : ℝ) - μ) ^ 2 * negBinPMF j a s) := by
        intro s
        by_cases hg : good s
        · simp only [hg, ↓reduceIte]
          exact mul_nonneg (by positivity)
            (mul_nonneg (sq_nonneg _) (negBinPMF_nonneg j ha0.le ha1.le s))
        · simp only [hg, ↓reduceIte]
          have hgt : rj < |((j + s : ℝ) - μ)| := not_le.mp hg
          have hsq : rj ^ 2 ≤ ((j + s : ℝ) - μ) ^ 2 := by
            have hsq_abs : |((j + s : ℝ) - μ)| ^ 2 = ((j + s : ℝ) - μ) ^ 2 := sq_abs _
            nlinarith [abs_nonneg ((j + s : ℝ) - μ)]
          have hdiv : 1 ≤ (1 / rj ^ 2) * ((j + s : ℝ) - μ) ^ 2 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hrj_pos)]
            linarith
          have hmul := mul_le_mul_of_nonneg_right hdiv (negBinPMF_nonneg j ha0.le ha1.le s)
          simpa only [one_mul, mul_assoc] using hmul
      calc (∑' s : ℕ, if good s then 0 else negBinPMF j a s)
          ≤ ∑' s : ℕ, (1 / rj ^ 2) * (((j + s : ℝ) - μ) ^ 2 * negBinPMF j a s) :=
            hbad_summ.tsum_le_tsum hpt (hvar_sum.summable.mul_left _)
        _ = (1 / rj ^ 2) * ((j : ℝ) * (1 - a) / a ^ 2) := by
            rw [tsum_mul_left, hvar_sum.tsum_eq]
        _ = (1 - a) / lam ^ 2 := by
            have hrj_sq : rj ^ 2 = lam ^ 2 * (j : ℝ) / a ^ 2 := by
              simp only [rj]
              rw [div_pow, mul_pow, Real.sq_sqrt hj_pos.le]
            rw [hrj_sq]
            field_simp [ha0.ne', hj_pos.ne', hlam_pos.ne']
        _ ≤ 1 / lam ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg lam)
    linarith
  -- Step 3: Every good `s` and every `r : Fin h` lands in `I`, so mass on `I` ≥ `1 - 1/lam^2`
  have hmass : 1 - 1 / lam ^ 2 ≤ ∑ y ∈ I, unifPlusNegBinPMF h j a y := by
    simp_rw [unifPlusNegBinPMF_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ r : Fin h,
        (∑' s : ℕ, if good s then negBinPMF j a s else 0) ≤
          ∑ y ∈ I, if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0 := by
      intro r
      -- The good `s` form a subset of `Finset.range (hi + 1)` via `s ↦ j + s + r.val ∈ I`
      have hgood_in_I : ∀ s : ℕ, good s → j + s + r.val ∈ I := by
        intro s hs
        have habs := abs_le.mp hs
        have hlo_le : lo ≤ j + s + r.val := by
          refine Nat.ceil_le.mpr ?_
          push_cast
          linarith
        have hhi_ge : j + s + r.val ≤ hi := by
          refine Nat.le_floor ?_
          have hr_le : (r.val : ℝ) ≤ (h : ℝ) - 1 := by
            have : r.val + 1 ≤ h := r.isLt
            have hcast : (r.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast this
            linarith
          push_cast
          linarith
        exact Finset.mem_Icc.mpr ⟨hlo_le, hhi_ge⟩
      have hsupp_fin : ∀ s : ℕ, s ∉ Finset.range (hi + 1) →
          (if good s then negBinPMF j a s else 0) = 0 := by
        intro s hs
        by_cases hg : good s
        · have hmem := Finset.mem_Icc.mp (hgood_in_I s hg)
          have : s < hi + 1 := by omega
          exact absurd (Finset.mem_range.mpr this) hs
        · simp [hg]
      rw [tsum_eq_sum hsupp_fin]
      let Sgood : Finset ℕ := (Finset.range (hi + 1)).filter good
      have hfilt : (∑ s ∈ Finset.range (hi + 1), if good s then negBinPMF j a s else 0) =
          ∑ s ∈ Sgood, negBinPMF j a s := by
        rw [Finset.sum_filter]
      rw [hfilt]
      have hinj : ∀ s₁ ∈ Sgood, ∀ s₂ ∈ Sgood, j + s₁ + r.val = j + s₂ + r.val → s₁ = s₂ :=
        fun _ _ _ _ h12 => by omega
      have hsub : Sgood.image (fun s => j + s + r.val) ⊆ I := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
        exact hgood_in_I s (Finset.mem_filter.mp hs).2
      calc ∑ s ∈ Sgood, negBinPMF j a s
          = ∑ s ∈ Sgood,
              (if j + r.val ≤ j + s + r.val then negBinPMF j a ((j + s + r.val) - j - r.val)
                else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hle : j + r.val ≤ j + s + r.val := by omega
            have hsub' : j + s + r.val - j - r.val = s := by omega
            simp [hle, hsub']
        _ = ∑ y ∈ Sgood.image (fun s => j + s + r.val),
              (if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0) :=
            (Finset.sum_image (f := fun y =>
              if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0) hinj).symm
        _ ≤ ∑ y ∈ I, if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by
              split_ifs <;> [exact negBinPMF_nonneg j ha0.le ha1.le _; exact le_rfl]
    have hsum_le :
        (h : ℝ) * (∑' s : ℕ, if good s then negBinPMF j a s else 0) ≤
          ∑ r : Fin h, ∑ y ∈ I, if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0 := by
      calc (h : ℝ) * (∑' s : ℕ, if good s then negBinPMF j a s else 0)
          = ∑ _r : Fin h, ∑' s : ℕ, if good s then negBinPMF j a s else 0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ r : Fin h, ∑ y ∈ I, if j + r.val ≤ y then negBinPMF j a (y - j - r.val) else 0 :=
            Finset.sum_le_sum fun r _ => hinner r
    have hdiv := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (h : ℝ) by positivity)
    have hcancel : (1 / (h : ℝ)) * ((h : ℝ) * (∑' s : ℕ, if good s then negBinPMF j a s else 0)) =
        ∑' s : ℕ, if good s then negBinPMF j a s else 0 := by
      field_simp [hh_pos.ne']
    linarith
  -- Step 4: Cauchy–Schwarz on `I`
  have h1m_pos : 0 < 1 - 1 / lam ^ 2 := by
    have hlam_sq : 1 < lam ^ 2 := by nlinarith
    have : 1 / lam ^ 2 < 1 := (div_lt_one (by positivity)).mpr hlam_sq
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (unifPlusNegBinPMF h j a)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_le : (1 - 1 / lam ^ 2) ^ 2 ≤ (I.card : ℝ) * ∑ y ∈ I, (unifPlusNegBinPMF h j a y) ^ 2 :=
    le_trans (pow_le_pow_left₀ h1m_pos.le hmass 2) hcs
  have hfin_le_tsum :
      ∑ y ∈ I, (unifPlusNegBinPMF h j a y) ^ 2 ≤ ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 :=
    (summable_unifPlusNegBinPMF_sq h j hh hj ha0 ha1).sum_le_tsum I (fun y _ => sq_nonneg _)
  have hden_pos : 0 < (h : ℝ) + 2 * rj := by linarith
  have hsq_le' : (1 - 1 / lam ^ 2) ^ 2 ≤
      ((h : ℝ) + 2 * rj) * ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 := by
    calc (1 - 1 / lam ^ 2) ^ 2
        ≤ (I.card : ℝ) * ∑ y ∈ I, (unifPlusNegBinPMF h j a y) ^ 2 := hsq_le
      _ ≤ ((h : ℝ) + 2 * rj) * ∑ y ∈ I, (unifPlusNegBinPMF h j a y) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((h : ℝ) + 2 * rj) * ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 :=
          mul_le_mul_of_nonneg_left hfin_le_tsum hden_pos.le
  have hdiv_le : (1 - 1 / lam ^ 2) ^ 2 / ((h : ℝ) + 2 * rj) ≤
      ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have hden_eq : (h : ℝ) + 2 * rj = (h : ℝ) + 2 * lam * Real.sqrt (j : ℝ) / a := by
    simp only [rj]; ring
  rw [← hden_eq]
  exact hdiv_le

/-! ### Part 3: Discrete Jacobi `θ₃` Gibbs Entropy Bound -/

lemma summable_theta3_nat {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => Real.exp (-β * (n : ℝ) ^ 2)) := by
  have hlt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-β)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  nlinarith

lemma summable_theta3_int {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℤ => Real.exp (-β * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_theta3_nat hβ
  · have heq : (fun n : ℕ => Real.exp (-β * (((-(n : ℤ)) : ℤ) : ℝ) ^ 2)) =
        fun n : ℕ => Real.exp (-β * (n : ℝ) ^ 2) := by
      funext n; simp
    rw [heq]
    exact summable_theta3_nat hβ

lemma one_le_theta3 {β : ℝ} (hβ : 0 < β) : 1 ≤ theta3 β := by
  unfold theta3
  have h0 : Real.exp (-β * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [← h0]
  exact (summable_theta3_int hβ).le_tsum 0 (fun k _ => (Real.exp_pos _).le)

lemma theta3_pos {β : ℝ} (hβ : 0 < β) : 0 < theta3 β := by
  linarith [one_le_theta3 hβ]

lemma log_theta3_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ Real.log (theta3 β) :=
  Real.log_nonneg (one_le_theta3 hβ)

/-- Part 5 of `EndToEndCubicLowerProp`: discrete `θ₃` Gibbs entropy bound on `ℤ`. -/
theorem discrete_gibbs_theta3_entropy_bound (p : ℤ → ℝ)
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑' k : ℤ, p k = 1)
    (V β : ℝ) (hβ : 0 < β) (hvar_summ : Summable (fun k : ℤ => (k : ℝ) ^ 2 * p k))
    (hvar : ∑' k : ℤ, (k : ℝ) ^ 2 * p k ≤ V) :
    (∑' k : ℤ, if p k = 0 then 0 else -p k * Real.log (p k)) ≤
      β * V + Real.log (theta3 β) := by
  have hp_summ : Summable p := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hp_sum
    norm_num at hp_sum
  have hth_summ : Summable (fun k : ℤ => Real.exp (-β * (k : ℝ) ^ 2)) := summable_theta3_int hβ
  have hth_pos : 0 < theta3 β := theta3_pos hβ
  let q : ℤ → ℝ := fun k => Real.exp (-β * (k : ℝ) ^ 2) / theta3 β
  have hq_pos : ∀ k : ℤ, 0 < q k := fun k => div_pos (Real.exp_pos _) hth_pos
  have hq_summ : Summable q := hth_summ.div_const (theta3 β)
  have hq_sum : ∑' k : ℤ, q k = 1 := by
    simp only [q, tsum_div_const]
    exact div_self hth_pos.ne'
  let h : ℤ → ℝ := fun k => if p k = 0 then 0 else -p k * Real.log (p k)
  let rhs : ℤ → ℝ := fun k =>
    β * ((k : ℝ) ^ 2 * p k) + (Real.log (theta3 β) - 1) * p k + q k
  have hh_nonneg : ∀ k : ℤ, 0 ≤ h k := by
    intro k
    simp only [h]
    rcases eq_or_lt_of_le (hp_nonneg k) with hp0 | hp_pos
    · simp [← hp0]
    · simp only [hp_pos.ne', ↓reduceIte]
      have hp_le1 : p k ≤ 1 := by
        calc p k ≤ ∑' m : ℤ, p m := hp_summ.le_tsum k (fun m _ => hp_nonneg m)
          _ = 1 := hp_sum
      have hlog : Real.log (p k) ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
      nlinarith
  have hh_le : ∀ k : ℤ, h k ≤ rhs k := by
    intro k
    simp only [h, rhs]
    rcases eq_or_lt_of_le (hp_nonneg k) with hp0 | hp_pos
    · simp only [← hp0, ↓reduceIte, mul_zero, add_zero, zero_add]
      exact (hq_pos k).le
    · simp only [hp_pos.ne', ↓reduceIte]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos k) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [Real.log_div (hq_pos k).ne' hp_pos.ne'] at hmul
      have hlogq : Real.log (q k) = -β * (k : ℝ) ^ 2 - Real.log (theta3 β) := by
        simp only [q]
        rw [Real.log_div (Real.exp_pos _).ne' hth_pos.ne', Real.log_exp]
      have hcancel : p k * (q k / p k - 1) = q k - p k := by
        field_simp [hp_pos.ne']
      rw [hlogq, hcancel] at hmul
      linarith
  have hrhs_summ : Summable rhs :=
    ((hvar_summ.mul_left β).add (hp_summ.mul_left (Real.log (theta3 β) - 1))).add hq_summ
  have hh_summ : Summable h := Summable.of_nonneg_of_le hh_nonneg hh_le hrhs_summ
  have htsum_le := hh_summ.tsum_le_tsum hh_le hrhs_summ
  have hrhs_eval : ∑' k : ℤ, rhs k = β * (∑' k : ℤ, (k : ℝ) ^ 2 * p k) + Real.log (theta3 β) := by
    have h1 := ((hvar_summ.mul_left β).add (hp_summ.mul_left (Real.log (theta3 β) - 1))).tsum_add
      hq_summ
    have h2 := (hvar_summ.mul_left β).tsum_add (hp_summ.mul_left (Real.log (theta3 β) - 1))
    change ∑' k : ℤ, (β * ((k : ℝ) ^ 2 * p k) + (Real.log (theta3 β) - 1) * p k + q k) = _
    rw [h1, h2, tsum_mul_left, tsum_mul_left, hp_sum, hq_sum]
    ring
  rw [hrhs_eval] at htsum_le
  have hβV : β * (∑' k : ℤ, (k : ℝ) ^ 2 * p k) ≤ β * V :=
    mul_le_mul_of_nonneg_left hvar hβ.le
  linarith

/-! ### Part 4: Tier 1 All-`a` Arithmetic Bound (`1 / 800`) -/

lemma log_nine_le : Real.log 9 ≤ 22 / 10 := by
  have hexp : (9 : ℝ) ≤ Real.exp (22 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 22 / 10 by norm_num) 8
    have hsum : (∑ i ∈ Finset.range 8, (22 / 10 : ℝ) ^ i / (i.factorial : ℝ)) ≥ 9 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  calc Real.log 9 ≤ Real.log (Real.exp (22 / 10)) := Real.log_le_log (by norm_num) hexp
    _ = 22 / 10 := Real.log_exp _

lemma exp_neg_le_inv_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ))⁻¹ := by
  have hlb := Real.sum_le_exp_of_nonneg hx 6
  have hsum_pos : 0 < ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ) := by
    have h0 : (1 : ℝ) ≤ ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ) := by
      have hmem : (0 : ℕ) ∈ Finset.range 6 := by simp
      have hle := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
      simpa using hle
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos hlb

lemma exp_neg_le_inv_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ))⁻¹ := by
  have hlb := Real.sum_le_exp_of_nonneg hx 4
  have hsum_pos : 0 < ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) := by
    have h0 : (1 : ℝ) ≤ ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) := by
      have hle := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (by simp : (0 : ℕ) ∈ Finset.range 4)
      simpa using hle
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hsum_pos hlb

lemma theta3_eq_one_add_two_tsum_succ {β : ℝ} (hβ : 0 < β) :
    theta3 β = 1 + 2 * ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  unfold theta3
  have hnat : Summable (fun n : ℕ => Real.exp (-β * (n : ℝ) ^ 2)) := summable_theta3_nat hβ
  have hsucc : Summable (fun n : ℕ => Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hnat
  have hneg_summ : Summable (fun n : ℕ => Real.exp (-β * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2)) := by
    have heq : (fun n : ℕ => Real.exp (-β * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2)) =
        fun n : ℕ => Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      funext n; congr 1; push_cast; ring
    rw [heq]
    exact hsucc
  have hsplit : ∑' k : ℤ, Real.exp (-β * (k : ℝ) ^ 2) =
      (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2)) +
        ∑' n : ℕ, Real.exp (-β * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) :=
    tsum_of_nat_of_neg_add_one (f := fun k : ℤ => Real.exp (-β * (k : ℝ) ^ 2))
      (by simpa using hnat) hneg_summ
  rw [hsplit]
  have hneg : (∑' n : ℕ, Real.exp (-β * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; funext n; congr 1; push_cast; ring
  have hnat_split : ∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) =
      Real.exp (-β * ((0 : ℕ) : ℝ) ^ 2) + ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    hnat.tsum_eq_zero_add
  rw [hneg, hnat_split]
  simp only [Nat.cast_zero, sq, mul_zero, Real.exp_zero]
  ring

lemma theta3_three_twentieths_le : theta3 (3 / 20) ≤ 465 / 100 := by
  have hβ : (0 : ℝ) < 3 / 20 := by norm_num
  rw [theta3_eq_one_add_two_tsum_succ hβ]
  let f : ℕ → ℝ := fun n => Real.exp (-(3 / 20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hf_summ : Summable f := (summable_nat_add_iff 1).mpr (summable_theta3_nat hβ)
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range 7, f n) + ∑' n : ℕ, f (n + 7) :=
    (hf_summ.sum_add_tsum_nat_add 7).symm
  change 1 + 2 * ∑' n : ℕ, f n ≤ 465 / 100
  rw [hsplit]
  -- Finite part: k = 1..7 bounded via 6-term Taylor lower bound on exp(0.15 * k^2)
  have hfin : ∑ n ∈ Finset.range 7, f n ≤
      ∑ n ∈ Finset.range 7,
        (∑ i ∈ Finset.range 6, ((3 / 20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) ^ i / (i.factorial : ℝ))⁻¹ := by
    refine Finset.sum_le_sum fun n _ => ?_
    have heq : f n = Real.exp (-((3 / 20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      simp only [f]; ring_nf
    rw [heq]
    exact exp_neg_le_inv_taylor6 (by positivity)
  -- Geometric tail part: for m = n + 8 ≥ 8, (3/20)*m^2 ≥ (12/10)*m
  let r : ℝ := (∑ i ∈ Finset.range 4, (12 / 10 : ℝ) ^ i / (i.factorial : ℝ))⁻¹
  have hr_ge : Real.exp (-(12 / 10 : ℝ)) ≤ r := exp_neg_le_inv_taylor4 (by norm_num)
  have hr_nonneg : 0 ≤ r := by
    simp only [r]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hr_lt1 : r < 1 := by
    simp only [r]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have htail : ∑' n : ℕ, f (n + 7) ≤ r ^ 8 * (1 - r)⁻¹ := by
    have hgeom : HasSum (fun n : ℕ => r ^ 8 * r ^ n) (r ^ 8 * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt1).mul_left (r ^ 8)
    have hf7_summ : Summable (fun n : ℕ => f (n + 7)) := (summable_nat_add_iff 7).mpr hf_summ
    have hpt : ∀ n : ℕ, f (n + 7) ≤ r ^ 8 * r ^ n := by
      intro n
      have hpow : r ^ 8 * r ^ n = r ^ (n + 8) := by rw [← pow_add, Nat.add_comm]
      rw [hpow]
      have hge8 : (8 : ℝ) ≤ ((n + 8 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ n + 8 by omega)
      have hexp_le : f (n + 7) ≤ Real.exp (-(12 / 10 : ℝ) * ((n + 8 : ℕ) : ℝ)) := by
        simp only [f]
        refine Real.exp_le_exp.mpr ?_
        have hcast : ((n + 7 + 1 : ℕ) : ℝ) = ((n + 8 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        nlinarith
      calc f (n + 7) ≤ Real.exp (-(12 / 10 : ℝ) * ((n + 8 : ℕ) : ℝ)) := hexp_le
        _ = (Real.exp (-(12 / 10 : ℝ))) ^ (n + 8) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ r ^ (n + 8) := pow_le_pow_left₀ (Real.exp_pos _).le hr_ge (n + 8)
    calc ∑' n : ℕ, f (n + 7)
        ≤ ∑' n : ℕ, r ^ 8 * r ^ n := hf7_summ.tsum_le_tsum hpt hgeom.summable
      _ = r ^ 8 * (1 - r)⁻¹ := hgeom.tsum_eq
  have hnum : 1 + 2 *
      ((∑ n ∈ Finset.range 7,
        (∑ i ∈ Finset.range 6, ((3 / 20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) ^ i / (i.factorial : ℝ))⁻¹) +
        r ^ 8 * (1 - r)⁻¹) ≤ 465 / 100 := by
    simp only [r]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma log_theta3_three_twentieths_le : Real.log (theta3 (3 / 20)) ≤ 154 / 100 := by
  have hpos : 0 < theta3 (3 / 20) := theta3_pos (by norm_num)
  have hexp : (465 / 100 : ℝ) ≤ Real.exp (154 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 154 / 100 by norm_num) 7
    have hsum : (∑ i ∈ Finset.range 7, (154 / 100 : ℝ) ^ i / (i.factorial : ℝ)) ≥ 465 / 100 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  calc Real.log (theta3 (3 / 20))
      ≤ Real.log (465 / 100) := Real.log_le_log hpos theta3_three_twentieths_le
    _ ≤ Real.log (Real.exp (154 / 100)) := Real.log_le_log (by norm_num) hexp
    _ = 154 / 100 := Real.log_exp _

/-- Antiderivative lower bound for `∑_{j=1}^ℓ 1 / (c + √j)` via MVT telescoping (zero integrals!). -/
lemma sum_Icc_inv_add_sqrt_ge {c : ℝ} (hc : 0 < c) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * Real.sqrt (ℓ : ℝ) - 2 * c * Real.log (1 + Real.sqrt (ℓ : ℝ) / c) - 1 / c ≤
      ∑ j ∈ Finset.Icc 1 ℓ, 1 / (c + Real.sqrt (j : ℝ)) := by
  let G : ℝ → ℝ := fun u => 2 * Real.sqrt u - 2 * c * Real.log (c + Real.sqrt u)
  have hG_cont : ContinuousOn G (Set.Ici 0) := by
    have h1 : ContinuousOn (fun u : ℝ => 2 * Real.sqrt u) (Set.Ici 0) :=
      continuousOn_const.mul Real.continuous_sqrt.continuousOn
    have h2 : ContinuousOn (fun u : ℝ => c + Real.sqrt u) (Set.Ici 0) :=
      continuousOn_const.add Real.continuous_sqrt.continuousOn
    have hne : ∀ u ∈ Set.Ici (0 : ℝ), c + Real.sqrt u ≠ 0 := fun u _ =>
      (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg u)).ne'
    exact h1.sub (continuousOn_const.mul (h2.log hne))
  have hG_deriv : ∀ u : ℝ, 0 < u → HasDerivAt G (1 / (c + Real.sqrt u)) u := by
    intro u hu
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * u ^ (((1 : ℝ) / 2) - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      have heq : Real.sqrt = fun x : ℝ => x ^ ((1 : ℝ) / 2) := funext Real.sqrt_eq_rpow
      rw [heq]
      convert hpow using 1
      have hrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      have hpow_neg : u ^ (((1 : ℝ) / 2) - 1) = (Real.sqrt u)⁻¹ := by
        rw [show ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hu.le,
          ← Real.sqrt_eq_rpow]
      rw [hpow_neg, Real.sqrt_eq_rpow]
      have hpow_ne : u ^ ((1 : ℝ) / 2) ≠ 0 := by rw [← Real.sqrt_eq_rpow]; exact hrt_pos.ne'
      field_simp [hpow_ne]
    have hsum : HasDerivAt (fun x : ℝ => c + Real.sqrt x) (1 / (2 * Real.sqrt u)) u := by
      simpa using hsq.const_add c
    have hpos : c + Real.sqrt u ≠ 0 := (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg u)).ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log (c + Real.sqrt x))
        ((1 / (2 * Real.sqrt u)) / (c + Real.sqrt u)) u := hsum.log hpos
    have hsub := (hsq.const_mul 2).sub (hlog.const_mul (2 * c))
    convert hsub using 1
    have hrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    field_simp [hrt_pos.ne', hpos]
    ring
  -- Step 1: On `[a, a + 1]` for `a ≥ 0`, `G(a + 1) - G(a) ≤ 1 / (c + √a)`
  have hstep : ∀ a : ℝ, 0 ≤ a → G (a + 1) - G a ≤ 1 / (c + Real.sqrt a) := by
    intro a ha
    have hlt : a < a + 1 := by linarith
    have hcont : ContinuousOn G (Set.Icc a (a + 1)) :=
      hG_cont.mono fun u hu => le_trans ha hu.1
    have hdiff : ∀ u ∈ Set.Ioo a (a + 1), HasDerivAt G (1 / (c + Real.sqrt u)) u :=
      fun u hu => hG_deriv u (lt_of_le_of_lt ha hu.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun u => 1 / (c + Real.sqrt u))
      hlt hcont hdiff
    have hdiff_eq : G (a + 1) - G a = 1 / (c + Real.sqrt ξ) := by
      have : a + 1 - a = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    rw [hdiff_eq]
    have hrt_le : Real.sqrt a ≤ Real.sqrt ξ := Real.sqrt_le_sqrt hξ.1.le
    exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg a)) (by linarith)
  -- Step 2: `G(ℓ + 1) ≥ G(ℓ)` since `G' > 0`
  have hG_mono : G (ℓ : ℝ) ≤ G ((ℓ + 1 : ℕ) : ℝ) := by
    have hlt : (ℓ : ℝ) < (ℓ : ℝ) + 1 := by linarith
    have hcont : ContinuousOn G (Set.Icc (ℓ : ℝ) ((ℓ : ℝ) + 1)) :=
      hG_cont.mono fun u hu => le_trans (Nat.cast_nonneg ℓ) hu.1
    have hdiff : ∀ u ∈ Set.Ioo (ℓ : ℝ) ((ℓ : ℝ) + 1), HasDerivAt G (1 / (c + Real.sqrt u)) u :=
      fun u hu => hG_deriv u (lt_of_le_of_lt (Nat.cast_nonneg ℓ) hu.1)
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope G (fun u => 1 / (c + Real.sqrt u))
      hlt hcont hdiff
    have hge : 0 ≤ G ((ℓ : ℝ) + 1) - G (ℓ : ℝ) := by
      have : (ℓ : ℝ) + 1 - (ℓ : ℝ) = 1 := by ring
      rw [this, div_one] at hslope
      rw [← hslope]
      exact one_div_nonneg.mpr (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg ξ)).le
    have hcast : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
  -- Step 3: Telescope `∑_{j=1}^ℓ (G(j + 1) - G(j)) = G(ℓ + 1) - G(1)`
  have htele : ∑ j ∈ Finset.Icc 1 ℓ, (G ((j + 1 : ℕ) : ℝ) - G (j : ℝ)) =
      G ((ℓ + 1 : ℕ) : ℝ) - G (1 : ℝ) := by
    have hind : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ Finset.Icc 1 n, (G ((j + 1 : ℕ) : ℝ) - G (j : ℝ)) =
          G ((n + 1 : ℕ) : ℝ) - G (1 : ℝ) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      clear hn
      induction m with
      | zero =>
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        ring
    exact hind ℓ hℓ
  have hsum_ge : G ((ℓ + 1 : ℕ) : ℝ) - G (1 : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 ℓ, 1 / (c + Real.sqrt (j : ℝ)) := by
    rw [← htele]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hstep (j : ℝ) (Nat.cast_nonneg j)
  have h01 : G (1 : ℝ) - G 0 ≤ 1 / c := by
    have h := hstep 0 le_rfl
    simpa using h
  have hG0ℓ : G (ℓ : ℝ) - G 0 = 2 * Real.sqrt (ℓ : ℝ) - 2 * c * Real.log (1 + Real.sqrt (ℓ : ℝ) / c) := by
    simp only [G, Real.sqrt_zero, mul_zero, add_zero, zero_sub]
    have hlog : Real.log (c + Real.sqrt (ℓ : ℝ)) - Real.log c =
        Real.log (1 + Real.sqrt (ℓ : ℝ) / c) := by
      rw [← Real.log_div (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _)).ne' hc.ne']
      congr 1
      field_simp [hc.ne']
    rw [← hlog]
    ring
  linarith

/-- Part 6 of `EndToEndCubicLowerProp`: Tier 1 all-`a` arithmetic lower bound `1 / 800`. -/
theorem cubic_lower_bound_all_a_tier1 (a κ : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    let ch : ℝ := 3 / 5
    let K0 : ℝ := 40
    let β : ℝ := 3 / 20
    let ℓ : ℕ := Nat.ceil ((K0 / (κ ^ 2 * a)) ^ 2)
    let h : ℕ := Nat.ceil (ch * Real.sqrt (ℓ : ℝ) / a)
    let segGain : ℝ :=
      (κ ^ 2 / 2) * ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2
    let segEnt : ℝ := β * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β)
    a * ((segGain - segEnt) / (ℓ : ℝ)) ≥ κ ^ 4 * a ^ 3 / 800 := by
  intro ch K0 β ℓ h segGain segEnt
  have hκa_pos : 0 < κ ^ 2 * a := by positivity
  have hκa_lt1 : κ ^ 2 * a < 1 := by
    have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  let x : ℝ := K0 / (κ ^ 2 * a)
  have hx_ge40 : 40 ≤ x := by
    simp only [x, K0]
    rw [le_div_iff₀ hκa_pos]
    nlinarith
  have hx2_le_ℓ : x ^ 2 ≤ (ℓ : ℝ) := Nat.le_ceil (x ^ 2)
  have hℓ_lt : (ℓ : ℝ) < x ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have hℓ_ge1600 : (1600 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ_ge1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hrtℓ_ge40 : 40 ≤ Real.sqrt (ℓ : ℝ) := by
    rw [show (40 : ℝ) = Real.sqrt (40 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrtℓ_ge_x : x ≤ Real.sqrt (ℓ : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)]
    exact Real.sqrt_le_sqrt hx2_le_ℓ
  have hrtℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := by linarith
  -- Bounds on `h`: `1 ≤ h` and `(h : ℝ) ≤ (5 / 8) * √ℓ / a`
  have hh_ge1 : 1 ≤ h := by
    have hpos : 0 < ch * Real.sqrt (ℓ : ℝ) / a := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hh_le : (h : ℝ) ≤ (5 / 8 : ℝ) * Real.sqrt (ℓ : ℝ) / a := by
    have hlt : (h : ℝ) < ch * Real.sqrt (ℓ : ℝ) / a + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (1 / 40 : ℝ) * Real.sqrt (ℓ : ℝ) / a := by
      rw [le_div_iff₀ ha0]
      nlinarith
    simp only [ch] at hlt
    have hsum : (3 / 5 : ℝ) * Real.sqrt (ℓ : ℝ) / a + (1 / 40 : ℝ) * Real.sqrt (ℓ : ℝ) / a =
        (5 / 8 : ℝ) * Real.sqrt (ℓ : ℝ) / a := by ring
    linarith
  -- Step 1: Apply `chebyshev_cs_collision_lower` with `lam = 5 / 2`
  let c : ℝ := (1 / 8 : ℝ) * Real.sqrt (ℓ : ℝ)
  have hc_pos : 0 < c := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 ℓ,
      (441 / 3125 : ℝ) * a * (1 / (c + Real.sqrt (j : ℝ))) ≤
        ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcs := chebyshev_cs_collision_lower h j a (5 / 2) hh_ge1 hj1 ha0 ha1 (by norm_num)
    have hden_le : (h : ℝ) + 2 * (5 / 2 : ℝ) * Real.sqrt (j : ℝ) / a ≤
        5 * (c + Real.sqrt (j : ℝ)) / a := by
      simp only [c]
      have : (5 / 8 : ℝ) * Real.sqrt (ℓ : ℝ) / a + 2 * (5 / 2 : ℝ) * Real.sqrt (j : ℝ) / a =
          5 * ((1 / 8 : ℝ) * Real.sqrt (ℓ : ℝ) + Real.sqrt (j : ℝ)) / a := by ring
      linarith
    have hden_pos : 0 < (h : ℝ) + 2 * (5 / 2 : ℝ) * Real.sqrt (j : ℝ) / a := by positivity
    have hnum_eq : (1 - 1 / (5 / 2 : ℝ) ^ 2) ^ 2 = 441 / 625 := by norm_num
    rw [hnum_eq] at hcs
    have hmon : (441 / 625 : ℝ) / (5 * (c + Real.sqrt (j : ℝ)) / a) ≤
        (441 / 625 : ℝ) / ((h : ℝ) + 2 * (5 / 2 : ℝ) * Real.sqrt (j : ℝ) / a) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hrew : (441 / 625 : ℝ) / (5 * (c + Real.sqrt (j : ℝ)) / a) =
        (441 / 3125 : ℝ) * a * (1 / (c + Real.sqrt (j : ℝ))) := by
      have hc_add_ne : c + Real.sqrt (j : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hc_pos (Real.sqrt_nonneg _)).ne'
      field_simp [ha0.ne', hc_add_ne]
      ring
    linarith
  have hsum_lb : (441 / 3125 : ℝ) * a *
      (2 * Real.sqrt (ℓ : ℝ) - 2 * c * Real.log (1 + Real.sqrt (ℓ : ℝ) / c) - 1 / c) ≤
      ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 := by
    calc (441 / 3125 : ℝ) * a *
          (2 * Real.sqrt (ℓ : ℝ) - 2 * c * Real.log (1 + Real.sqrt (ℓ : ℝ) / c) - 1 / c)
        ≤ (441 / 3125 : ℝ) * a * ∑ j ∈ Finset.Icc 1 ℓ, 1 / (c + Real.sqrt (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_add_sqrt_ge hc_pos ℓ hℓ_ge1) (by positivity)
      _ = ∑ j ∈ Finset.Icc 1 ℓ, (441 / 3125 : ℝ) * a * (1 / (c + Real.sqrt (j : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 :=
          Finset.sum_le_sum hterm
  -- Step 2: Numerical lower bound on `segGain`
  have hratio : 1 + Real.sqrt (ℓ : ℝ) / c = 9 := by
    simp only [c]
    field_simp [hrtℓ_pos.ne']
    ring
  have hinv_c : 1 / c ≤ 1 / 5 := by
    simp only [c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbracket : (29 / 20 : ℝ) * Real.sqrt (ℓ : ℝ) - 1 / 5 ≤
      2 * Real.sqrt (ℓ : ℝ) - 2 * c * Real.log (1 + Real.sqrt (ℓ : ℝ) / c) - 1 / c := by
    rw [hratio]
    have hlog9 : Real.log 9 ≤ 22 / 10 := log_nine_le
    have h2c : 2 * c = (1 / 4 : ℝ) * Real.sqrt (ℓ : ℝ) := by simp only [c]; ring
    rw [h2c]
    nlinarith
  have hsegGain_lb : (4078 / 1000 : ℝ) ≤ segGain := by
    have hκa_rt : 40 ≤ κ ^ 2 * a * Real.sqrt (ℓ : ℝ) := by
      have hx_mul : κ ^ 2 * a * x = 40 := by
        simp only [x, K0]; field_simp [hκa_pos.ne']
      nlinarith
    have h1 : (κ ^ 2 / 2) * ((441 / 3125 : ℝ) * a *
        ((29 / 20 : ℝ) * Real.sqrt (ℓ : ℝ) - 1 / 5)) ≤ segGain := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left hbracket (by positivity)) hsum_lb
    have h2 : (κ ^ 2 / 2) * ((441 / 3125 : ℝ) * a *
        ((29 / 20 : ℝ) * Real.sqrt (ℓ : ℝ) - 1 / 5)) =
        (441 / 6250 : ℝ) * ((29 / 20 : ℝ) * (κ ^ 2 * a * Real.sqrt (ℓ : ℝ)) -
          (1 / 5 : ℝ) * (κ ^ 2 * a)) := by ring
    rw [h2] at h1
    have h3 : (4078 / 1000 : ℝ) ≤
        (441 / 6250 : ℝ) * ((29 / 20 : ℝ) * (κ ^ 2 * a * Real.sqrt (ℓ : ℝ)) -
          (1 / 5 : ℝ) * (κ ^ 2 * a)) := by
      nlinarith
    have hsum : 1600 / (κ ^ 4 * a ^ 2) + 1 / (κ ^ 4 * a ^ 2) = 1601 / (κ ^ 4 * a ^ 2) := by ring
    linarith
  -- Step 3: Numerical upper bound on `segEnt`
  have hsegEnt_ub : segEnt ≤ 2032 / 1000 := by
    simp only [segEnt, β, ch]
    have hlog := log_theta3_three_twentieths_le
    linarith
  -- Step 4: Combine `(segGain - segEnt) / ℓ` with `ℓ ≤ (1601 / (κ^4 * a^2))`
  have hdiff : (2046 / 1000 : ℝ) ≤ segGain - segEnt := by linarith
  have hℓ_ub : (ℓ : ℝ) ≤ 1601 / (κ ^ 4 * a ^ 2) := by
    have hx2_eq : x ^ 2 = 1600 / (κ ^ 4 * a ^ 2) := by
      simp only [x, K0]
      field_simp [hκa_pos.ne']
      ring
    have h1_le : (1 : ℝ) ≤ 1 / (κ ^ 4 * a ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : (κ ^ 2 * a) ^ 2 < 1 := by nlinarith
      nlinarith
    have hsum : 1600 / (κ ^ 4 * a ^ 2) + 1 / (κ ^ 4 * a ^ 2) = 1601 / (κ ^ 4 * a ^ 2) := by ring
    linarith
  have hstep1 : (2046 / 1000 : ℝ) / (1601 / (κ ^ 4 * a ^ 2)) ≤ (segGain - segEnt) / (ℓ : ℝ) := by
    calc (2046 / 1000 : ℝ) / (1601 / (κ ^ 4 * a ^ 2))
        ≤ (2046 / 1000 : ℝ) / (ℓ : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hℓ_pos hℓ_ub
      _ ≤ (segGain - segEnt) / (ℓ : ℝ) :=
          div_le_div_of_nonneg_right hdiff hℓ_pos.le
  have hstep2 : κ ^ 4 * a ^ 3 / 800 ≤ a * ((2046 / 1000 : ℝ) / (1601 / (κ ^ 4 * a ^ 2))) := by
    have heq : a * ((2046 / 1000 : ℝ) / (1601 / (κ ^ 4 * a ^ 2))) =
        (2046 / 1601000 : ℝ) * (κ ^ 4 * a ^ 3) := by
      field_simp [hκa_pos.ne']
      ring
    rw [heq]
    have hpos3 : 0 < κ ^ 4 * a ^ 3 := by positivity
    nlinarith
  have hstep3 := mul_le_mul_of_nonneg_left hstep1 ha0.le
  linarith

/-! ### Part 5: Test-Pair Cauchy–Schwarz (`κ ≤ 1`) and Fair-Binary Witness -/

/-- Any valid test pair `(f, g, Kf, γ)` automatically satisfies `γ / Kf ≤ 1` by Cauchy–Schwarz. -/
theorem test_pair_kappa_le_one {α β : Type*} [Fintype α] [Fintype β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ) :
    γ / Kf ≤ 1 := by
  let u : α × β → ℝ := fun xy => Real.sqrt (PX xy.1 * W xy.1 xy.2) * f xy.1
  let v : α × β → ℝ := fun xy => Real.sqrt (PX xy.1 * W xy.1 xy.2) * g xy.2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β)) u v
  have hsum_uv : ∑ xy : α × β, u xy * v xy = γ := by
    rw [Fintype.sum_prod_type, ← hcorr]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hnn : 0 ≤ PX x * W x y := mul_nonneg (hPX.1 x) ((hW x).1 y)
    simp only [u, v]
    calc Real.sqrt (PX x * W x y) * f x * (Real.sqrt (PX x * W x y) * g y)
        = (Real.sqrt (PX x * W x y) * Real.sqrt (PX x * W x y)) * f x * g y := by ring
      _ = PX x * W x y * f x * g y := by rw [Real.mul_self_sqrt hnn]
  have hsum_u2 : ∑ xy : α × β, (u xy) ^ 2 ≤ Kf ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrew : ∀ x : α, ∀ y : β, (u (x, y)) ^ 2 = PX x * W x y * (f x) ^ 2 := fun x y => by
      have hnn : 0 ≤ PX x * W x y := mul_nonneg (hPX.1 x) ((hW x).1 y)
      simp only [u, mul_pow, Real.sq_sqrt hnn]
    simp_rw [hrew]
    have hinner : ∀ x : α, ∑ y : β, PX x * W x y * (f x) ^ 2 = PX x * (f x) ^ 2 := fun x => by
      have h1 : ∀ y : β, PX x * W x y * (f x) ^ 2 = (PX x * (f x) ^ 2) * W x y := fun y => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, (hW x).2, mul_one]
    simp_rw [hinner]
    calc ∑ x : α, PX x * (f x) ^ 2
        ≤ ∑ x : α, PX x * Kf ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
          nlinarith [sq_abs (f x), abs_nonneg (f x), hf_bdd x]
      _ = Kf ^ 2 := by rw [← Finset.sum_mul, hPX.2, one_mul]
  have hsum_v2 : ∑ xy : α × β, (v xy) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrew : ∀ y : β, ∀ x : α, (v (x, y)) ^ 2 = (PX x * W x y) * (g y) ^ 2 := fun y x => by
      have hnn : 0 ≤ PX x * W x y := mul_nonneg (hPX.1 x) ((hW x).1 y)
      simp only [v, mul_pow, Real.sq_sqrt hnn]
    simp_rw [hrew, ← Finset.sum_mul]
    exact hg_var
  rw [hsum_uv, hsum_v2, mul_one] at hcs
  have hsq : γ ^ 2 ≤ Kf ^ 2 := le_trans hcs hsum_u2
  have hle : γ ≤ Kf := by nlinarith
  exact (div_le_one hKf).mpr hle

/-- Fair-binary test pair witness: `bernDist (1/2)` and `idChannel` satisfy all test-pair
hypotheses with `f = g = (if b then 1 else -1)`, `Kf = 1`, `γ = 1`, and `γ / Kf = 1`. -/
theorem fair_binary_test_pair :
    let f : Bool → ℝ := fun b => if b then 1 else -1
    IsProb (bernDist (1 / 2)) ∧
    IsStoch (idChannel (α := Bool)) ∧
    (0 < (1 : ℝ)) ∧
    (∑ x : Bool, bernDist (1 / 2) x * f x = 0) ∧
    (∀ x : Bool, |f x| ≤ 1) ∧
    (∑ y : Bool, PY (bernDist (1 / 2)) idChannel y * f y = 0) ∧
    (∑ y : Bool, PY (bernDist (1 / 2)) idChannel y * (f y) ^ 2 = 1) ∧
    (∑ x : Bool, ∑ y : Bool, bernDist (1 / 2) x * idChannel x y * f x * f y = 1) ∧
    ((1 : ℝ) / 1 = 1) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨fun b => by cases b <;> norm_num [bernDist], ?_⟩
    norm_num [Fintype.sum_bool, bernDist]
  · intro x
    refine ⟨fun y => by cases x <;> cases y <;> norm_num [idChannel], ?_⟩
    cases x <;> norm_num [Fintype.sum_bool, idChannel]
  · norm_num [Fintype.sum_bool, bernDist]
  · intro x; cases x <;> norm_num
  · norm_num [Fintype.sum_bool, PY, bernDist, idChannel]
  · norm_num [Fintype.sum_bool, PY, bernDist, idChannel]
  · norm_num [Fintype.sum_bool, bernDist, idChannel]

/-! ### Part 6A: Finite-Space Information-Theory Bridge & Injective Channel Marginalization -/

section FiniteInfoBridge

open ShannonInvestigations.HighDeletionLimit

lemma log2_mul_hBit (x : ℝ) : Real.log 2 * hBit x = hNat x := by
  simp only [hBit, hNat, Real.logb]
  have hne : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp [hne]

lemma log2_mul_ent_eq_sum {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : Ω → ℝ) (X : Ω → α) (s : Finset α) (hs : ∀ ω, X ω ∈ s) :
    Real.log 2 * ent μ X = ∑ a ∈ s, hNat (law μ X a) := by
  rw [ent_eq_sum_of_subset μ X s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => log2_mul_hBit _

lemma ent_const_eq_zero {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (c : α)
    (hconst : ∀ ω, μ ω ≠ 0 → X ω = c) :
    ent μ X = 0 := by
  have heq := ent_congr_of_supp μ X (fun _ => c) hconst
  rw [heq]
  have hsub : ∀ ω : Ω, (fun _ : Ω => c) ω ∈ ({c} : Finset α) := fun _ => Finset.mem_singleton_self c
  rw [ent_eq_sum_of_subset μ (fun _ => c) {c} hsub, Finset.sum_singleton]
  have h1 : law μ (fun _ => c) c = 1 := by
    have hs := sum_law_eq_one_of_subset hμ (fun _ => c) {c} hsub
    simpa using hs
  rw [h1, hBit_one]

lemma ent_fin_le_sum {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) {B : ℕ} (F : Ω → Fin B → γ) :
    ent μ F ≤ ∑ k : Fin B, ent μ (fun ω => F ω k) := by
  rw [ent_fin_eq_sum_condEnt hμ F]
  exact Finset.sum_le_sum fun k _ => condEnt_le_ent hμ _ _

lemma condEnt_fin_eq_sum {Ω γ δ : Type*} [Fintype Ω] [DecidableEq γ] [DecidableEq δ]
    {μ : Ω → ℝ} (hμ : IsDist μ) {B : ℕ} (F : Ω → Fin B → γ) (Z : Ω → δ) :
    condEnt μ F Z =
      ∑ k : Fin B,
        condEnt μ (fun ω => F ω k)
          (fun ω => (tuplePrefix k.1 (Nat.le_of_lt k.2) (F ω), Z ω)) := by
  let sZ := Finset.univ.image Z
  have hsZ : ∀ ω, Z ω ∈ sZ := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  rw [condEnt_eq_sum_of_subset hμ F Z sZ hsZ]
  have hterm : ∀ z ∈ sZ,
      law μ Z z * ent (condDist μ Z z) F =
        ∑ k : Fin B, law μ Z z *
          condEnt (condDist μ Z z) (fun ω => F ω k)
            (fun ω => tuplePrefix k.1 (Nat.le_of_lt k.2) (F ω)) := by
    intro z _
    rcases eq_or_lt_of_le (law_nonneg hμ Z z) with hz0 | hz_pos
    · simp [← hz0]
    · rw [ent_fin_eq_sum_condEnt (isDist_condDist hμ Z hz_pos) F, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [condEnt_pair_eq_sum_of_subset hμ (fun ω => F ω k)
    (fun ω => tuplePrefix k.1 (Nat.le_of_lt k.2) (F ω)) Z sZ hsZ]

lemma hBit_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    hBit (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * hBit (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, hBit_mul, ih, Finset.sum_cons, Finset.erase_cons,
      Finset.mul_sum]
    have hrest :
        ∑ i ∈ s, f a * ((∏ j ∈ s.erase i, f j) * hBit (f i)) =
          ∑ i ∈ s, (∏ j ∈ (Finset.cons a s ha).erase i, f j) * hBit (f i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have herase : (Finset.cons a s ha).erase i =
          Finset.cons a (s.erase i) (by simp [ha]) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_cons]
        constructor
        · rintro ⟨hxi, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxs⟩
        · rintro (rfl | ⟨hxi, hxs⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxs⟩
      rw [herase, Finset.prod_cons]
      ring
    linarith

lemma ent_fin_eq_sum_of_prod_law {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {μ : Ω → ℝ} {B : ℕ} (F : Ω → Fin B → γ) (P : Fin B → γ → ℝ)
    (hP : ∀ k : Fin B, IsProb (P k))
    (hlaw : ∀ f : Fin B → γ, law μ F f = ∏ k : Fin B, P k (f k)) :
    ent μ F = ∑ k : Fin B, ent μ (fun ω => F ω k) := by
  rw [ent_eq_sum_of_subset μ F Finset.univ (fun _ => Finset.mem_univ _)]
  simp_rw [hlaw, hBit_prod Finset.univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmarg : ∀ c : γ, law μ (fun ω => F ω k) c = P k c := by
    intro c
    have h1 : law μ (fun ω => F ω k) c = ∑ f : Fin B → γ, if f k = c then law μ F f else 0 := by
      unfold law
      have hite : ∀ f : Fin B → γ,
          (if f k = c then ∑ ω : Ω, if F ω = f then μ ω else 0 else 0) =
            ∑ ω : Ω, if F ω = f ∧ f k = c then μ ω else 0 := by
        intro f
        by_cases hfk : f k = c <;> simp [hfk]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (F ω)]
      · simp
      · intro f _ hf; simp [Ne.symm hf]
      · intro h; exact absurd (Finset.mem_univ (F ω)) h
    rw [h1]
    simp_rw [hlaw]
    let H : Fin B → γ → ℝ := fun j b => if j = k then (if b = c then P k c else 0) else P j b
    have hprod : ∀ f : Fin B → γ,
        (if f k = c then ∏ j : Fin B, P j (f j) else 0) = ∏ j : Fin B, H j (f j) := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun j => H j (f j)) (Finset.mem_univ k)]
      have hrest :
          ∏ j ∈ Finset.univ.erase k, H j (f j) = ∏ j ∈ Finset.univ.erase k, P j (f j) :=
        Finset.prod_congr rfl fun j hj => by simp [H, (Finset.mem_erase.mp hj).1]
      rw [hrest]
      by_cases hfk : f k = c
      · simp only [hfk, H, ↓reduceIte]
        rw [← hfk, Finset.mul_prod_erase Finset.univ (fun j => P j (f j)) (Finset.mem_univ k)]
      · simp [H, hfk]
    simp_rw [hprod]
    rw [← Fintype.prod_sum H, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k, ∑ b : γ, H j b = 1 :=
      Finset.prod_eq_one fun j hj => by simp [H, (Finset.mem_erase.mp hj).1, (hP j).2]
    rw [hrest, mul_one]
    simp [H]
  rw [ent_eq_sum_of_subset μ (fun ω => F ω k) Finset.univ (fun _ => Finset.mem_univ _)]
  simp_rw [hmarg]
  let H : Fin B → γ → ℝ := fun j b => if j = k then hBit (P k b) else P j b
  have hprod : ∀ f : Fin B → γ,
      (∏ j ∈ Finset.univ.erase k, P j (f j)) * hBit (P k (f k)) = ∏ j : Fin B, H j (f j) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun j => H j (f j)) (Finset.mem_univ k)]
    have hrest :
        ∏ j ∈ Finset.univ.erase k, H j (f j) = ∏ j ∈ Finset.univ.erase k, P j (f j) :=
      Finset.prod_congr rfl fun j hj => by simp [H, (Finset.mem_erase.mp hj).1]
    rw [hrest]
    simp only [H, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum H, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : ∏ j ∈ Finset.univ.erase k, ∑ b : γ, H j b = 1 :=
    Finset.prod_eq_one fun j hj => by simp [H, (Finset.mem_erase.mp hj).1, (hP j).2]
  rw [hrest, mul_one]
  simp [H]

/-- Exact identity `log 2 * mutInfo μ X Y = KL_nats (law (X, Y)) (law X ⊗ law Y)`. -/
lemma log2_mul_mutInfo_eq_KL_nats {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) :
    Real.log 2 * mutInfo μ X Y =
      KL_nats (law μ (fun ω => (X ω, Y ω))) (fun ab => law μ X ab.1 * law μ Y ab.2) := by
  unfold mutInfo KL_nats
  rw [mul_sub, mul_add,
    log2_mul_ent_eq_sum μ X Finset.univ (fun _ => Finset.mem_univ _),
    log2_mul_ent_eq_sum μ Y Finset.univ (fun _ => Finset.mem_univ _),
    log2_mul_ent_eq_sum μ (fun ω => (X ω, Y ω)) Finset.univ (fun _ => Finset.mem_univ _),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsplit : ∀ a : α, ∀ b : β,
      (if law μ (fun ω => (X ω, Y ω)) (a, b) = 0 then 0
        else law μ (fun ω => (X ω, Y ω)) (a, b) *
          Real.log (law μ (fun ω => (X ω, Y ω)) (a, b) / (law μ X a * law μ Y b))) =
      (-law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (law μ X a)) +
      (-law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (law μ Y b)) -
      hNat (law μ (fun ω => (X ω, Y ω)) (a, b)) := by
    intro a b
    by_cases h0 : law μ (fun ω => (X ω, Y ω)) (a, b) = 0
    · simp [h0, hNat]
    · simp only [h0, ↓reduceIte, hNat]
      have ha : law μ X a ≠ 0 := fun hz => h0 (law_pair_eq_zero_of_left_zero hμ X Y b hz)
      have hb : law μ Y b ≠ 0 := fun hz => h0 (law_pair_eq_zero_of_right_zero hμ X Y a hz)
      rw [Real.log_div h0 (mul_ne_zero ha hb), Real.log_mul ha hb]
      ring
  simp_rw [hsplit]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : (∑ a : α, ∑ b : β, -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (law μ X a)) =
      ∑ a : α, hNat (law μ X a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
      law_pair_sum_right μ X Y Finset.univ (fun _ => Finset.mem_univ _) a, hNat]
  have hB : (∑ a : α, ∑ b : β, -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (law μ Y b)) =
      ∑ b : β, hNat (law μ Y b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
      law_pair_sum_left μ X Y Finset.univ (fun _ => Finset.mem_univ _) b, hNat]
  rw [hA, hB]

/-- Finite-space discrete `θ₃` entropy bound for any `ℕ`-valued RV `X` around integer center `c0`. -/
lemma log2_mul_ent_nat_le_theta3 {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsDist μ)
    (X : Ω → ℕ) (c0 : ℕ) (V β : ℝ) (hβ : 0 < β)
    (hvar : ∑ ω : Ω, μ ω * ((X ω : ℝ) - (c0 : ℝ)) ^ 2 ≤ V) :
    Real.log 2 * ent μ X ≤ β * V + Real.log (theta3 β) := by
  let Z : Ω → ℤ := fun ω => (X ω : ℤ) - (c0 : ℤ)
  have hZ_inj : Function.Injective (fun n : ℕ => (n : ℤ) - (c0 : ℤ)) := fun n₁ n₂ h => by
    dsimp only at h; omega
  have hent_eq : ent μ X = ent μ Z := (ent_comp_eq_of_injective μ X hZ_inj).symm
  rw [hent_eq]
  let p : ℤ → ℝ := law μ Z
  let S : Finset ℤ := Finset.univ.image Z
  have hsupp : ∀ k : ℤ, k ∉ S → p k = 0 := fun k hk => law_eq_zero_of_not_mem_image μ Z hk
  have hp_nonneg : ∀ k : ℤ, 0 ≤ p k := fun k => law_nonneg hμ Z k
  have hp_sum : ∑' k : ℤ, p k = 1 := by
    rw [tsum_eq_sum hsupp]
    exact sum_law_image_eq_one hμ Z
  have hvar_supp : ∀ k : ℤ, k ∉ S → (k : ℝ) ^ 2 * p k = 0 := fun k hk => by
    rw [hsupp k hk, mul_zero]
  have hvar_summ : Summable (fun k : ℤ => (k : ℝ) ^ 2 * p k) :=
    summable_of_ne_finset_zero hvar_supp
  have hvar_tsum : ∑' k : ℤ, (k : ℝ) ^ 2 * p k ≤ V := by
    rw [tsum_eq_sum hvar_supp]
    have hcomm : ∑ k ∈ S, (k : ℝ) ^ 2 * p k = ∑ k ∈ S, p k * (k : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hcomm, sum_law_mul μ Z S (fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω))]
    have heq : ∀ ω : Ω, ((Z ω : ℤ) : ℝ) = (X ω : ℝ) - (c0 : ℝ) := fun ω => by
      simp [Z]
    simp_rw [heq]
    exact hvar
  have hgibbs := discrete_gibbs_theta3_entropy_bound p hp_nonneg hp_sum V β hβ hvar_summ hvar_tsum
  have hent_tsum :
      (∑' k : ℤ, if p k = 0 then 0 else -p k * Real.log (p k)) = Real.log 2 * ent μ Z := by
    have hent_supp : ∀ k : ℤ, k ∉ S → (if p k = 0 then 0 else -p k * Real.log (p k)) = 0 :=
      fun k hk => by simp [hsupp k hk]
    rw [tsum_eq_sum hent_supp,
      log2_mul_ent_eq_sum μ Z S (fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p k = 0
    · simp only [p] at hk
      simp [p, hk, hNat]
    · simp [p, hk, hNat]
  linarith

/-- Master channel marginalization lemma: summing `∏ i, W (x i) (z i)` over `z : Fin N → β`
subject to `z ∘ t = y` yields `∏ k, W (x (t k)) (y k)` for any injective `t : ι → Fin N`. -/
lemma sum_z_prod_W_of_injective {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] {N : ℕ} (W : α → β → ℝ) (hW : IsStoch W)
    (x : Fin N → α) {t : ι → Fin N} (ht : Function.Injective t) (y : ι → β) :
    ∑ z : Fin N → β, (if (fun k => z (t k)) = y then ∏ i : Fin N, W (x i) (z i) else 0) =
      ∏ k : ι, W (x (t k)) (y k) := by
  classical
  let F : Fin N → β → ℝ := fun i b =>
    if h : ∃ k : ι, t k = i then (if b = y h.choose then W (x i) b else 0) else W (x i) b
  have hF_at : ∀ (k : ι) (b : β), F (t k) b = if b = y k then W (x (t k)) b else 0 := by
    intro k b
    have hex : ∃ k' : ι, t k' = t k := ⟨k, rfl⟩
    simp only [F, hex, ↓reduceDIte]
    rw [ht hex.choose_spec]
  have hF_out : ∀ {i : Fin N} (b : β), i ∉ Finset.univ.image t → F i b = W (x i) b := by
    intro i b hi
    have hnot : ¬ ∃ k : ι, t k = i := by
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_image_of_mem t (Finset.mem_univ k))
    simp [F, hnot]
  have hprod : ∀ z : Fin N → β,
      (if (fun k => z (t k)) = y then ∏ i : Fin N, W (x i) (z i) else 0) =
        ∏ i : Fin N, F i (z i) := by
    intro z
    by_cases hzy : (fun k => z (t k)) = y
    · simp only [hzy, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ Finset.univ.image t
      · rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
        rw [hF_at k (z (t k))]
        have hk : z (t k) = y k := congrFun hzy k
        simp [hk]
      · exact (hF_out (z i) hi).symm
    · simp only [hzy, ↓reduceIte]
      have hex : ∃ k : ι, z (t k) ≠ y k := by
        by_contra hall
        push Not at hall
        exact hzy (funext hall)
      rcases hex with ⟨k, hk⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (t k)) ?_
      rw [hF_at k (z (t k))]
      simp [hk]
  simp_rw [hprod]
  rw [← Fintype.prod_sum F]
  let S : Finset (Fin N) := Finset.univ.image t
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hout : ∏ i ∈ Finset.univ \ S, ∑ b : β, F i b = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h1 : ∀ b : β, F i b = W (x i) b := fun b => hF_out b (Finset.mem_sdiff.mp hi).2
    simp_rw [h1]
    exact (hW (x i)).2
  rw [hout, one_mul]
  simp only [S]
  rw [Finset.prod_image (fun a _ b _ hab => ht hab)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp_rw [hF_at k]
  simp

/-- Generic-index version of `sum_pi_prod_injective` for any `[Fintype ι]`. -/
lemma sum_pi_prod_injective_gen {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {N : ℕ} {PX : α → ℝ} (hPX : IsProb PX) (W : α → β → ℝ)
    {t : ι → Fin N} (ht : Function.Injective t) (y : ι → β) :
    ∑ x : Fin N → α, (∏ i : Fin N, PX (x i)) * (∏ k : ι, W (x (t k)) (y k)) =
      ∏ k : ι, PY PX W (y k) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h1 := sum_pi_prod_injective hPX W (ht.comp e.injective) (fun j => y (e j))
  have hL : ∀ x : Fin N → α,
      (∏ j : Fin (Fintype.card ι), W (x (t (e j))) (y (e j))) = ∏ k : ι, W (x (t k)) (y k) :=
    fun x => Equiv.prod_comp e (fun k => W (x (t k)) (y k))
  have hR : (∏ j : Fin (Fintype.card ι), PY PX W (y (e j))) = ∏ k : ι, PY PX W (y k) :=
    Equiv.prod_comp e (fun k => PY PX W (y k))
  simpa only [Function.comp_apply, hL, hR] using h1

end FiniteInfoBridge

/-! ### Part 6B: Retention-Mask Combinatorics & NegBin Prefix Dominance -/

/-- Retained indices of a mask `m : Fin N → Bool` in strictly increasing order. -/
def retList {N : ℕ} (m : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter (fun i => m i)

lemma retList_nodup {N : ℕ} (m : Fin N → Bool) : (retList m).Nodup :=
  (List.nodup_finRange N).filter _

lemma retList_pairwise_lt {N : ℕ} (m : Fin N → Bool) : (retList m).Pairwise (· < ·) := by
  unfold retList
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact Fin.mk_lt_mk.mpr hij

lemma retList_length_eq_card {N : ℕ} (m : Fin N → Bool) :
    (retList m).length = (Finset.univ.filter (fun i : Fin N => m i = true)).card := by
  have hnd := retList_nodup m
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [retList]

lemma retList_length_le {N : ℕ} (m : Fin N → Bool) : (retList m).length ≤ N := by
  rw [retList_length_eq_card]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma retList_getElem_strictMono {N : ℕ} (m : Fin N → Bool) {i j : ℕ}
    (hi : i < (retList m).length) (hj : j < (retList m).length) (hij : i < j) :
    (retList m)[i] < (retList m)[j] :=
  (List.pairwise_iff_getElem.mp (retList_pairwise_lt m)) i j hi hj hij

lemma retList_getElem_val_step {N : ℕ} (m : Fin N → Bool) {i j : ℕ}
    (hi : i < (retList m).length) (hj : j < (retList m).length) (hij : i ≤ j) :
    ((retList m)[i]).val + (j - i) ≤ ((retList m)[j]).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : i + d < (retList m).length := by omega
    have hlt := retList_getElem_strictMono m h1 hj (by omega)
    have hih := ih h1
    have hlt' : ((retList m)[i + d]).val < ((retList m)[i + d + 1]).val := hlt
    omega

/-- 1-indexed position `T_k(m) ∈ {0, 1, ..., N}` of the `k`-th retained entry (`T_0 = 0`). -/
def pos1 {N : ℕ} (m : Fin N → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < (retList m).length then ((retList m)[k]'h).val + 1 else 0

lemma pos1_le_N {N : ℕ} (m : Fin N → Bool) (k : ℕ) : pos1 m k ≤ N := by
  cases k with
  | zero => simp [pos1]
  | succ k =>
    simp only [pos1]
    split_ifs with h
    · exact ((retList m)[k]'h).isLt
    · exact Nat.zero_le N

lemma pos1_step_le {N : ℕ} (m : Fin N → Bool) {k₁ k₂ : ℕ}
    (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ (retList m).length) :
    pos1 m k₁ + (k₂ - k₁) ≤ pos1 m k₂ := by
  cases k₁ with
  | zero =>
    cases k₂ with
    | zero => simp [pos1]
    | succ k₂ =>
      simp only [pos1, Nat.zero_add, Nat.sub_zero]
      have hk2' : k₂ < (retList m).length := by omega
      simp only [hk2', ↓reduceDIte]
      have h0 : 0 < (retList m).length := by omega
      have hst := retList_getElem_val_step m h0 hk2' (Nat.zero_le k₂)
      omega
  | succ k₁ =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      have hk1' : k₁ < (retList m).length := by omega
      have hk2' : k₂ < (retList m).length := by omega
      simp only [pos1, hk1', hk2', ↓reduceDIte]
      have hst := retList_getElem_val_step m hk1' hk2' (by omega)
      omega

/-- Number of retained entries of `m` strictly before position `a₀`. -/
def cntBefore {N : ℕ} (m : Fin N → Bool) (a₀ : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => i.val < a₀ ∧ m i = true)).card

lemma cntBefore_eq_length_filter {N : ℕ} (m : Fin N → Bool) (a₀ : ℕ) :
    cntBefore m a₀ = ((retList m).filter (fun i : Fin N => i.val < a₀)).length := by
  have hnd : ((retList m).filter (fun i : Fin N => i.val < a₀)).Nodup := (retList_nodup m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold cntBefore
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, retList, List.mem_finRange, true_and,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
  tauto

/-- Exact characterization of `pos1 m (k + 1) = a₀` via `cntBefore`. -/
lemma pos1_succ_eq_iff {N : ℕ} (m : Fin N → Bool) (k a₀ : ℕ) :
    (k + 1 ≤ (retList m).length ∧ pos1 m (k + 1) = a₀) ↔
      ∃ (ha0 : 1 ≤ a₀) (haN : a₀ ≤ N),
        m ⟨a₀ - 1, by omega⟩ = true ∧ cntBefore m a₀ = k + 1 := by
  constructor
  · rintro ⟨hlen, hpos⟩
    have hk : k < (retList m).length := by omega
    simp only [pos1, hk, ↓reduceDIte] at hpos
    have hltN : ((retList m)[k]'hk).val < N := ((retList m)[k]'hk).isLt
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hmem : (retList m)[k]'hk ∈ retList m := List.getElem_mem hk
      have heq_fin : (⟨a₀ - 1, by omega⟩ : Fin N) = (retList m)[k]'hk := by
        ext; dsimp only; omega
      rw [heq_fin]
      exact (List.mem_filter.mp hmem).2
    · rw [cntBefore_eq_length_filter]
      have hcard :
          ((retList m).filter (fun i : Fin N => i.val < a₀)).length =
            (Finset.univ.filter (fun j : Fin (retList m).length => ((retList m)[j.val]).val < a₀)).card := by
        have hnd := (retList_nodup m).filter (fun i : Fin N => decide (i.val < a₀))
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        refine Finset.card_bij (fun j _ => (retList m)[j.val]) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.getElem_mem j.isLt, hj⟩
        · intro j₁ _ j₂ _ heq
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ne_of_lt (retList_getElem_strictMono m j₁.isLt j₂.isLt hlt) heq
          · exact ne_of_gt (retList_getElem_strictMono m j₂.isLt j₁.isLt hgt) heq
        · intro x hx
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx.1
          exact ⟨⟨j, hj⟩, by simp [hx.2], rfl⟩
      rw [hcard]
      have hiff : ∀ j : Fin (retList m).length, ((retList m)[j.val]).val < a₀ ↔ j.val < k + 1 := by
        intro j
        constructor
        · intro hlt
          by_contra hge
          have hkj : k < j.val := by omega
          have := retList_getElem_strictMono m hk j.isLt hkj
          have hval : ((retList m)[k]'hk).val < ((retList m)[j.val]).val := this
          omega
        · intro hlt
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hjk | hjk
          · have := retList_getElem_strictMono m j.isLt hk hjk
            have hval : ((retList m)[j.val]).val < ((retList m)[k]'hk).val := this
            omega
          · simp only [hjk]; omega
      have hset :
          Finset.univ.filter (fun j : Fin (retList m).length => ((retList m)[j.val]).val < a₀) =
            Finset.univ.filter (fun j : Fin (retList m).length => j.val < k + 1) := by
        ext j; simp [hiff j]
      rw [hset]
      have hbij :
          (Finset.univ.filter (fun j : Fin (retList m).length => j.val < k + 1)).card =
            (Finset.range (k + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h12; exact Fin.ext h12
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr', rfl⟩
      rw [hbij, Finset.card_range]
  · rintro ⟨ha0, haN, hm, hcnt⟩
    have hmem : (⟨a₀ - 1, by omega⟩ : Fin N) ∈ retList m := by
      simp [retList, List.mem_finRange, hm]
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hpos_idx : pos1 m (idx + 1) = a₀ := by
      simp only [pos1, hidx, ↓reduceDIte, hget]
      omega
    have hcnt_idx : cntBefore m a₀ = idx + 1 := by
      -- Apply the forward direction to `idx`
      have hcard :
          ((retList m).filter (fun i : Fin N => i.val < a₀)).length =
            (Finset.univ.filter (fun j : Fin (retList m).length => ((retList m)[j.val]).val < a₀)).card := by
        have hnd := (retList_nodup m).filter (fun i : Fin N => decide (i.val < a₀))
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        refine Finset.card_bij (fun j _ => (retList m)[j.val]) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.getElem_mem j.isLt, hj⟩
        · intro j₁ _ j₂ _ heq
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ne_of_lt (retList_getElem_strictMono m j₁.isLt j₂.isLt hlt) heq
          · exact ne_of_gt (retList_getElem_strictMono m j₂.isLt j₁.isLt hgt) heq
        · intro x hx
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx.1
          exact ⟨⟨j, hj⟩, by simp [hx.2], rfl⟩
      rw [cntBefore_eq_length_filter, hcard]
      have hiff : ∀ j : Fin (retList m).length, ((retList m)[j.val]).val < a₀ ↔ j.val < idx + 1 := by
        intro j
        constructor
        · intro hlt
          by_contra hge
          have hkj : idx < j.val := by omega
          have := retList_getElem_strictMono m hidx j.isLt hkj
          have hval : ((retList m)[idx]'hidx).val < ((retList m)[j.val]).val := this
          rw [hget] at hval
          dsimp only at hval
          omega
        · intro hlt
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hjk | hjk
          · have := retList_getElem_strictMono m j.isLt hidx hjk
            have hval : ((retList m)[j.val]).val < ((retList m)[idx]'hidx).val := this
            rw [hget] at hval
            dsimp only at hval
            omega
          · simp only [hjk, hget]; omega
      have hset :
          Finset.univ.filter (fun j : Fin (retList m).length => ((retList m)[j.val]).val < a₀) =
            Finset.univ.filter (fun j : Fin (retList m).length => j.val < idx + 1) := by
        ext j; simp [hiff j]
      rw [hset]
      have hbij :
          (Finset.univ.filter (fun j : Fin (retList m).length => j.val < idx + 1)).card =
            (Finset.range (idx + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h12; exact Fin.ext h12
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr', rfl⟩
      rw [hbij, Finset.card_range]
    have hidx_eq : idx = k := by omega
    subst hidx_eq
    exact ⟨by omega, hpos_idx⟩

private lemma maskWeight_nonneg_lb {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : Fin N → Bool) :
    0 ≤ maskWeight a m :=
  Finset.prod_nonneg fun i _ => by cases m i <;> simp <;> linarith

private lemma sum_maskWeight_lb {N : ℕ} (a : ℝ) : ∑ m : Fin N → Bool, maskWeight a m = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b then a else 1 - a)]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp

/-- Three-way coordinate split `(Fin a₀ → Bool) × (Fin s → Bool) × (Fin (N - (a₀ + s)) → Bool) ≃ (Fin N → Bool)`. -/
def splitMaskEquiv (a₀ s N : ℕ) (h : a₀ + s ≤ N) :
    ((Fin a₀ → Bool) × (Fin s → Bool) × (Fin (N - (a₀ + s)) → Bool)) ≃ (Fin N → Bool) where
  toFun p i :=
    if h1 : i.val < a₀ then p.1 ⟨i.val, h1⟩
    else if h2 : i.val < a₀ + s then p.2.1 ⟨i.val - a₀, by omega⟩
    else p.2.2 ⟨i.val - (a₀ + s), by omega⟩
  invFun m :=
    (fun i => m ⟨i.val, by omega⟩,
     fun i => m ⟨a₀ + i.val, by omega⟩,
     fun i => m ⟨a₀ + s + i.val, by omega⟩)
  left_inv := by
    rintro ⟨m₁, m₂, m₃⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [i.isLt]
    · have h1 : ¬ a₀ + i.val < a₀ := by omega
      have h2 : a₀ + i.val < a₀ + s := by omega
      simp [h1, h2]
    · have h1 : ¬ a₀ + s + i.val < a₀ := by omega
      have h2 : ¬ a₀ + s + i.val < a₀ + s := by omega
      simp [h1, h2]
  right_inv := by
    intro m
    funext i
    by_cases h1 : i.val < a₀
    · simp [h1]
    · by_cases h2 : i.val < a₀ + s
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp only; omega

lemma maskWeight_splitMaskEquiv {a₀ s N : ℕ} (h : a₀ + s ≤ N) (a : ℝ)
    (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool) (m₃ : Fin (N - (a₀ + s)) → Bool) :
    maskWeight a (splitMaskEquiv a₀ s N h (m₁, m₂, m₃)) =
      maskWeight a m₁ * maskWeight a m₂ * maskWeight a m₃ := by
  let m := splitMaskEquiv a₀ s N h (m₁, m₂, m₃)
  let w : Fin N → ℝ := fun i => if m i then a else 1 - a
  have hpart1 :
      ∏ i : Fin N, w i =
        (∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < a₀), w i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀), w i) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.val < a₀) w).symm
  have hpart2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀), w i =
        (∏ i ∈ (Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀)).filter
          (fun i : Fin N => i.val < a₀ + s), w i) *
        (∏ i ∈ (Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀)).filter
          (fun i : Fin N => ¬ i.val < a₀ + s), w i) :=
    (Finset.prod_filter_mul_prod_filter_not _ (fun i : Fin N => i.val < a₀ + s) w).symm
  have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < a₀), w i = maskWeight a m₁ := by
    unfold maskWeight
    symm
    refine Finset.prod_bij (fun (i : Fin a₀) _ => (⟨i.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h12; exact Fin.ext (Fin.mk.inj h12)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [w, m, splitMaskEquiv, i.isLt]
  have hp2 :
      ∏ i ∈ (Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀)).filter
        (fun i : Fin N => i.val < a₀ + s), w i = maskWeight a m₂ := by
    unfold maskWeight
    symm
    refine Finset.prod_bij (fun (i : Fin s) _ => (⟨a₀ + i.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h12
      have hv := Fin.mk.inj h12
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - a₀, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
    · intro i _
      have h1 : ¬ a₀ + i.val < a₀ := by omega
      have h2 : a₀ + i.val < a₀ + s := by omega
      simp [w, m, splitMaskEquiv, h1, h2]
  have hp3 :
      ∏ i ∈ (Finset.univ.filter (fun i : Fin N => ¬ i.val < a₀)).filter
        (fun i : Fin N => ¬ i.val < a₀ + s), w i = maskWeight a m₃ := by
    unfold maskWeight
    symm
    refine Finset.prod_bij (fun (i : Fin (N - (a₀ + s))) _ => (⟨a₀ + s + i.val, by omega⟩ : Fin N))
      ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h12
      have hv := Fin.mk.inj h12
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - (a₀ + s), by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
    · intro i _
      have h1 : ¬ a₀ + s + i.val < a₀ := by omega
      have h2 : ¬ a₀ + s + i.val < a₀ + s := by omega
      simp [w, m, splitMaskEquiv, h1, h2]
  change ∏ i : Fin N, w i = _
  rw [hpart1, hpart2, hp1, hp2, hp3]
  ring

lemma maskWeight_eq_pow_card {s : ℕ} (a : ℝ) (m : Fin s → Bool) :
    maskWeight a m =
      a ^ (Finset.univ.filter (fun i : Fin s => m i = true)).card *
        (1 - a) ^ (s - (Finset.univ.filter (fun i : Fin s => m i = true)).card) := by
  unfold maskWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin s => m i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin s => m i = true), (if m i then a else 1 - a) =
      a ^ (Finset.univ.filter (fun i : Fin s => m i = true)).card := by
    rw [Finset.prod_congr rfl (g := fun _ => a) (fun i hi => by
      have hm : m i = true := (Finset.mem_filter.mp hi).2
      simp [hm]), Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin s => ¬ m i = true), (if m i then a else 1 - a) =
      (1 - a) ^ (Finset.univ.filter (fun i : Fin s => ¬ m i = true)).card := by
    rw [Finset.prod_congr rfl (g := fun _ => 1 - a) (fun i hi => by
      have hm : m i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [hm]), Finset.prod_const]
  have hcard : (Finset.univ.filter (fun i : Fin s => ¬ m i = true)).card =
      s - (Finset.univ.filter (fun i : Fin s => m i = true)).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin s => m i = true))
        (Finset.univ.filter (fun i : Fin s => ¬ m i = true)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion :
        (Finset.univ.filter (fun i : Fin s => m i = true)) ∪
        (Finset.univ.filter (fun i : Fin s => ¬ m i = true)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsum_c : (Finset.univ.filter (fun i : Fin s => m i = true)).card +
        (Finset.univ.filter (fun i : Fin s => ¬ m i = true)).card = s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [h1, h2, hcard]

/-- Exact finite-window Negative Binomial sum on `Fin s → Bool`. -/
lemma sum_mid_mask_eq_negBinPMF {d s : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (a : ℝ) :
    (∑ m : Fin s → Bool,
      if m ⟨s - 1, by omega⟩ = true ∧ (Finset.univ.filter (fun i : Fin s => m i = true)).card = d
      then maskWeight a m else 0) = negBinPMF d a (s - d) := by
  let last : Fin s := ⟨s - 1, by omega⟩
  let S : Finset (Fin s → Bool) := Finset.univ.filter
    (fun m => m last = true ∧ (Finset.univ.filter (fun i : Fin s => m i = true)).card = d)
  rw [← Finset.sum_filter]
  have hconst : ∀ m ∈ S, maskWeight a m = a ^ d * (1 - a) ^ (s - d) := by
    intro m hm
    have hcard : (Finset.univ.filter (fun i : Fin s => m i = true)).card = d :=
      (Finset.mem_filter.mp hm).2.2
    rw [maskWeight_eq_pow_card, hcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Cardinality of `S` equals `choose (s - 1) (d - 1)` via bijection with `powersetCard`
  let T : Finset (Finset (Fin s)) := Finset.powersetCard (d - 1) (Finset.univ.erase last)
  have hcardS : S.card = T.card := by
    refine Finset.card_bij
      (fun m _ => (Finset.univ.filter (fun i : Fin s => m i = true)).erase last) ?_ ?_ ?_
    · intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hlast, hc⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      · have hmem_last : last ∈ Finset.univ.filter (fun i : Fin s => m i = true) := by
          simp [hlast]
        rw [Finset.card_erase_of_mem hmem_last, hc]
    · intro m₁ hm₁ m₂ hm₂ heq
      have hl1 : m₁ last = true := (Finset.mem_filter.mp hm₁).2.1
      have hl2 : m₂ last = true := (Finset.mem_filter.mp hm₂).2.1
      funext i
      by_cases hi : i = last
      · rw [hi, hl1, hl2]
      · have hmem_iff : m₁ i = true ↔ m₂ i = true := by
          have h1 : i ∈ (Finset.univ.filter (fun j : Fin s => m₁ j = true)).erase last ↔ m₁ i = true := by
            simp [hi]
          have h2 : i ∈ (Finset.univ.filter (fun j : Fin s => m₂ j = true)).erase last ↔ m₂ i = true := by
            simp [hi]
          rw [← h1, heq, h2]
        cases h₁ : m₁ i <;> cases h₂ : m₂ i <;> simp_all
    · intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcardA⟩
      have hlast_nmem : last ∉ A := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      let m : Fin s → Bool := fun i => decide (i = last ∨ i ∈ A)
      refine ⟨m, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_, ?_⟩
        · simp [m]
        · have hf : Finset.univ.filter (fun i : Fin s => m i = true) = insert last A := by
            ext i; simp [m]
          rw [hf, Finset.card_insert_of_notMem hlast_nmem, hcardA]
          omega
      · ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, m,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hne, rfl | hiA⟩
          · exact absurd rfl hne
          · exact hiA
        · intro hiA
          exact ⟨fun h => hlast_nmem (h ▸ hiA), Or.inr hiA⟩
  have hcardT : T.card = Nat.choose (s - 1) (d - 1) := by
    simp only [T, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_univ, Fintype.card_fin]
  rw [hcardS, hcardT]
  unfold negBinPMF
  have hidx : d + (s - d) - 1 = s - 1 := by omega
  rw [hidx]
  ring

/-- Key finite-block NegBin dominance lemma: for any `k₁ < k₂ ≤ K`, the sub-probability that
`L(m) ≥ K` and the gap `T_{k₂}(m) - T_{k₁}(m)` equals `s` is bounded pointwise by `negBinPMF (k₂ - k₁) a (s - (k₂ - k₁))`. -/
lemma mask_gap_le_negBinPMF {N : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {k₁ k₂ K : ℕ} (hk12 : k₁ < k₂) (hk2K : k₂ ≤ K) (s : ℕ) :
    (∑ m : Fin N → Bool,
      if K ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0) ≤
    if k₂ - k₁ ≤ s then negBinPMF (k₂ - k₁) a (s - (k₂ - k₁)) else 0 := by
  by_cases hds : k₂ - k₁ ≤ s
  · simp only [hds, ↓reduceIte]
    set d : ℕ := k₂ - k₁
    have hd : 1 ≤ d := by omega
    -- Step 1: Drop `K ≤ len` to `k₂ ≤ len`
    have hdrop :
        (∑ m : Fin N → Bool,
          if K ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0) ≤
        ∑ m : Fin N → Bool,
          if k₂ ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0 := by
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨le_trans hk2K h1.1, h1.2⟩
      · exact maskWeight_nonneg_lb ha0.le ha1.le m
      · exact le_rfl
    -- Step 2: Partition by `a₀ = pos1 m k₁ ∈ range (N + 1)`
    have hpart :
        (∑ m : Fin N → Bool,
          if k₂ ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0) =
        ∑ a₀ ∈ Finset.range (N + 1), ∑ m : Fin N → Bool,
          if k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s
          then maskWeight a m else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : k₂ ≤ (retList m).length
      · have hle : pos1 m k₁ ≤ pos1 m k₂ := by
          have := pos1_step_le m hk12.le hm; omega
        have ha0_mem : pos1 m k₁ ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (pos1_le_N m k₁))
        rw [Finset.sum_eq_single (pos1 m k₁)]
        · have hiff : (k₂ ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s) ↔
              (k₂ ≤ (retList m).length ∧ pos1 m k₁ = pos1 m k₁ ∧ pos1 m k₂ = pos1 m k₁ + s) := by
            omega
          exact if_congr hiff rfl rfl
        · intro a₀ _ ha0_ne
          have hfalse : ¬ (k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s) :=
            fun h => ha0_ne h.2.1.symm
          simp [hfalse]
        · intro h; exact absurd ha0_mem h
      · simp [hm]
    -- Step 3: For each `a₀`, bound the inner sum by `(∑ m, if k₁ ≤ len ∧ pos1 m k₁ = a₀) * negBinPMF d a (s - d)`
    have hinner : ∀ a₀ ∈ Finset.range (N + 1),
        (∑ m : Fin N → Bool,
          if k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s
          then maskWeight a m else 0) ≤
        (∑ m : Fin N → Bool,
          if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0) *
          negBinPMF d a (s - d) := by
      intro a₀ _
      by_cases has : a₀ + s ≤ N
      · -- Factor via `splitMaskEquiv a₀ s N has`
        let P_pref : (Fin a₀ → Bool) → Prop := fun m₁ =>
          if k₁ = 0 then a₀ = 0
          else ∃ _ : 1 ≤ a₀, m₁ ⟨a₀ - 1, by omega⟩ = true ∧
            (Finset.univ.filter (fun i : Fin a₀ => m₁ i = true)).card = k₁
        let P_mid : (Fin s → Bool) → Prop := fun m₂ =>
          m₂ ⟨s - 1, by omega⟩ = true ∧
            (Finset.univ.filter (fun i : Fin s => m₂ i = true)).card = d
        have hcnt1 : ∀ (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool) (m₃ : Fin (N - (a₀ + s)) → Bool),
            cntBefore (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) a₀ =
              (Finset.univ.filter (fun i : Fin a₀ => m₁ i = true)).card := by
          intro m₁ m₂ m₃
          unfold cntBefore
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨h1, hm⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [splitMaskEquiv, h1] using hm
          · intro i₁ _ i₂ _ h12
            exact Fin.ext (Fin.mk.inj h12)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j.isLt, by simp [splitMaskEquiv, j.isLt, hj]⟩
        have hcnt2 : ∀ (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool) (m₃ : Fin (N - (a₀ + s)) → Bool),
            cntBefore (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) (a₀ + s) =
              (Finset.univ.filter (fun i : Fin a₀ => m₁ i = true)).card +
              (Finset.univ.filter (fun i : Fin s => m₂ i = true)).card := by
          intro m₁ m₂ m₃
          let m := splitMaskEquiv a₀ s N has (m₁, m₂, m₃)
          have hdisj : Disjoint
              (Finset.univ.filter (fun i : Fin N => i.val < a₀ ∧ m i = true))
              (Finset.univ.filter (fun i : Fin N => a₀ ≤ i.val ∧ i.val < a₀ + s ∧ m i = true)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
          have hunion :
              (Finset.univ.filter (fun i : Fin N => i.val < a₀ ∧ m i = true)) ∪
              (Finset.univ.filter (fun i : Fin N => a₀ ≤ i.val ∧ i.val < a₀ + s ∧ m i = true)) =
              Finset.univ.filter (fun i : Fin N => i.val < a₀ + s ∧ m i = true) := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨h1, hm⟩ | ⟨_, h2, hm⟩)
              · exact ⟨by omega, hm⟩
              · exact ⟨h2, hm⟩
            · rintro ⟨h2, hm⟩
              by_cases h1 : i.val < a₀
              · exact Or.inl ⟨h1, hm⟩
              · exact Or.inr ⟨by omega, h2, hm⟩
          have hmid_card :
              (Finset.univ.filter (fun i : Fin N => a₀ ≤ i.val ∧ i.val < a₀ + s ∧ m i = true)).card =
                (Finset.univ.filter (fun i : Fin s => m₂ i = true)).card := by
            refine Finset.card_bij
              (fun i hi => ⟨i.val - a₀, by
                rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt, _⟩; omega⟩) ?_ ?_ ?_
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt, hm⟩
              have h1 : ¬ i.val < a₀ := by omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [m, splitMaskEquiv, h1, hlt] using hm
            · intro i₁ hi₁ i₂ hi₂ h12
              have hge1 := (Finset.mem_filter.mp hi₁).2.1
              have hge2 := (Finset.mem_filter.mp hi₂).2.1
              have hv := Fin.mk.inj h12
              exact Fin.ext (by omega)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have h1 : ¬ a₀ + j.val < a₀ := by omega
              have h2 : a₀ + j.val < a₀ + s := by omega
              refine ⟨⟨a₀ + j.val, by omega⟩, ?_, by ext; dsimp only; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by omega, h2, by simp [m, splitMaskEquiv, h1, h2, hj]⟩
          unfold cntBefore
          rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hmid_card]
          congr 1
          exact hcnt1 m₁ m₂ m₃
        have hpref_iff : ∀ (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool) (m₃ : Fin (N - (a₀ + s)) → Bool),
            (k₁ ≤ (retList (splitMaskEquiv a₀ s N has (m₁, m₂, m₃))).length ∧
              pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₁ = a₀) ↔ P_pref m₁ := by
          intro m₁ m₂ m₃
          cases k₁ with
          | zero =>
            simp only [Nat.zero_le, true_and, pos1, P_pref, ↓reduceIte, eq_comm]
          | succ k₁' =>
            rw [pos1_succ_eq_iff, hcnt1]
            simp only [P_pref, Nat.succ_ne_zero, ↓reduceIte]
            constructor
            · rintro ⟨ha0, _, hm, hcard⟩
              refine ⟨ha0, ?_, hcard⟩
              have hlt : a₀ - 1 < a₀ := by omega
              simpa [splitMaskEquiv, hlt] using hm
            · rintro ⟨ha0, hm, hcard⟩
              refine ⟨ha0, by omega, ?_, hcard⟩
              have hlt : a₀ - 1 < a₀ := by omega
              simpa [splitMaskEquiv, hlt] using hm
        have hboth_iff : ∀ (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool) (m₃ : Fin (N - (a₀ + s)) → Bool),
            (k₂ ≤ (retList (splitMaskEquiv a₀ s N has (m₁, m₂, m₃))).length ∧
              pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₁ = a₀ ∧
              pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₂ = a₀ + s) ↔
            (P_pref m₁ ∧ P_mid m₂) := by
          intro m₁ m₂ m₃
          let m := splitMaskEquiv a₀ s N has (m₁, m₂, m₃)
          obtain ⟨k₂', hk2'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
          have hpos2_iff : (k₂ ≤ (retList m).length ∧ pos1 m k₂ = a₀ + s) ↔
              (m ⟨a₀ + s - 1, by omega⟩ = true ∧ cntBefore m (a₀ + s) = k₂) := by
            have h := pos1_succ_eq_iff m k₂' (a₀ + s)
            have hk2'' : k₂' + 1 = k₂ := by omega
            rw [hk2''] at h
            rw [h]
            constructor
            · rintro ⟨_, _, hm, hc⟩; exact ⟨hm, hc⟩
            · rintro ⟨hm, hc⟩; exact ⟨by omega, has, hm, hc⟩
          have hm_last : m ⟨a₀ + s - 1, by omega⟩ = m₂ ⟨s - 1, by omega⟩ := by
            have h1 : ¬ a₀ + s - 1 < a₀ := by omega
            have h2 : a₀ + s - 1 < a₀ + s := by omega
            change (if h1' : (⟨a₀ + s - 1, by omega⟩ : Fin N).val < a₀ then _
              else if h2' : (⟨a₀ + s - 1, by omega⟩ : Fin N).val < a₀ + s then
                m₂ ⟨(⟨a₀ + s - 1, by omega⟩ : Fin N).val - a₀, _⟩
              else _) = m₂ ⟨s - 1, by omega⟩
            dsimp only
            simp only [h1, h2, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
          have hpref_cnt : P_pref m₁ → (Finset.univ.filter (fun i : Fin a₀ => m₁ i = true)).card = k₁ := by
            intro hp
            cases k₁ with
            | zero =>
              simp only [P_pref, ↓reduceIte] at hp
              subst hp
              simp
            | succ k₁' =>
              simp only [P_pref, Nat.succ_ne_zero, ↓reduceIte] at hp
              exact hp.2.2
          constructor
          · rintro ⟨hlen, hp1, hp2⟩
            have hpr : P_pref m₁ := (hpref_iff m₁ m₂ m₃).mp ⟨le_trans hk12.le hlen, hp1⟩
            have ⟨hm2, hc2⟩ := hpos2_iff.mp ⟨hlen, hp2⟩
            rw [hm_last] at hm2
            rw [hcnt2, hpref_cnt hpr] at hc2
            exact ⟨hpr, hm2, by omega⟩
          · rintro ⟨hpr, hm2, hc2⟩
            have ⟨_, hp1⟩ := (hpref_iff m₁ m₂ m₃).mpr hpr
            have hcnt_eq : cntBefore m (a₀ + s) = k₂ := by
              rw [hcnt2, hpref_cnt hpr, hc2]; omega
            have ⟨hlen, hp2⟩ := hpos2_iff.mpr ⟨by rw [hm_last]; exact hm2, hcnt_eq⟩
            exact ⟨hlen, hp1, hp2⟩
        -- Evaluate both sides via `splitMaskEquiv`
        have hlhs :
            (∑ m : Fin N → Bool,
              if k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s
              then maskWeight a m else 0) =
            (∑ m₁ : Fin a₀ → Bool, if P_pref m₁ then maskWeight a m₁ else 0) *
              negBinPMF d a (s - d) := by
          rw [← Equiv.sum_comp (splitMaskEquiv a₀ s N has)]
          simp_rw [Fintype.sum_prod_type]
          have hrew : ∀ m₁ m₂ m₃,
              (if k₂ ≤ (retList (splitMaskEquiv a₀ s N has (m₁, m₂, m₃))).length ∧
                  pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₁ = a₀ ∧
                  pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₂ = a₀ + s
                then maskWeight a (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) else 0) =
              (if P_pref m₁ then maskWeight a m₁ else 0) *
                (if P_mid m₂ then maskWeight a m₂ else 0) * maskWeight a m₃ := by
            intro m₁ m₂ m₃
            rw [if_congr (hboth_iff m₁ m₂ m₃) rfl rfl, maskWeight_splitMaskEquiv]
            by_cases h1 : P_pref m₁ <;> by_cases h2 : P_mid m₂ <;> simp [h1, h2]
          simp_rw [hrew]
          have hsum3 : ∀ m₁ m₂,
              ∑ m₃ : Fin (N - (a₀ + s)) → Bool,
                (if P_pref m₁ then maskWeight a m₁ else 0) *
                  (if P_mid m₂ then maskWeight a m₂ else 0) * maskWeight a m₃ =
              (if P_pref m₁ then maskWeight a m₁ else 0) *
                (if P_mid m₂ then maskWeight a m₂ else 0) := fun m₁ m₂ => by
            rw [← Finset.mul_sum, sum_maskWeight_lb, mul_one]
          simp_rw [hsum3, ← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          exact sum_mid_mask_eq_negBinPMF hd hds a
        have hrhs_pref :
            (∑ m : Fin N → Bool,
              if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0) =
            ∑ m₁ : Fin a₀ → Bool, if P_pref m₁ then maskWeight a m₁ else 0 := by
          rw [← Equiv.sum_comp (splitMaskEquiv a₀ s N has)]
          simp_rw [Fintype.sum_prod_type]
          have hrew : ∀ m₁ m₂ m₃,
              (if k₁ ≤ (retList (splitMaskEquiv a₀ s N has (m₁, m₂, m₃))).length ∧
                  pos1 (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) k₁ = a₀
                then maskWeight a (splitMaskEquiv a₀ s N has (m₁, m₂, m₃)) else 0) =
              (if P_pref m₁ then maskWeight a m₁ else 0) * maskWeight a m₂ * maskWeight a m₃ := by
            intro m₁ m₂ m₃
            rw [if_congr (hpref_iff m₁ m₂ m₃) rfl rfl, maskWeight_splitMaskEquiv]
            by_cases h1 : P_pref m₁ <;> simp [h1]
          simp_rw [hrew]
          have hsum3 : ∀ (m₁ : Fin a₀ → Bool) (m₂ : Fin s → Bool),
              ∑ m₃ : Fin (N - (a₀ + s)) → Bool,
                (if P_pref m₁ then maskWeight a m₁ else 0) * maskWeight a m₂ * maskWeight a m₃ =
              (if P_pref m₁ then maskWeight a m₁ else 0) * maskWeight a m₂ := fun m₁ m₂ => by
            rw [← Finset.mul_sum, sum_maskWeight_lb, mul_one]
          simp_rw [hsum3, ← Finset.mul_sum, sum_maskWeight_lb, mul_one]
        rw [hlhs, hrhs_pref]
      · -- `a₀ + s > N`: LHS is `0` since `pos1 m k₂ ≤ N`
        have hlhs0 :
            (∑ m : Fin N → Bool,
              if k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s
              then maskWeight a m else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hfalse : ¬ (k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s) := by
            rintro ⟨_, _, hp2⟩
            have hleN := pos1_le_N m k₂
            omega
          simp [hfalse]
        rw [hlhs0]
        refine mul_nonneg (Finset.sum_nonneg fun m _ => ?_) (negBinPMF_nonneg d ha0.le ha1.le _)
        split_ifs
        · exact maskWeight_nonneg_lb ha0.le ha1.le m
        · exact le_rfl
    -- Step 4: Sum over `a₀` and bound `∑ a₀, Pr(pos1 m k₁ = a₀) ≤ 1`
    have hsum_pref :
        (∑ a₀ ∈ Finset.range (N + 1), ∑ m : Fin N → Bool,
          if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0) ≤ 1 := by
      rw [Finset.sum_comm]
      calc (∑ m : Fin N → Bool, ∑ a₀ ∈ Finset.range (N + 1),
              if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0)
          ≤ ∑ m : Fin N → Bool, maskWeight a m := by
            refine Finset.sum_le_sum fun m _ => ?_
            have ha0_mem : pos1 m k₁ ∈ Finset.range (N + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (pos1_le_N m k₁))
            rw [Finset.sum_eq_single (pos1 m k₁)]
            · split_ifs
              · exact le_rfl
              · exact maskWeight_nonneg_lb ha0.le ha1.le m
            · intro a₀ _ ha0_ne
              have hfalse : ¬ (k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀) :=
                fun h => ha0_ne h.2.symm
              simp [hfalse]
            · intro h; exact absurd ha0_mem h
        _ = 1 := sum_maskWeight_lb a
    calc (∑ m : Fin N → Bool,
            if K ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0)
        ≤ ∑ a₀ ∈ Finset.range (N + 1), ∑ m : Fin N → Bool,
            if k₂ ≤ (retList m).length ∧ pos1 m k₁ = a₀ ∧ pos1 m k₂ = a₀ + s
            then maskWeight a m else 0 := hpart ▸ hdrop
      _ ≤ ∑ a₀ ∈ Finset.range (N + 1),
            (∑ m : Fin N → Bool,
              if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0) *
              negBinPMF d a (s - d) := Finset.sum_le_sum hinner
      _ = (∑ a₀ ∈ Finset.range (N + 1), ∑ m : Fin N → Bool,
            if k₁ ≤ (retList m).length ∧ pos1 m k₁ = a₀ then maskWeight a m else 0) *
            negBinPMF d a (s - d) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * negBinPMF d a (s - d) :=
          mul_le_mul_of_nonneg_right hsum_pref (negBinPMF_nonneg d ha0.le ha1.le _)
      _ = negBinPMF d a (s - d) := one_mul _
  · simp only [hds, ↓reduceIte]
    have hzero :
        (∑ m : Fin N → Bool,
          if K ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s then maskWeight a m else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hfalse : ¬ (K ≤ (retList m).length ∧ pos1 m k₂ - pos1 m k₁ = s) := by
        rintro ⟨hlen, hgap⟩
        have hst := pos1_step_le m hk12.le (le_trans hk2K hlen)
        omega
      simp [hfalse]
    rw [hzero]

/-! ### Part 6C: Finite-Block Channel Mutual-Information Lower Bound -/

section FiniteBlockChannelLower

open ShannonInvestigations.HighDeletionLimit

private lemma mem_wordsOfLenAlpha_lb {β : Type*} [Fintype β] [DecidableEq β] (l : List β) :
    l ∈ wordsOfLenAlpha l.length := by
  induction l with
  | nil => simp [wordsOfLenAlpha]
  | cons b bs ih =>
    simp only [List.length_cons, wordsOfLenAlpha, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨bs, ih, b, rfl⟩

private lemma mem_wordsUpToAlpha_lb {β : Type*} [Fintype β] [DecidableEq β] {N : ℕ}
    (l : List β) (hl : l.length ≤ N) :
    l ∈ wordsUpToAlpha N :=
  Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
    mem_wordsOfLenAlpha_lb l⟩

lemma wordTrans_eq_zero_of_length_ne {α β : Type*} (W : α → β → ℝ)
    (as : List α) (bs : List β) (h : as.length ≠ bs.length) :
    wordTrans W as bs = 0 := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [wordTrans]
      rw [ih bs (by simp only [List.length_cons] at h; omega), mul_zero]

lemma wordTrans_eq_prod_getElem {α β : Type*} (W : α → β → ℝ)
    (as : List α) (bs : List β) (hlen : as.length = bs.length) :
    wordTrans W as bs =
      ∏ k : Fin as.length, W as[k.val] (bs[k.val]'(by omega)) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [wordTrans]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      simp only [wordTrans, ih bs hlen', List.length_cons, Fin.prod_univ_succ]
      rfl

lemma sum_z_retainAlpha {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {N : ℕ}
    (W : α → β → ℝ) (hW : IsStoch W) (x : Fin N → α) (m : Fin N → Bool) (y : List β) :
    ∑ z : Fin N → β, (if retainAlpha z m = y then ∏ i : Fin N, W (x i) (z i) else 0) =
      wordTrans W (retainAlpha x m) y := by
  by_cases hlen : (retList m).length = y.length
  · let t : Fin (retList m).length → Fin N := fun k => (retList m)[k.val]
    have ht : Function.Injective t := by
      intro k₁ k₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (retList_getElem_strictMono m k₁.isLt k₂.isLt hlt) heq
      · exact ne_of_gt (retList_getElem_strictMono m k₂.isLt k₁.isLt hgt) heq
    let yv : Fin (retList m).length → β := fun k => y[k.val]'(by omega)
    have hiff : ∀ z : Fin N → β, retainAlpha z m = y ↔ (fun k => z (t k)) = yv := by
      intro z
      unfold retainAlpha
      change (retList m).map z = y ↔ (fun k => z (t k)) = yv
      constructor
      · intro h
        funext k
        have hget := congrArg (fun l : List β => l[k.val]?) h
        simp only [List.getElem?_map, List.getElem?_eq_getElem k.isLt, Option.map_some,
          List.getElem?_eq_getElem (show k.val < y.length by omega)] at hget
        exact Option.some.inj hget
      · intro h
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
        have hi' : i < (retList m).length := by simpa using hi1
        have hk := congrFun h ⟨i, hi'⟩
        simpa [t, yv] using hk
    have hrew : ∀ z : Fin N → β,
        (if retainAlpha z m = y then ∏ i : Fin N, W (x i) (z i) else 0) =
          if (fun k => z (t k)) = yv then ∏ i : Fin N, W (x i) (z i) else 0 := fun z =>
      if_congr (hiff z) rfl rfl
    simp_rw [hrew]
    rw [sum_z_prod_W_of_injective W hW x ht yv]
    have hlen_x : (retainAlpha x m).length = y.length := by
      simp [retainAlpha, ← hlen, retList]
    rw [wordTrans_eq_prod_getElem W (retainAlpha x m) y hlen_x]
    have hlen_eq : (retainAlpha x m).length = (retList m).length := by
      simp [retainAlpha, retList]
    symm
    refine Finset.prod_bij (fun (k : Fin (retainAlpha x m).length) _ => (⟨k.val, by omega⟩ : Fin (retList m).length))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h12; exact Fin.ext (Fin.mk.inj h12)
    · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro k _
      simp [retainAlpha, retList, t, yv]
  · have hzero : ∀ z : Fin N → β, retainAlpha z m ≠ y := by
      intro z h
      have := congrArg List.length h
      simp only [retainAlpha, List.length_map] at this
      exact hlen this
    have hlen_x : (retainAlpha x m).length ≠ y.length := by
      simp only [retainAlpha, List.length_map]
      exact hlen
    rw [wordTrans_eq_zero_of_length_ne W (retainAlpha x m) y hlen_x]
    exact Finset.sum_eq_zero fun z _ => by simp [hzero z]

/-- Generic finite probability distribution on `(Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h`
induced by i.i.d. `(PX, W)` and an arbitrary independent law `ν` on `(mask, dither)`. -/
def channelMaskDist {α β : Type*} {N h : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (ν : (Fin N → Bool) × Fin h → ℝ)
    (ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h) : ℝ :=
  (∏ i : Fin N, PX (ω.1 i)) * (∏ i : Fin N, W (ω.1 i) (ω.2.2.1 i)) * ν (ω.2.1, ω.2.2.2)

lemma isDist_channelMaskDist {α β : Type*} [Fintype α] [Fintype β] {N h : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (hν : IsProb ν) :
    IsDist (channelMaskDist PX W ν) := by
  refine ⟨fun ω => mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _ => hPX.1 (ω.1 i))
      (Finset.prod_nonneg fun i _ => (hW (ω.1 i)).1 (ω.2.2.1 i)))
    (hν.1 (ω.2.1, ω.2.2.2)), ?_⟩
  unfold channelMaskDist
  simp_rw [Fintype.sum_prod_type]
  have hsum_z : ∀ (x : Fin N → α) (m : Fin N → Bool),
      ∑ z : Fin N → β, ∑ θ : Fin h,
        (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
      (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h, ν (m, θ) := fun x m => by
    rw [Finset.sum_comm]
    have hinner : ∀ θ : Fin h,
        ∑ z : Fin N → β, (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
          (∏ i : Fin N, PX (x i)) * ν (m, θ) := fun θ => by
      have hpull : ∀ z : Fin N → β,
          (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
            ((∏ i : Fin N, PX (x i)) * ν (m, θ)) * (∏ i : Fin N, W (x i) (z i)) := fun z => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun i b => W (x i) b)]
      simp [(hW _).2]
    simp_rw [hinner, ← Finset.mul_sum]
  simp_rw [hsum_z, ← Finset.mul_sum]
  have hν_sum : ∑ m : Fin N → Bool, ∑ θ : Fin h, ν (m, θ) = 1 := by
    rw [← Fintype.sum_prod_type]; exact hν.2
  simp_rw [hν_sum, mul_one]
  exact (isProb_pi hPX).2

lemma law_X_channelMaskDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] {N h : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hW : IsStoch W) (hν : IsProb ν) (x : Fin N → α) :
    law (channelMaskDist PX W ν) (fun ω => ω.1) x = ∏ i : Fin N, PX (x i) := by
  unfold law channelMaskDist
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have hsum_z : ∀ m : Fin N → Bool,
        ∑ z : Fin N → β, ∑ θ : Fin h,
          (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
        (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h, ν (m, θ) := fun m => by
      rw [Finset.sum_comm]
      have hinner : ∀ θ : Fin h,
          ∑ z : Fin N → β, (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
            (∏ i : Fin N, PX (x i)) * ν (m, θ) := fun θ => by
        have hpull : ∀ z : Fin N → β,
            (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
              ((∏ i : Fin N, PX (x i)) * ν (m, θ)) * (∏ i : Fin N, W (x i) (z i)) := fun z => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun i b => W (x i) b)]
        simp [(hW _).2]
      simp_rw [hinner, ← Finset.mul_sum]
    simp_rw [hsum_z, ← Finset.mul_sum]
    have hν_sum : ∑ m : Fin N → Bool, ∑ θ : Fin h, ν (m, θ) = 1 := by
      rw [← Fintype.sum_prod_type]; exact hν.2
    rw [hν_sum, mul_one]
  · intro x' _ hx'; simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

lemma law_MΘ_func_channelMaskDist {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    {N h : ℕ} {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (F : (Fin N → Bool) × Fin h → γ) (c : γ) :
    law (channelMaskDist PX W ν) (fun ω => F (ω.2.1, ω.2.2.2)) c =
      ∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ else 0 := by
  unfold law channelMaskDist
  simp_rw [Fintype.sum_prod_type]
  have hsum_z : ∀ (x : Fin N → α) (m : Fin N → Bool),
      ∑ z : Fin N → β, ∑ θ : Fin h,
        (if F (m, θ) = c then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
      (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h, if F (m, θ) = c then ν (m, θ) else 0 := fun x m => by
    rw [Finset.sum_comm]
    have hinner : ∀ θ : Fin h,
        ∑ z : Fin N → β,
          (if F (m, θ) = c then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
        (∏ i : Fin N, PX (x i)) * (if F (m, θ) = c then ν (m, θ) else 0) := fun θ => by
      by_cases hF : F (m, θ) = c
      · simp only [hF, ↓reduceIte]
        have hpull : ∀ z : Fin N → β,
            (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
              ((∏ i : Fin N, PX (x i)) * ν (m, θ)) * (∏ i : Fin N, W (x i) (z i)) := fun z => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun i b => W (x i) b)]
        simp [(hW _).2]
      · simp [hF]
    simp_rw [hinner, ← Finset.mul_sum]
  simp_rw [hsum_z, ← Finset.mul_sum, ← Finset.sum_mul, (isProb_pi hPX).2, one_mul]

lemma law_X_MΘ_func_indep_channelMaskDist {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq γ] {N h : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (hν : IsProb ν)
    (F : (Fin N → Bool) × Fin h → γ) (x : Fin N → α) (c : γ) :
    law (channelMaskDist PX W ν) (fun ω => (ω.1, F (ω.2.1, ω.2.2.2))) (x, c) =
      law (channelMaskDist PX W ν) (fun ω => ω.1) x *
        law (channelMaskDist PX W ν) (fun ω => F (ω.2.1, ω.2.2.2)) c := by
  rw [law_X_channelMaskDist hW hν x, law_MΘ_func_channelMaskDist hPX hW F c]
  unfold law channelMaskDist
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp only [Prod.mk.injEq, true_and]
    have hsum_z : ∀ m : Fin N → Bool,
        ∑ z : Fin N → β, ∑ θ : Fin h,
          (if F (m, θ) = c then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
        (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h, if F (m, θ) = c then ν (m, θ) else 0 := fun m => by
      rw [Finset.sum_comm]
      have hinner : ∀ θ : Fin h,
          ∑ z : Fin N → β,
            (if F (m, θ) = c then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
          (∏ i : Fin N, PX (x i)) * (if F (m, θ) = c then ν (m, θ) else 0) := fun θ => by
        by_cases hF : F (m, θ) = c
        · simp only [hF, ↓reduceIte]
          have hpull : ∀ z : Fin N → β,
              (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) =
                ((∏ i : Fin N, PX (x i)) * ν (m, θ)) * (∏ i : Fin N, W (x i) (z i)) := fun z => by ring
          simp_rw [hpull, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun i b => W (x i) b)]
          simp [(hW _).2]
        · simp [hF]
      simp_rw [hinner, ← Finset.mul_sum]
    simp_rw [hsum_z, ← Finset.mul_sum]
  · intro x' _ hx'; simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

lemma condDist_MΘ_func_channelMaskDist {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    {N h : ℕ} {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (F : (Fin N → Bool) × Fin h → γ) (c : γ) :
    let p_c : ℝ := ∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ else 0
    condDist (channelMaskDist PX W ν) (fun ω => F (ω.2.1, ω.2.2.2)) c =
      channelMaskDist PX W (fun mθ => if F mθ = c then ν mθ / p_c else 0) := by
  intro p_c
  funext ω
  unfold condDist
  rw [law_MΘ_func_channelMaskDist hPX hW F c]
  unfold channelMaskDist
  by_cases hF : F (ω.2.1, ω.2.2.2) = c
  · simp only [hF, ↓reduceIte, p_c]
    ring
  · simp [hF]

lemma isProb_condNu {N h : ℕ} {γ : Type*} [DecidableEq γ]
    {ν : (Fin N → Bool) × Fin h → ℝ} (hν : IsProb ν)
    (F : (Fin N → Bool) × Fin h → γ) {c : γ}
    (hc : 0 < ∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ else 0) :
    let p_c : ℝ := ∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ else 0
    IsProb (fun mθ => if F mθ = c then ν mθ / p_c else 0) := by
  intro p_c
  refine ⟨fun mθ => by dsimp only; split_ifs <;> [exact div_nonneg (hν.1 mθ) hc.le; exact le_rfl], ?_⟩
  have hpull : (∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ / p_c else 0) =
      (∑ mθ : (Fin N → Bool) × Fin h, if F mθ = c then ν mθ else 0) / p_c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun mθ _ => by split_ifs <;> simp
  rw [hpull]
  exact div_self hc.ne'

/-- Under `channelMaskDist PX W ν`, any subsequence selected by mask-dependent injective maps
`t m : ι → Fin N` (injective on `supp ν`) has exact product marginal `∏ k, PY PX W (y k)` and is
independent of every function `F (M, Θ)`. -/
lemma law_subseq_MΘ_func_channelMaskDist {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq γ] {N h : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W)
    (t : (Fin N → Bool) → (ι → Fin N))
    (ht_inj : ∀ m θ, ν (m, θ) ≠ 0 → Function.Injective (t m))
    (F : (Fin N → Bool) × Fin h → γ) (y : ι → β) (c : γ) :
    law (channelMaskDist PX W ν)
      (fun ω => ((fun k : ι => ω.2.2.1 (t ω.2.1 k)), F (ω.2.1, ω.2.2.2))) (y, c) =
      (∏ k : ι, PY PX W (y k)) *
        law (channelMaskDist PX W ν) (fun ω => F (ω.2.1, ω.2.2.2)) c := by
  rw [law_MΘ_func_channelMaskDist hPX hW F c]
  unfold law channelMaskDist
  simp_rw [Fintype.sum_prod_type]
  -- Swap `x` inside `(m, θ)` after summing over `z`
  have hinner_z : ∀ (x : Fin N → α) (m : Fin N → Bool),
      ∑ z : Fin N → β, ∑ θ : Fin h,
        (if ((fun k : ι => z (t m k)), F (m, θ)) = (y, c)
          then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
      ∑ θ : Fin h,
        (if F (m, θ) = c ∧ ν (m, θ) ≠ 0
          then ((∏ i : Fin N, PX (x i)) * ∏ k : ι, W (x (t m k)) (y k)) * ν (m, θ) else 0) := by
    intro x m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hcond : F (m, θ) = c ∧ ν (m, θ) ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hrew : ∀ z : Fin N → β,
          (if ((fun k : ι => z (t m k)), F (m, θ)) = (y, c)
            then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
          ((∏ i : Fin N, PX (x i)) * ν (m, θ)) *
            (if (fun k : ι => z (t m k)) = y then ∏ i : Fin N, W (x i) (z i) else 0) := by
        intro z
        simp only [Prod.mk.injEq, hcond.1, and_true]
        split_ifs <;> ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [sum_z_prod_W_of_injective W hW x (ht_inj m θ hcond.2) y]
      ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hF : F (m, θ) = c
      · have hν0 : ν (m, θ) = 0 := by tauto
        simp [hν0]
      · simp [Prod.mk.injEq, hF]
  simp_rw [hinner_z]
  rw [Finset.sum_comm]
  have hswap : ∀ m : Fin N → Bool,
      ∑ x : Fin N → α, ∑ θ : Fin h,
        (if F (m, θ) = c ∧ ν (m, θ) ≠ 0
          then ((∏ i : Fin N, PX (x i)) * ∏ k : ι, W (x (t m k)) (y k)) * ν (m, θ) else 0) =
      (∏ k : ι, PY PX W (y k)) * ∑ θ : Fin h, if F (m, θ) = c then ν (m, θ) else 0 := by
    intro m
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hF : F (m, θ) = c
    · by_cases hν0 : ν (m, θ) = 0
      · simp [hF, hν0]
      · have hcond : F (m, θ) = c ∧ ν (m, θ) ≠ 0 := ⟨hF, hν0⟩
        have hrew : ∀ x : Fin N → α,
            (if F (m, θ) = c ∧ ν (m, θ) ≠ 0
              then ((∏ i : Fin N, PX (x i)) * ∏ k : ι, W (x (t m k)) (y k)) * ν (m, θ) else 0) =
            ((∏ i : Fin N, PX (x i)) * ∏ k : ι, W (x (t m k)) (y k)) * ν (m, θ) := fun x =>
          ite_eq_left_iff.mpr (fun h => absurd hcond h)
        simp_rw [hrew, ← Finset.sum_mul]
        simp only [hF, ↓reduceIte]
        rw [sum_pi_prod_injective_gen hPX W (ht_inj m θ hν0) y]
    · simp [hF]
  simp_rw [hswap, ← Finset.mul_sum]

lemma law_X_subseq_channelMaskDist {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h ℓ : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} {ν : (Fin N → Bool) × Fin h → ℝ}
    (hW : IsStoch W) (t : (Fin N → Bool) → (Fin ℓ → Fin N))
    (ht_inj : ∀ m θ, ν (m, θ) ≠ 0 → Function.Injective (t m))
    (x : Fin N → α) (y : Fin ℓ → β) :
    let P_mask : (Fin ℓ → Fin N) → ℝ := fun s =>
      ∑ mθ : (Fin N → Bool) × Fin h, if t mθ.1 = s then ν mθ else 0
    law (channelMaskDist PX W ν)
      (fun ω => (ω.1, fun j : Fin ℓ => ω.2.2.1 (t ω.2.1 j))) (x, y) =
      jointLaw PX W P_mask (x, y) := by
  intro P_mask
  unfold law channelMaskDist jointLaw
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp only [Prod.mk.injEq, true_and]
    have hinner_z : ∀ m : Fin N → Bool,
        ∑ z : Fin N → β, ∑ θ : Fin h,
          (if (fun j : Fin ℓ => z (t m j)) = y
            then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
        (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h,
          (if ν (m, θ) = 0 then 0 else ν (m, θ) * ∏ j : Fin ℓ, W (x (t m j)) (y j)) := by
      intro m
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases hν0 : ν (m, θ) = 0
      · simp [hν0]
      · simp only [hν0, ↓reduceIte]
        have hpull : ∀ z : Fin N → β,
            (if (fun j : Fin ℓ => z (t m j)) = y
              then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * ν (m, θ) else 0) =
            ((∏ i : Fin N, PX (x i)) * ν (m, θ)) *
              (if (fun j : Fin ℓ => z (t m j)) = y then ∏ i : Fin N, W (x i) (z i) else 0) := by
          intro z; split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [sum_z_prod_W_of_injective W hW x (ht_inj m θ hν0) y]
        ring
    simp_rw [hinner_z, ← Finset.mul_sum]
    congr 1
    have hdrop0 : ∀ (m : Fin N → Bool) (θ : Fin h),
        (if ν (m, θ) = 0 then 0 else ν (m, θ) * ∏ j : Fin ℓ, W (x (t m j)) (y j)) =
          ν (m, θ) * ∏ j : Fin ℓ, W (x (t m j)) (y j) := fun m θ => by
      by_cases hν0 : ν (m, θ) = 0 <;> simp [hν0]
    simp_rw [hdrop0]
    simp only [P_mask, Finset.sum_mul, Fintype.sum_prod_type]
    have hswap : ∀ m : Fin N → Bool,
        ∑ s : Fin ℓ → Fin N, ∑ θ : Fin h,
          (if t m = s then ν (m, θ) else 0) * ∏ j : Fin ℓ, W (x (s j)) (y j) =
        ∑ θ : Fin h, ν (m, θ) * ∏ j : Fin ℓ, W (x (t m j)) (y j) := by
      intro m
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.sum_eq_single (t m)]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ (t m)) h
    -- Reorder `∑ s, ∑ m, ∑ θ` to `∑ m, ∑ s, ∑ θ`
    symm
    calc ∑ s : Fin ℓ → Fin N, ∑ m : Fin N → Bool, ∑ θ : Fin h,
            (if t m = s then ν (m, θ) else 0) * ∏ j : Fin ℓ, W (x (s j)) (y j)
        = ∑ m : Fin N → Bool, ∑ s : Fin ℓ → Fin N, ∑ θ : Fin h,
            (if t m = s then ν (m, θ) else 0) * ∏ j : Fin ℓ, W (x (s j)) (y j) :=
          Finset.sum_comm
      _ = ∑ m : Fin N → Bool, ∑ θ : Fin h, ν (m, θ) * ∏ j : Fin ℓ, W (x (t m j)) (y j) := by
          simp_rw [hswap]
  · intro x' _ hx'; simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Extract the first `B * ℓ` symbols of a list `l : List β` as a `B × ℓ` grid, or `none`. -/
def extractPref {β : Type*} (B ℓ : ℕ) (l : List β) : Option (Fin B → Fin ℓ → β) :=
  if h : B * ℓ ≤ l.length then
    some (fun ι j => l[ι.val * ℓ + j.val]'(by
      have h1 : (ι.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι.isLt
      have h2 : ι.val * ℓ + j.val < (ι.val + 1) * ℓ := by
        rw [add_mul, one_mul]; omega
      omega))
  else none

/-- Shared finite-block helpers for the Tier 1 lower bound. -/
private noncomputable def tier1Nu0 (N h : ℕ) (a : ℝ) (mθ : (Fin N → Bool) × Fin h) : ℝ :=
  maskWeight a mθ.1 * (1 / (h : ℝ))

private def tier1Eok {N : ℕ} (B ℓ : ℕ) (m : Fin N → Bool) : Bool :=
  decide (B * ℓ ≤ (retList m).length)

private noncomputable def tier1Nu1 (N h B ℓ : ℕ) (a δ : ℝ) (mθ : (Fin N → Bool) × Fin h) : ℝ :=
  if tier1Eok B ℓ mθ.1 = true then tier1Nu0 N h a mθ / (1 - δ) else 0

private def tier1SegPos {N : ℕ} (B ℓ : ℕ) (hN : 1 ≤ N) (m : Fin N → Bool)
    (ι : Fin B) (j : Fin ℓ) : Fin N :=
  if hok : ι.val * ℓ + j.val < (retList m).length then (retList m)[ι.val * ℓ + j.val]'hok
  else ⟨0, by omega⟩

private def tier1Umθ {N h : ℕ} (B ℓ : ℕ) (mθ : (Fin N → Bool) × Fin h) (ι : Fin B) : ℕ :=
  if tier1Eok B ℓ mθ.1 = true then (pos1 mθ.1 (ι.val * ℓ) + mθ.2.val) / h else 0

private def tier1RelY {N h : ℕ} (ℓ : ℕ) (ι_val j_val : ℕ)
    (mθ : (Fin N → Bool) × Fin h) : ℕ :=
  (pos1 mθ.1 (ι_val * ℓ) + mθ.2.val) % h +
    (pos1 mθ.1 (ι_val * ℓ + j_val + 1) - pos1 mθ.1 (ι_val * ℓ))

private lemma isProb_tier1Nu0 {N h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsProb (tier1Nu0 N h a) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun mθ => mul_nonneg (maskWeight_nonneg_lb ha0.le ha1.le mθ.1) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 : ∀ m : Fin N → Bool, ∑ _θ : Fin h, tier1Nu0 N h a (m, _θ) = maskWeight a m := fun m => by
    simp only [tier1Nu0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_pos.ne']
  simp_rw [h1]
  exact sum_maskWeight_lb a

private lemma tier1SegPos_inj {N h B ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N) {a δ : ℝ}
    {m : Fin N → Bool} {θ : Fin h} (hν1 : tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0) :
    Function.Injective (fun p : Fin B × Fin ℓ => tier1SegPos B ℓ hN m p.1 p.2) := by
  have hok : tier1Eok B ℓ m = true := by
    by_contra hne; simp [tier1Nu1, hne] at hν1
  have hlen : B * ℓ ≤ (retList m).length := by simpa [tier1Eok] using hok
  rintro ⟨ι₁, j₁⟩ ⟨ι₂, j₂⟩ heq
  have hlt1 : ι₁.val * ℓ + j₁.val < (retList m).length := by
    have h1 : (ι₁.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι₁.isLt
    have h2 : ι₁.val * ℓ + j₁.val < (ι₁.val + 1) * ℓ := by rw [add_mul, one_mul]; omega
    omega
  have hlt2 : ι₂.val * ℓ + j₂.val < (retList m).length := by
    have h1 : (ι₂.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι₂.isLt
    have h2 : ι₂.val * ℓ + j₂.val < (ι₂.val + 1) * ℓ := by rw [add_mul, one_mul]; omega
    omega
  simp only [tier1SegPos, hlt1, hlt2, ↓reduceDIte] at heq
  have hidx_eq : ι₁.val * ℓ + j₁.val = ι₂.val * ℓ + j₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (retList_getElem_strictMono m hlt1 hlt2 hlt) heq
    · exact ne_of_gt (retList_getElem_strictMono m hlt2 hlt1 hgt) heq
  have hidx_comm : ℓ * ι₁.val + j₁.val = ℓ * ι₂.val + j₂.val := by
    rw [mul_comm ℓ ι₁.val, mul_comm ℓ ι₂.val]; exact hidx_eq
  have hj1_lt : j₁.val < ℓ := j₁.isLt
  have hj2_lt : j₂.val < ℓ := j₂.isLt
  have hdiv := congrArg (· / ℓ) hidx_comm
  have hmod := congrArg (· % ℓ) hidx_comm
  rw [Nat.mul_add_div hℓ, Nat.mul_add_div hℓ,
    Nat.div_eq_of_lt hj1_lt, Nat.div_eq_of_lt hj2_lt, add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hmod
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

/-- Step 1: exact representation `iidDelMutualInfoNats N a PX W = log 2 * mutInfo μ X_rv Y_N`. -/
private lemma tier1_step1_mi_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h : ℕ} (hh : 1 ≤ h)
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let μ := channelMaskDist PX W (tier1Nu0 N h a)
    iidDelMutualInfoNats N a PX W =
      Real.log 2 * mutInfo μ (fun ω => ω.1) (fun ω => retainAlpha ω.2.2.1 ω.2.1) := by
  intro μ
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν0 : IsProb (tier1Nu0 N h a) := isProb_tier1Nu0 hh ha0 ha1
  have hμ : IsDist μ := isDist_channelMaskDist hPX hW hν0
  let X_rv : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h → Fin N → α := fun ω => ω.1
  let Y_N : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h → List β :=
    fun ω => retainAlpha ω.2.2.1 ω.2.1
  have hlaw_XY : ∀ (x : Fin N → α) (y : List β),
      law μ (fun ω => (X_rv ω, Y_N ω)) (x, y) =
        (∏ i : Fin N, PX (x i)) * dmcDelKernel N a W x y := by
    intro x y
    unfold law μ channelMaskDist dmcDelKernel
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [X_rv, Y_N, Prod.mk.injEq, true_and]
      have hinner : ∀ m : Fin N → Bool,
          ∑ z : Fin N → β, ∑ θ : Fin h,
            (if retainAlpha z m = y
              then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * tier1Nu0 N h a (m, θ)
              else 0) =
          (∏ i : Fin N, PX (x i)) * (maskWeight a m * wordTrans W (retainAlpha x m) y) := by
        intro m
        have hsum_θ : ∀ z : Fin N → β,
            ∑ θ : Fin h,
              (if retainAlpha z m = y
                then (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) * tier1Nu0 N h a (m, θ)
                else 0) =
            ((∏ i : Fin N, PX (x i)) * maskWeight a m) *
              (if retainAlpha z m = y then ∏ i : Fin N, W (x i) (z i) else 0) := by
          intro z
          by_cases hz : retainAlpha z m = y
          · simp only [hz, ↓reduceIte, tier1Nu0, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hh_pos.ne']
          · simp [hz]
        simp_rw [hsum_θ, ← Finset.mul_sum, sum_z_retainAlpha W hW x m y]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun z _ =>
        Finset.sum_eq_zero fun θ _ => by simp only [X_rv, Prod.mk.injEq, hx', false_and, ↓reduceIte]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  have hlaw_Y : ∀ y : List β, law μ Y_N y = iidOutputMarginal N a PX W y := by
    intro y
    rw [← law_pair_sum_left μ X_rv Y_N Finset.univ (fun _ => Finset.mem_univ _) y]
    simp_rw [hlaw_XY]
    rfl
  have hY_mem : ∀ ω, Y_N ω ∈ wordsUpToAlpha N := fun ω => by
    refine mem_wordsUpToAlpha_lb (Y_N ω) ?_
    simp only [Y_N, retainAlpha, List.length_map]
    exact retList_length_le ω.2.1
  rw [mutInfo_eq_ent_sub_condEnt, mul_sub,
    log2_mul_ent_eq_sum μ Y_N (wordsUpToAlpha N) hY_mem,
    condEnt_eq_sum_of_subset hμ Y_N X_rv Finset.univ (fun _ => Finset.mem_univ _),
    Finset.mul_sum]
  unfold iidDelMutualInfoNats
  congr 1
  · refine Finset.sum_congr rfl fun y _ => by rw [hlaw_Y y]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hlx : law μ X_rv x = ∏ i : Fin N, PX (x i) := law_X_channelMaskDist hW hν0 x
    rw [show Real.log 2 * (law μ X_rv x * ent (condDist μ X_rv x) Y_N) =
        law μ X_rv x * (Real.log 2 * ent (condDist μ X_rv x) Y_N) by ring,
      log2_mul_ent_eq_sum (condDist μ X_rv x) Y_N (wordsUpToAlpha N) hY_mem, hlx]
    by_cases hpx : (∏ i : Fin N, PX (x i)) = 0
    · simp [hpx]
    · congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [law_condDist, hlaw_XY x y, hlx, mul_div_cancel_left₀ _ hpx]

/-- Steps 2 & 3: independence of dither `Θ`, DPI to `B*ℓ` prefix, revealing `U`, and conditioning on `E_ok`. -/
private lemma tier1_step23_dpi_reveal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h B ℓ : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N)
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (h1mδ_pos : 0 < 1 - δ)
    (h1mδ_eq : 1 - δ = ∑ m : Fin N → Bool, if tier1Eok B ℓ m = true then maskWeight a m else 0) :
    let μ := channelMaskDist PX W (tier1Nu0 N h a)
    let μ1 := channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)
    (1 - δ) * mutInfo μ1 (fun ω => ω.1)
        (fun ω => ((fun ι j => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι j)),
          (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2))) -
      (1 - δ) * ent μ1 (fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2)) ≤
    mutInfo μ (fun ω => ω.1) (fun ω => retainAlpha ω.2.2.1 ω.2.1) := by
  intro μ μ1
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν0 : IsProb (tier1Nu0 N h a) := isProb_tier1Nu0 hh ha0 ha1
  have hμ : IsDist μ := isDist_channelMaskDist hPX hW hν0
  let Ω := (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h
  let X_rv : Ω → Fin N → α := fun ω => ω.1
  let Y_N : Ω → List β := fun ω => retainAlpha ω.2.2.1 ω.2.1
  let Θ_rv : Ω → Fin h := fun ω => ω.2.2.2
  let E_ok_rv : Ω → Bool := fun ω => tier1Eok B ℓ ω.2.1
  let Y_pref : Ω → Option (Fin B → Fin ℓ → β) := fun ω => extractPref B ℓ (Y_N ω)
  let Y_seg : Ω → Fin B → Fin ℓ → β := fun ω ι j => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι j)
  let U_rv : Ω → Fin B → ℕ := fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2)
  have hlaw_Eok_true : law μ E_ok_rv true = 1 - δ := by
    change law (channelMaskDist PX W (tier1Nu0 N h a)) (fun ω => tier1Eok B ℓ (ω.2.1, ω.2.2.2).1) true = 1 - δ
    rw [law_MΘ_func_channelMaskDist hPX hW (fun mθ => tier1Eok B ℓ mθ.1) true, Fintype.sum_prod_type, h1mδ_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : tier1Eok B ℓ m = true
    · simp only [hm, ↓reduceIte, tier1Nu0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hh_pos.ne']
    · simp [hm]
  have hpc_eq : (∑ mθ : (Fin N → Bool) × Fin h, if tier1Eok B ℓ mθ.1 = true then tier1Nu0 N h a mθ else 0) = 1 - δ := by
    have heq := law_MΘ_func_channelMaskDist hPX hW (fun mθ => tier1Eok B ℓ mθ.1) true (ν := tier1Nu0 N h a)
    change law μ E_ok_rv true = _ at heq
    rw [← heq, hlaw_Eok_true]
  have hν1_prob : IsProb (tier1Nu1 N h B ℓ a δ) := by
    have h1 := isProb_condNu hν0 (fun mθ => tier1Eok B ℓ mθ.1) (by rw [hpc_eq]; exact h1mδ_pos)
    dsimp only at h1
    rw [hpc_eq] at h1
    exact h1
  have hcond_eq_μ1 : condDist μ E_ok_rv true = μ1 := by
    have h1 := condDist_MΘ_func_channelMaskDist (ν := tier1Nu0 N h a) hPX hW
      (fun mθ => tier1Eok B ℓ mθ.1) true
    dsimp only at h1
    rw [hpc_eq] at h1
    exact h1
  -- Step 2: `mutInfo μ X_rv (Y_pref, Θ_rv) ≤ mutInfo μ X_rv Y_N`
  have hstep2 : mutInfo μ X_rv (fun ω => (Y_pref ω, Θ_rv ω)) ≤ mutInfo μ X_rv Y_N := by
    have hdpi : mutInfo μ X_rv (fun ω => (Y_pref ω, Θ_rv ω)) ≤
        mutInfo μ X_rv (fun ω => (Y_N ω, Θ_rv ω)) :=
      mutInfo_comp_right_le hμ X_rv (fun ω => (Y_N ω, Θ_rv ω)) (fun p => (extractPref B ℓ p.1, p.2))
    have hΘ_law : ∀ θ : Fin h, law μ Θ_rv θ = 1 / (h : ℝ) := by
      intro θ
      change law (channelMaskDist PX W (tier1Nu0 N h a)) (fun ω => (ω.2.1, ω.2.2.2).2) θ = 1 / (h : ℝ)
      rw [law_MΘ_func_channelMaskDist hPX hW Prod.snd θ, Fintype.sum_prod_type]
      have h1 : ∀ m : Fin N → Bool,
          ∑ θ' : Fin h, (if θ' = θ then tier1Nu0 N h a (m, θ') else 0) = maskWeight a m * (1 / (h : ℝ)) :=
        fun m => by simp [tier1Nu0]
      simp_rw [h1, ← Finset.sum_mul, sum_maskWeight_lb, one_mul]
    have hind_XY_Θ : ∀ (xy : (Fin N → α) × List β) (θ : Fin h),
        law μ (fun ω => ((X_rv ω, Y_N ω), Θ_rv ω)) (xy, θ) =
          law μ (fun ω => (X_rv ω, Y_N ω)) xy * law μ Θ_rv θ := by
      rintro ⟨x, y⟩ θ
      rw [hΘ_law θ]
      unfold law μ channelMaskDist
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ x' m z,
          ∑ θ' : Fin h,
            (if ((x', retainAlpha z m), θ') = ((x, y), θ)
              then (∏ i : Fin N, PX (x' i)) * (∏ i : Fin N, W (x' i) (z i)) * tier1Nu0 N h a (m, θ')
              else 0) =
          (if (x', retainAlpha z m) = (x, y)
            then (∏ i : Fin N, PX (x' i)) * (∏ i : Fin N, W (x' i) (z i)) * maskWeight a m else 0) *
            (1 / (h : ℝ)) := by
        intro x' m z
        rw [Finset.sum_eq_single θ]
        · by_cases hxy : (x', retainAlpha z m) = (x, y)
          · simp only [hxy, ↓reduceIte, tier1Nu0]; ring
          · simp [Prod.mk.injEq, hxy]
        · intro θ' _ hne; simp [Prod.mk.injEq, hne]
        · intro h'; exact absurd (Finset.mem_univ θ) h'
      have hinner2 : ∀ x' m z,
          ∑ θ' : Fin h,
            (if (x', retainAlpha z m) = (x, y)
              then (∏ i : Fin N, PX (x' i)) * (∏ i : Fin N, W (x' i) (z i)) * tier1Nu0 N h a (m, θ')
              else 0) =
          (if (x', retainAlpha z m) = (x, y)
            then (∏ i : Fin N, PX (x' i)) * (∏ i : Fin N, W (x' i) (z i)) * maskWeight a m else 0) := by
        intro x' m z
        by_cases hxy : (x', retainAlpha z m) = (x, y)
        · simp only [hxy, ↓reduceIte, tier1Nu0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hh_pos.ne']
        · simp [hxy]
      simp_rw [X_rv, Y_N, Θ_rv, hinner, hinner2, ← Finset.sum_mul]
    have hind_Y_Θ : ∀ (y : List β) (θ : Fin h),
        law μ (fun ω => (Y_N ω, Θ_rv ω)) (y, θ) = law μ Y_N y * law μ Θ_rv θ := by
      intro y θ
      have hsumL : ∑ x : Fin N → α, law μ (fun ω => ((X_rv ω, Y_N ω), Θ_rv ω)) ((x, y), θ) =
          law μ (fun ω => (Y_N ω, Θ_rv ω)) (y, θ) := by
        unfold law
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (X_rv ω)]
        · simp [Prod.mk.injEq]
        · intro x _ hx; simp [Prod.mk.injEq, Ne.symm hx]
        · intro h'; exact absurd (Finset.mem_univ (X_rv ω)) h'
      rw [← hsumL]
      simp_rw [hind_XY_Θ, ← Finset.sum_mul,
        law_pair_sum_left μ X_rv Y_N Finset.univ (fun _ => Finset.mem_univ _) y]
    have hMI_eq : mutInfo μ X_rv (fun ω => (Y_N ω, Θ_rv ω)) = mutInfo μ X_rv Y_N := by
      have hswap : mutInfo μ X_rv (fun ω => (Y_N ω, Θ_rv ω)) =
          mutInfo μ X_rv (fun ω => (Θ_rv ω, Y_N ω)) := by
        unfold mutInfo
        rw [ent_pair_swap μ Y_N Θ_rv]
        have hinj : Function.Injective (fun p : (Fin N → α) × (List β × Fin h) =>
            (p.1, (p.2.2, p.2.1))) := by
          rintro ⟨x₁, y₁, θ₁⟩ ⟨x₂, y₂, θ₂⟩ h'
          simp only [Prod.mk.injEq] at h'
          rcases h' with ⟨rfl, rfl, rfl⟩; rfl
        have h1 := (ent_comp_eq_of_injective μ (fun ω => (X_rv ω, (Y_N ω, Θ_rv ω))) hinj).symm
        rw [h1]
      rw [hswap, mutInfo_pair_right]
      have hc1 : condEnt μ Θ_rv Y_N = ent μ Θ_rv := by
        unfold condEnt; rw [ent_pair_of_indep hμ Y_N Θ_rv hind_Y_Θ]; ring
      have hc2 : condEnt μ Θ_rv (fun ω => (X_rv ω, Y_N ω)) = ent μ Θ_rv := by
        unfold condEnt; rw [ent_pair_of_indep hμ (fun ω => (X_rv ω, Y_N ω)) Θ_rv hind_XY_Θ]; ring
      rw [hc1, hc2, sub_self, add_zero]
    linarith
  -- Step 3: reveal `U_rv` and condition on `E_ok_rv`
  have hEok_of_pref : ∀ ω : Ω, E_ok_rv ω = (Y_pref ω).isSome := by
    intro ω
    have hlen_eq : (Y_N ω).length = (retList ω.2.1).length := by
      simp [Y_N, retainAlpha, retList]
    simp only [E_ok_rv, tier1Eok, Y_pref, extractPref, hlen_eq]
    by_cases hok : B * ℓ ≤ (retList ω.2.1).length
    · simp [hok]
    · simp [hok]
  let A : Ω → Option (Fin B → Fin ℓ → β) × Fin h × Bool :=
    fun ω => (Y_pref ω, (Θ_rv ω, E_ok_rv ω))
  have hMI_A : mutInfo μ X_rv (fun ω => (Y_pref ω, Θ_rv ω)) = mutInfo μ X_rv A := by
    let g_inj : Option (Fin B → Fin ℓ → β) × Fin h →
        Option (Fin B → Fin ℓ → β) × Fin h × Bool := fun p => (p.1, (p.2, p.1.isSome))
    have hg_inj : Function.Injective g_inj := by
      rintro ⟨o₁, θ₁⟩ ⟨o₂, θ₂⟩ h'
      simp only [g_inj, Prod.mk.injEq] at h'
      exact Prod.ext h'.1 h'.2.1
    have heqA : A = fun ω => g_inj (Y_pref ω, Θ_rv ω) := by
      funext ω; simp [A, g_inj, hEok_of_pref ω]
    rw [heqA, mutInfo_symm μ X_rv (fun ω => (Y_pref ω, Θ_rv ω)),
      mutInfo_symm μ X_rv (fun ω => g_inj (Y_pref ω, Θ_rv ω)),
      mutInfo_comp_left_eq_of_injective μ (fun ω => (Y_pref ω, Θ_rv ω)) X_rv hg_inj]
  let _instDecOpt : DecidableEq (Option (Fin B → Fin ℓ → β)) := inferInstance
  let _instDecA : DecidableEq (Option (Fin B → Fin ℓ → β) × Fin h × Bool) := inferInstance
  let _instDecU : DecidableEq (Fin B → ℕ) := inferInstance
  let _instDecUA : DecidableEq ((Fin B → ℕ) × (Option (Fin B → Fin ℓ → β) × Fin h × Bool)) := inferInstance
  let _instDecXA : DecidableEq ((Fin N → α) × (Option (Fin B → Fin ℓ → β) × Fin h × Bool)) := inferInstance
  let _instDecYUT : DecidableEq (Option (Fin B → Fin ℓ → β) × ((Fin B → ℕ) × Fin h)) := inferInstance
  let _instDecYUTE : DecidableEq ((Option (Fin B → Fin ℓ → β) × ((Fin B → ℕ) × Fin h)) × Bool) := inferInstance
  have hchain := mutInfo_pair_right μ X_rv U_rv A
  have hcond_nonneg : 0 ≤ condEnt μ U_rv (fun ω => (X_rv ω, A ω)) :=
    condEnt_nonneg hμ U_rv (fun ω => (X_rv ω, A ω))
  have hcond_le_Eok : condEnt μ U_rv A ≤ condEnt μ U_rv E_ok_rv :=
    condEnt_le_of_comp hμ U_rv A (fun p => p.2.2)
  have hcondEok_eq : condEnt μ U_rv E_ok_rv = (1 - δ) * ent μ1 U_rv := by
    rw [condEnt_eq_sum_of_subset hμ U_rv E_ok_rv Finset.univ (fun _ => Finset.mem_univ _),
      Fintype.sum_bool, hlaw_Eok_true, hcond_eq_μ1]
    have hfalse0 : law μ E_ok_rv false * ent (condDist μ E_ok_rv false) U_rv = 0 := by
      rcases eq_or_lt_of_le (law_nonneg hμ E_ok_rv false) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hconst : ∀ ω : Ω, condDist μ E_ok_rv false ω ≠ 0 → U_rv ω = (fun _ => 0) := by
          intro ω hω
          have hE : E_ok_rv ω = false := by
            by_contra hne; simp [condDist, hne] at hω
          funext ι
          simp only [U_rv, tier1Umθ]
          change (if E_ok_rv ω = true then _ else 0) = 0
          simp [hE]
        rw [ent_const_eq_zero (isDist_condDist hμ E_ok_rv hpos) U_rv (fun _ => 0) hconst, mul_zero]
    rw [hfalse0, add_zero]
  have hreord : mutInfo μ X_rv (fun ω => (U_rv ω, A ω)) =
      mutInfo μ X_rv (fun ω => ((Y_pref ω, (U_rv ω, Θ_rv ω)), E_ok_rv ω)) := by
    let perm : (Fin B → ℕ) × (Option (Fin B → Fin ℓ → β) × Fin h × Bool) →
        (Option (Fin B → Fin ℓ → β) × ((Fin B → ℕ) × Fin h)) × Bool :=
      fun p => ((p.2.1, (p.1, p.2.2.1)), p.2.2.2)
    have hperm : Function.Injective perm := by
      rintro ⟨u₁, y₁, θ₁, b₁⟩ ⟨u₂, y₂, θ₂, b₂⟩ h'
      simp only [perm, Prod.mk.injEq] at h'
      rcases h' with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; rfl
    rw [mutInfo_symm μ X_rv (fun ω => (U_rv ω, A ω)),
      mutInfo_symm μ X_rv (fun ω => ((Y_pref ω, (U_rv ω, Θ_rv ω)), E_ok_rv ω))]
    exact (mutInfo_comp_left_eq_of_injective μ (fun ω => (U_rv ω, A ω)) X_rv hperm).symm
  have hsplit_Eok :
      mutInfo μ X_rv (fun ω => ((Y_pref ω, (U_rv ω, Θ_rv ω)), E_ok_rv ω)) =
        ∑ b : Bool, law μ E_ok_rv b *
          mutInfo (condDist μ E_ok_rv b) X_rv (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))) :=
    mutInfo_pair_right_of_indep hμ X_rv (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))) E_ok_rv
      Finset.univ (fun _ => Finset.mem_univ _)
      (fun x b => law_X_MΘ_func_indep_channelMaskDist hPX hW hν0 (fun mθ => tier1Eok B ℓ mθ.1) x b)
  have hfalse_nonneg :
      0 ≤ law μ E_ok_rv false *
        mutInfo (condDist μ E_ok_rv false) X_rv (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))) := by
    rcases eq_or_lt_of_le (law_nonneg hμ E_ok_rv false) with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hpos.le (mutInfo_nonneg (isDist_condDist hμ E_ok_rv hpos) _ _)
  have hpref_eq_seg :
      mutInfo μ1 X_rv (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))) =
        mutInfo μ1 X_rv (fun ω => (Y_seg ω, (U_rv ω, Θ_rv ω))) := by
    have hsupp : ∀ ω : Ω, μ1 ω ≠ 0 → Y_pref ω = some (Y_seg ω) := by
      intro ω hω
      have hok : tier1Eok B ℓ ω.2.1 = true := by
        by_contra hne; simp [μ1, channelMaskDist, tier1Nu1, hne] at hω
      have hlen : B * ℓ ≤ (retList ω.2.1).length := by simpa [tier1Eok] using hok
      have hlenY : B * ℓ ≤ (Y_N ω).length := by
        simpa [Y_N, retainAlpha, retList] using hlen
      unfold Y_pref extractPref
      simp only [hlenY, ↓reduceDIte]
      congr 1
      funext ι j
      have hlt : ι.val * ℓ + j.val < ((List.finRange N).filter fun i => ω.2.1 i).length := by
        have h1 : (ι.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι.isLt
        have h2 : ι.val * ℓ + j.val < (ι.val + 1) * ℓ := by rw [add_mul, one_mul]; omega
        change ι.val * ℓ + j.val < (retList ω.2.1).length
        omega
      simp only [Y_N, Y_seg, retainAlpha, tier1SegPos, retList, List.getElem_map, hlt, ↓reduceDIte]
    let f_some : (Fin B → Fin ℓ → β) × ((Fin B → ℕ) × Fin h) →
        Option (Fin B → Fin ℓ → β) × ((Fin B → ℕ) × Fin h) := fun p => (some p.1, p.2)
    have hf_inj : Function.Injective f_some := by
      rintro ⟨y₁, s₁⟩ ⟨y₂, s₂⟩ h'
      simp only [f_some, Prod.mk.injEq, Option.some.injEq] at h'
      exact Prod.ext h'.1 h'.2
    rw [mutInfo_symm μ1 X_rv (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))),
      mutInfo_symm μ1 X_rv (fun ω => (Y_seg ω, (U_rv ω, Θ_rv ω)))]
    have hcongr :
        mutInfo μ1 (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω))) X_rv =
          mutInfo μ1 (fun ω => f_some (Y_seg ω, (U_rv ω, Θ_rv ω))) X_rv := by
      unfold mutInfo
      have h1 := ent_congr_of_supp μ1 (fun ω => (Y_pref ω, (U_rv ω, Θ_rv ω)))
        (fun ω => f_some (Y_seg ω, (U_rv ω, Θ_rv ω)))
        (fun ω hω => Prod.ext (hsupp ω hω) rfl)
      have h2 := ent_congr_of_supp μ1 (fun ω => ((Y_pref ω, (U_rv ω, Θ_rv ω)), X_rv ω))
        (fun ω => (f_some (Y_seg ω, (U_rv ω, Θ_rv ω)), X_rv ω))
        (fun ω hω => Prod.ext (Prod.ext (hsupp ω hω) rfl) rfl)
      dsimp only
      rw [h1, h2]
    rw [hcongr, mutInfo_comp_left_eq_of_injective μ1 (fun ω => (Y_seg ω, (U_rv ω, Θ_rv ω))) X_rv hf_inj]
  rw [Fintype.sum_bool, hlaw_Eok_true, hcond_eq_μ1, hpref_eq_seg] at hsplit_Eok
  linarith

/-- Step 4: segment chain rule on `μ1`, decomposing `I_{μ1}(X; Y_seg, U, Θ)` into `B` fiberwise segments. -/
private lemma tier1_step4_segment_chain {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h B ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N)
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    {a δ : ℝ} (hν1_prob : IsProb (tier1Nu1 N h B ℓ a δ)) :
    let μ1 := channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)
    let Y_seg := fun (ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h) (ι : Fin B) (j : Fin ℓ) =>
      ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι j)
    let U_rv := fun (ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h) =>
      tier1Umθ B ℓ (ω.2.1, ω.2.2.2)
    ∑ ι : Fin B,
      ∑ uθ ∈ Finset.univ.image (fun ω => (U_rv ω ι, ω.2.2.2)),
        law μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ *
          mutInfo (condDist μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ) (fun ω => ω.1) (fun ω => Y_seg ω ι) ≤
    mutInfo μ1 (fun ω => ω.1) (fun ω => (Y_seg ω, (U_rv ω, ω.2.2.2))) := by
  intro μ1 Y_seg U_rv
  have hμ1 : IsDist μ1 := isDist_channelMaskDist hPX hW hν1_prob
  let Ω := (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h
  let X_rv : Ω → Fin N → α := fun ω => ω.1
  let S1 : Ω → (Fin B → ℕ) × Fin h := fun ω => (U_rv ω, ω.2.2.2)
  have hsegPos_inj : ∀ m θ, tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0 →
      Function.Injective (fun p : Fin B × Fin ℓ => tier1SegPos B ℓ hN m p.1 p.2) :=
    fun _ _ hne => tier1SegPos_inj hℓ hN hne
  have hsegPos_coord_inj : ∀ (ι : Fin B) (m : Fin N → Bool) (θ : Fin h),
      tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0 →
      Function.Injective (fun j : Fin ℓ => tier1SegPos B ℓ hN m ι j) := fun ι m θ hne j₁ j₂ heq =>
    (Prod.mk.inj (hsegPos_inj m θ hne heq)).2
  have hind_X_S1 : ∀ x s, law μ1 (fun ω => (X_rv ω, S1 ω)) (x, s) = law μ1 X_rv x * law μ1 S1 s :=
    fun x s => law_X_MΘ_func_indep_channelMaskDist hPX hW hν1_prob
      (fun mθ => (tier1Umθ B ℓ mθ, mθ.2)) x s
  rw [mutInfo_pair_right μ1 X_rv Y_seg S1, mutInfo_of_indep hμ1 X_rv S1 hind_X_S1, zero_add]
  let curryE : (Fin B × Fin ℓ → β) ≃ (Fin B → Fin ℓ → β) := Equiv.curry (Fin B) (Fin ℓ) β
  have hlaw_Yseg_S1 : ∀ y s, law μ1 (fun ω => (Y_seg ω, S1 ω)) (y, s) =
      (∏ ι : Fin B, ∏ j : Fin ℓ, PY PX W (y ι j)) * law μ1 S1 s := by
    intro y s
    have h1 := law_subseq_MΘ_func_channelMaskDist hPX hW
      (fun m p => tier1SegPos B ℓ hN m p.1 p.2) hsegPos_inj
      (fun mθ => (tier1Umθ B ℓ mθ, mθ.2)) (curryE.symm y) s
    have heqL :
        law μ1 (fun ω => ((fun p : Fin B × Fin ℓ => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 p.1 p.2)), S1 ω))
          (curryE.symm y, s) = law μ1 (fun ω => (Y_seg ω, S1 ω)) (y, s) := by
      unfold law
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : ((fun p : Fin B × Fin ℓ => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 p.1 p.2)), S1 ω) =
          (curryE.symm y, s) ↔ (Y_seg ω, S1 ω) = (y, s) := by
        simp only [Prod.mk.injEq, and_congr_left_iff]
        intro _
        constructor
        · intro h'; funext ι j; exact congrFun h' (ι, j)
        · intro h'; funext p; exact congrFun (congrFun h' p.1) p.2
      exact if_congr hiff rfl rfl
    rw [← heqL]
    change law (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
      (fun ω => ((fun k : Fin B × Fin ℓ => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 k.1 k.2)),
        (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2))) (curryE.symm y, s) = _
    rw [h1, Fintype.prod_prod_type]
    rfl
  have hlaw_Yseg : ∀ y, law μ1 Y_seg y = ∏ ι : Fin B, ∏ j : Fin ℓ, PY PX W (y ι j) := by
    intro y
    rw [← law_pair_sum_right μ1 Y_seg S1 (Finset.univ.image S1)
      (fun ω => Finset.mem_image_of_mem S1 (Finset.mem_univ ω)) y]
    simp_rw [hlaw_Yseg_S1, ← Finset.mul_sum, sum_law_image_eq_one hμ1 S1, mul_one]
  have hcond_Yseg_S1 : condEnt μ1 Y_seg S1 = ∑ ι : Fin B, ent μ1 (fun ω => Y_seg ω ι) := by
    unfold condEnt
    rw [ent_pair_swap, ent_pair_of_indep hμ1 Y_seg S1 (fun y s => by
      rw [hlaw_Yseg_S1, hlaw_Yseg]), add_sub_cancel_right]
    exact ent_fin_eq_sum_of_prod_law Y_seg (fun _ yι => ∏ j : Fin ℓ, PY PX W (yι j))
      (fun _ => isProb_pi (isProb_PY hPX hW)) hlaw_Yseg
  have hcond_coord : ∀ ι : Fin B,
      ent μ1 (fun ω => Y_seg ω ι) = condEnt μ1 (fun ω => Y_seg ω ι) (fun ω => (U_rv ω ι, ω.2.2.2)) := by
    intro ι
    have hind : ∀ yι uθ,
        law μ1 (fun ω => (Y_seg ω ι, (U_rv ω ι, ω.2.2.2))) (yι, uθ) =
          law μ1 (fun ω => Y_seg ω ι) yι * law μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ := by
      intro yι uθ
      have h1 := law_subseq_MΘ_func_channelMaskDist hPX hW
        (fun m j => tier1SegPos B ℓ hN m ι j) (hsegPos_coord_inj ι)
        (fun mθ => (tier1Umθ B ℓ mθ ι, mθ.2)) yι uθ
      have hmarg : law μ1 (fun ω => Y_seg ω ι) yι = ∏ j : Fin ℓ, PY PX W (yι j) := by
        have h0 := law_subseq_MΘ_func_channelMaskDist hPX hW
          (fun m j => tier1SegPos B ℓ hN m ι j) (hsegPos_coord_inj ι) (fun _ => ()) yι ()
        have h1u : law μ1 (fun _ => ()) () = 1 := by unfold law; simp [hμ1.2]
        have hpair : law μ1 (fun ω => (Y_seg ω ι, ())) (yι, ()) = law μ1 (fun ω => Y_seg ω ι) yι := by
          unfold law; refine Finset.sum_congr rfl fun ω _ => by simp
        rw [← hpair]
        change law (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
          (fun ω => ((fun k : Fin ℓ => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι k)), ())) (yι, ()) = _
        rw [h0]
        change (∏ j : Fin ℓ, PY PX W (yι j)) * law μ1 (fun _ => ()) () = _
        rw [h1u, mul_one]
      rw [hmarg]
      exact h1
    unfold condEnt
    rw [ent_pair_swap, ent_pair_of_indep hμ1 _ _ hind]
    ring
  have hcond_XS1 :
      condEnt μ1 Y_seg (fun ω => (X_rv ω, S1 ω)) ≤
        ∑ ι : Fin B, condEnt μ1 (fun ω => Y_seg ω ι)
          (fun ω => (X_rv ω, (U_rv ω ι, ω.2.2.2))) := by
    rw [condEnt_fin_eq_sum hμ1 Y_seg (fun ω => (X_rv ω, S1 ω))]
    refine Finset.sum_le_sum fun ι _ => ?_
    exact condEnt_le_of_comp hμ1 (fun ω => Y_seg ω ι)
      (fun ω => (tuplePrefix ι.1 (Nat.le_of_lt ι.2) (Y_seg ω), (X_rv ω, S1 ω)))
      (fun p => (p.2.1, (p.2.2.1 ι, p.2.2.2)))
  have hrhs_eq :
      (∑ ι : Fin B,
        (condEnt μ1 (fun ω => Y_seg ω ι) (fun ω => (U_rv ω ι, ω.2.2.2)) -
          condEnt μ1 (fun ω => Y_seg ω ι) (fun ω => (X_rv ω, (U_rv ω ι, ω.2.2.2))))) =
      ∑ ι : Fin B,
        ∑ uθ ∈ Finset.univ.image (fun ω : Ω => (U_rv ω ι, ω.2.2.2)),
          law μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ *
            mutInfo (condDist μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ) X_rv (fun ω => Y_seg ω ι) := by
    refine Finset.sum_congr rfl fun ι _ => ?_
    have hind_Xi : ∀ x uθ,
        law μ1 (fun ω => (X_rv ω, (U_rv ω ι, ω.2.2.2))) (x, uθ) =
          law μ1 X_rv x * law μ1 (fun ω => (U_rv ω ι, ω.2.2.2)) uθ :=
      fun x uθ => law_X_MΘ_func_indep_channelMaskDist hPX hW hν1_prob
        (fun mθ => (tier1Umθ B ℓ mθ ι, mθ.2)) x uθ
    have hmi := mutInfo_pair_right μ1 X_rv (fun ω => Y_seg ω ι) (fun ω => (U_rv ω ι, ω.2.2.2))
    rw [mutInfo_of_indep hμ1 _ _ hind_Xi, zero_add] at hmi
    rw [← hmi]
    exact mutInfo_pair_right_of_indep hμ1 X_rv (fun ω => Y_seg ω ι) (fun ω => (U_rv ω ι, ω.2.2.2))
      (Finset.univ.image (fun ω => (U_rv ω ι, ω.2.2.2)))
      (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) hind_Xi
  rw [hcond_Yseg_S1]
  simp_rw [hcond_coord]
  rw [← hrhs_eq, Finset.sum_sub_distrib]
  linarith

/-- Steps 5 & 6: fiberwise Matched-Filter DV + Shift-Jensen + NegBin prefix dominance on segment `ι`. -/
private lemma tier1_step56_segment_dv_coll {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h B ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h) (hN : 1 ≤ N)
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ_nonneg : 0 ≤ δ) (h1mδ_pos : 0 < 1 - δ)
    (hν1_prob : IsProb (tier1Nu1 N h B ℓ a δ)) (ι : Fin B) :
    let κ : ℝ := γ / Kf
    let μ1 := channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)
    let Y_seg := fun (ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h) (j : Fin ℓ) =>
      ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι j)
    let S_ι := fun (ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h) =>
      (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)
    (κ ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2) -
        κ ^ 2 * (ℓ : ℝ) * δ ≤
      Real.log 2 *
        ∑ uθ ∈ Finset.univ.image S_ι,
          law μ1 S_ι uθ * mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg := by
  intro κ μ1 Y_seg S_ι
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ1 : IsDist μ1 := isDist_channelMaskDist hPX hW hν1_prob
  let Ω := (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h
  let img_ι : Finset (ℕ × Fin h) := Finset.univ.image S_ι
  let relY : Fin ℓ → Ω → ℕ := fun j ω => tier1RelY ℓ ι.val j.val (ω.2.1, ω.2.2.2)
  have hsegPos_coord_inj : ∀ (m : Fin N → Bool) (θ : Fin h),
      tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0 →
      Function.Injective (fun j : Fin ℓ => tier1SegPos B ℓ hN m ι j) := fun m θ hne j₁ j₂ heq =>
    (Prod.mk.inj (tier1SegPos_inj hℓ hN hne heq)).2
  -- Fiberwise DV lower bound
  have hfiber_dv : ∀ uθ ∈ img_ι,
      law μ1 S_ι uθ *
        ((κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
          (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2) ≤
      law μ1 S_ι uθ * (Real.log 2 * mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg) := by
    intro uθ _
    rcases eq_or_lt_of_le (law_nonneg hμ1 S_ι uθ) with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
      let p_c : ℝ := ∑ mθ : (Fin N → Bool) × Fin h,
        if (tier1Umθ B ℓ mθ ι, mθ.2) = uθ then tier1Nu1 N h B ℓ a δ mθ else 0
      have hpc_eq : p_c = law μ1 S_ι uθ :=
        (law_MΘ_func_channelMaskDist hPX hW (fun mθ => (tier1Umθ B ℓ mθ ι, mθ.2)) uθ).symm
      let νf : (Fin N → Bool) × Fin h → ℝ := fun mθ =>
        if (tier1Umθ B ℓ mθ ι, mθ.2) = uθ then tier1Nu1 N h B ℓ a δ mθ / p_c else 0
      have hνf_prob : IsProb νf :=
        isProb_condNu hν1_prob (fun mθ => (tier1Umθ B ℓ mθ ι, mθ.2))
          (by rw [← hpc_eq] at hp_pos; exact hp_pos)
      have hcond_eq : condDist μ1 S_ι uθ = channelMaskDist PX W νf :=
        condDist_MΘ_func_channelMaskDist hPX hW (fun mθ => (tier1Umθ B ℓ mθ ι, mθ.2)) uθ
      have hνf_inj : ∀ m θ, νf (m, θ) ≠ 0 →
          Function.Injective (fun j : Fin ℓ => tier1SegPos B ℓ hN m ι j) := by
        intro m θ hne
        have hν1_ne : tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0 := by intro h0; simp [νf, h0] at hne
        exact hsegPos_coord_inj m θ hν1_ne
      let P_mask : (Fin ℓ → Fin N) → ℝ := fun s =>
        ∑ mθ : (Fin N → Bool) × Fin h,
          if (fun j : Fin ℓ => tier1SegPos B ℓ hN mθ.1 ι j) = s then νf mθ else 0
      have hP_mask_prob : IsProb P_mask := by
        refine ⟨fun s => Finset.sum_nonneg fun mθ _ => by split_ifs <;> [exact hνf_prob.1 mθ; exact le_rfl], ?_⟩
        simp only [P_mask]
        rw [Finset.sum_comm]
        have h1 : ∀ mθ : (Fin N → Bool) × Fin h,
            (∑ s : Fin ℓ → Fin N, if (fun j : Fin ℓ => tier1SegPos B ℓ hN mθ.1 ι j) = s then νf mθ else 0) =
              νf mθ := fun mθ => by simp
        simp_rw [h1]
        exact hνf_prob.2
      have hP_mask_inj : ∀ s, P_mask s ≠ 0 → Function.Injective s := by
        intro s hs
        obtain ⟨⟨m, θ⟩, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        by_cases heq : (fun j : Fin ℓ => tier1SegPos B ℓ hN m ι j) = s
        · rw [← heq]
          have hνf_ne : νf (m, θ) ≠ 0 := by intro h0; simp [h0] at hne
          exact hνf_inj m θ hνf_ne
        · simp [heq] at hne
      have hMI_KL :
          Real.log 2 * mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg =
            KL_nats (jointLaw PX W P_mask) (prodLaw PX W) := by
        rw [log2_mul_mutInfo_eq_KL_nats (isDist_condDist hμ1 S_ι hp_pos) (fun ω => ω.1) Y_seg,
          hcond_eq]
        congr 1
        · funext xy
          exact law_X_subseq_channelMaskDist hW (fun m j => tier1SegPos B ℓ hN m ι j) hνf_inj xy.1 xy.2
        · funext xy
          unfold prodLaw
          rw [law_X_channelMaskDist hW hνf_prob xy.1]
          congr 1
          have h0 := law_subseq_MΘ_func_channelMaskDist hPX hW
            (fun m j => tier1SegPos B ℓ hN m ι j) hνf_inj (fun _ => ()) xy.2 ()
          have h1u : law (channelMaskDist PX W νf) (fun _ => ()) () = 1 := by
            unfold law; simp [(isDist_channelMaskDist hPX hW hνf_prob).2]
          have hpair : law (channelMaskDist PX W νf) (fun ω => (Y_seg ω, ())) (xy.2, ()) =
              law (channelMaskDist PX W νf) Y_seg xy.2 := by
            unfold law; refine Finset.sum_congr rfl fun ω _ => by simp
          rw [← hpair]
          change law (channelMaskDist PX W νf)
            (fun ω => ((fun k : Fin ℓ => ω.2.2.1 (tier1SegPos B ℓ hN ω.2.1 ι k)), ())) (xy.2, ()) = _
          rw [h0, h1u, mul_one]
      have hdv := (matched_filter_dv_lower_bound PX W hPX hW f g Kf γ hKf hγ
        hf_mean hf_bdd hg_mean hg_var hcorr P_mask hP_mask_prob hP_mask_inj).2
      have hmarg_relY : ∀ j : Fin ℓ,
          ∑ y ∈ Finset.range (N + h + 1), (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 =
            ∑ t : Fin N, (margPos P_mask t j) ^ 2 := by
        intro j
        have hmarg_eq : ∀ t : Fin N,
            margPos P_mask t j =
              ∑ mθ : (Fin N → Bool) × Fin h, if tier1SegPos B ℓ hN mθ.1 ι j = t then νf mθ else 0 := by
          intro t
          unfold margPos
          simp only [P_mask]
          have hite : ∀ s : Fin ℓ → Fin N,
              (if s j = t then ∑ mθ : (Fin N → Bool) × Fin h,
                if (fun j' : Fin ℓ => tier1SegPos B ℓ hN mθ.1 ι j') = s then νf mθ else 0 else 0) =
              ∑ mθ : (Fin N → Bool) × Fin h,
                if (fun j' : Fin ℓ => tier1SegPos B ℓ hN mθ.1 ι j') = s ∧ s j = t then νf mθ else 0 :=
            fun s => by by_cases hs : s j = t <;> simp [hs]
          simp_rw [hite]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun mθ _ => ?_
          rw [Finset.sum_eq_single (fun j' : Fin ℓ => tier1SegPos B ℓ hN mθ.1 ι j')]
          · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hrel_law : ∀ y : ℕ,
            law (condDist μ1 S_ι uθ) (relY j) y =
              ∑ mθ : (Fin N → Bool) × Fin h,
                if tier1RelY ℓ ι.val j.val mθ = y then νf mθ else 0 := by
          intro y
          rw [hcond_eq]
          exact law_MΘ_func_channelMaskDist hPX hW (tier1RelY ℓ ι.val j.val) y
        have hshift_supp : ∀ mθ : (Fin N → Bool) × Fin h, νf mθ ≠ 0 →
            h * uθ.1 + tier1RelY ℓ ι.val j.val mθ =
              (tier1SegPos B ℓ hN mθ.1 ι j).val + 1 + uθ.2.val := by
          intro ⟨m, θ⟩ hne
          dsimp only [tier1RelY]
          have hcond_mθ : (tier1Umθ B ℓ (m, θ) ι, θ) = uθ := by
            by_contra hnot; simp [νf, hnot] at hne
          have hν1_ne : tier1Nu1 N h B ℓ a δ (m, θ) ≠ 0 := by
            intro h0; simp [νf, h0] at hne
          have hok : tier1Eok B ℓ m = true := by
            by_contra hnot; simp [tier1Nu1, hnot] at hν1_ne
          have hlen : B * ℓ ≤ (retList m).length := by simpa [tier1Eok] using hok
          have hu_eq : uθ.1 = (pos1 m (ι.val * ℓ) + θ.val) / h := by
            have := congrArg Prod.fst hcond_mθ
            simpa [tier1Umθ, hok] using this.symm
          have hθ_eq : θ = uθ.2 := congrArg Prod.snd hcond_mθ
          have hlt_ij : ι.val * ℓ + j.val < (retList m).length := by
            have h1 : (ι.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι.isLt
            have h2 : ι.val * ℓ + j.val < (ι.val + 1) * ℓ := by rw [add_mul, one_mul]; omega
            omega
          have hstep_le : pos1 m (ι.val * ℓ) ≤ pos1 m (ι.val * ℓ + j.val + 1) := by
            have := pos1_step_le m (show ι.val * ℓ ≤ ι.val * ℓ + j.val + 1 by omega) (by omega)
            omega
          have hpos_seg : pos1 m (ι.val * ℓ + j.val + 1) = (tier1SegPos B ℓ hN m ι j).val + 1 := by
            simp [pos1, tier1SegPos, hlt_ij]
          have hdiv := Nat.div_add_mod (pos1 m (ι.val * ℓ) + θ.val) h
          rw [hu_eq, ← hθ_eq]
          omega
        let S_t : Finset (Fin N) :=
          Finset.univ.filter (fun t : Fin N => h * uθ.1 ≤ t.val + 1 + uθ.2.val)
        have hsum_t_filter : ∑ t : Fin N, (margPos P_mask t j) ^ 2 =
            ∑ t ∈ S_t, (margPos P_mask t j) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht_nmem => ?_
          have hlt : ¬ h * uθ.1 ≤ t.val + 1 + uθ.2.val := by simpa [S_t] using ht_nmem
          have hm0 : margPos P_mask t j = 0 := by
            rw [hmarg_eq t]
            refine Finset.sum_eq_zero fun mθ _ => ?_
            by_cases hνf0 : νf mθ = 0
            · simp [hνf0]
            · have hsh := hshift_supp mθ hνf0
              have hne : tier1SegPos B ℓ hN mθ.1 ι j ≠ t := by intro heq; rw [heq] at hsh; omega
              simp [hne]
          rw [hm0]; ring
        let img_y : Finset ℕ := S_t.image (fun t : Fin N => t.val + 1 + uθ.2.val - h * uθ.1)
        have himg_sub : img_y ⊆ Finset.range (N + h + 1) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
          refine Finset.mem_range.mpr ?_
          have htN : t.val < N := t.isLt
          have hθh : uθ.2.val < h := uθ.2.isLt
          omega
        have hsum_y_sub :
            ∑ y ∈ Finset.range (N + h + 1), (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 =
              ∑ y ∈ img_y, (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 := by
          symm
          refine Finset.sum_subset himg_sub fun y _ hy_nmem => ?_
          have hy0 : law (condDist μ1 S_ι uθ) (relY j) y = 0 := by
            rw [hrel_law y]
            refine Finset.sum_eq_zero fun mθ _ => ?_
            by_cases hνf0 : νf mθ = 0
            · simp [hνf0]
            · have hsh := hshift_supp mθ hνf0
              have hne : tier1RelY ℓ ι.val j.val mθ ≠ y := by
                intro heq
                rw [heq] at hsh
                have ht_mem : tier1SegPos B ℓ hN mθ.1 ι j ∈ S_t := by
                  simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                have hy_mem : y ∈ img_y := Finset.mem_image.mpr
                  ⟨tier1SegPos B ℓ hN mθ.1 ι j, ht_mem, by omega⟩
                exact hy_nmem hy_mem
              simp [hne]
          rw [hy0]; ring
        rw [hsum_y_sub, hsum_t_filter]
        have hinj_y : ∀ t₁ ∈ S_t, ∀ t₂ ∈ S_t,
            t₁.val + 1 + uθ.2.val - h * uθ.1 = t₂.val + 1 + uθ.2.val - h * uθ.1 → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ heq
          have h1 : h * uθ.1 ≤ t₁.val + 1 + uθ.2.val := (Finset.mem_filter.mp ht₁).2
          have h2 : h * uθ.1 ≤ t₂.val + 1 + uθ.2.val := (Finset.mem_filter.mp ht₂).2
          exact Fin.ext (by omega)
        rw [Finset.sum_image hinj_y]
        refine Finset.sum_congr rfl fun t ht => ?_
        congr 1
        rw [hrel_law, hmarg_eq]
        refine Finset.sum_congr rfl fun mθ _ => ?_
        by_cases hνf0 : νf mθ = 0
        · simp [hνf0]
        · have hsh := hshift_supp mθ hνf0
          have ht_le : h * uθ.1 ≤ t.val + 1 + uθ.2.val := (Finset.mem_filter.mp ht).2
          have hiff :
              (tier1RelY ℓ ι.val j.val mθ = t.val + 1 + uθ.2.val - h * uθ.1) ↔
              tier1SegPos B ℓ hN mθ.1 ι j = t := by
            constructor
            · intro heq; exact Fin.ext (by omega)
            · intro heq; rw [heq] at hsh; omega
          exact if_congr hiff rfl rfl
      rw [hMI_KL]
      simp_rw [hmarg_relY]
      exact hdv
  -- Shift-Jensen over `uθ ∈ img_ι`
  have hshift_jensen : ∀ (j : Fin ℓ) (y : ℕ),
      (law μ1 (relY j) y) ^ 2 ≤
        ∑ uθ ∈ img_ι, law μ1 S_ι uθ * (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 := by
    intro j y
    let a_w : ℕ × Fin h → ℝ := fun uθ => Real.sqrt (law μ1 S_ι uθ)
    let b_w : ℕ × Fin h → ℝ := fun uθ =>
      Real.sqrt (law μ1 S_ι uθ) * law (condDist μ1 S_ι uθ) (relY j) y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq img_ι a_w b_w
    have hsum_a2 : ∑ uθ ∈ img_ι, (a_w uθ) ^ 2 = 1 := by
      have h1 : ∀ uθ ∈ img_ι, (a_w uθ) ^ 2 = law μ1 S_ι uθ := fun uθ _ =>
        Real.sq_sqrt (law_nonneg hμ1 S_ι uθ)
      rw [Finset.sum_congr rfl h1]
      exact sum_law_image_eq_one hμ1 S_ι
    have hsum_b2 : ∑ uθ ∈ img_ι, (b_w uθ) ^ 2 =
        ∑ uθ ∈ img_ι, law μ1 S_ι uθ * (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 := by
      refine Finset.sum_congr rfl fun uθ _ => ?_
      simp only [b_w, mul_pow, Real.sq_sqrt (law_nonneg hμ1 S_ι uθ)]
    have hsum_ab : ∑ uθ ∈ img_ι, a_w uθ * b_w uθ = law μ1 (relY j) y := by
      have h1 : ∀ uθ ∈ img_ι, a_w uθ * b_w uθ = law μ1 (fun ω => (S_ι ω, relY j ω)) (uθ, y) := by
        intro uθ _
        have hnn := law_nonneg hμ1 S_ι uθ
        have hmul : a_w uθ * b_w uθ = law μ1 S_ι uθ * law (condDist μ1 S_ι uθ) (relY j) y := by
          simp only [a_w, b_w]
          calc Real.sqrt (law μ1 S_ι uθ) *
                (Real.sqrt (law μ1 S_ι uθ) * law (condDist μ1 S_ι uθ) (relY j) y)
              = (Real.sqrt (law μ1 S_ι uθ) * Real.sqrt (law μ1 S_ι uθ)) *
                  law (condDist μ1 S_ι uθ) (relY j) y := by ring
            _ = law μ1 S_ι uθ * law (condDist μ1 S_ι uθ) (relY j) y := by
                  rw [Real.mul_self_sqrt hnn]
        rw [hmul, law_condDist]
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0, zero_mul, law_pair_eq_zero_of_left_zero hμ1 S_ι (relY j) y h0.symm]
        · exact mul_div_cancel₀ _ hpos.ne'
      rw [Finset.sum_congr rfl h1]
      exact law_pair_sum_left μ1 S_ι (relY j) img_ι
        (fun ω => Finset.mem_image_of_mem S_ι (Finset.mem_univ ω)) y
    rw [hsum_ab, hsum_a2, one_mul, hsum_b2] at hcs
    exact hcs
  -- NegBin dominance for each coordinate `j : Fin ℓ`
  have hcoord_coll : ∀ j : Fin ℓ,
      (∑' y : ℕ, (unifPlusNegBinPMF h (j.val + 1) a y) ^ 2) - 2 * δ ≤
        ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 := by
    intro j
    set j1 : ℕ := j.val + 1
    have hj1_ge : 1 ≤ j1 := by omega
    let ay : ℕ → ℝ := fun y => (1 - δ) * law μ1 (relY j) y
    have hay_eq : ∀ y : ℕ,
        ay y = (1 / (h : ℝ)) * ∑ r : Fin h, ∑ m : Fin N → Bool,
          if B * ℓ ≤ (retList m).length ∧
              r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y
          then maskWeight a m else 0 := by
      intro y
      simp only [ay]
      have hlaw_rel : law μ1 (relY j) y =
          ∑ mθ : (Fin N → Bool) × Fin h,
            if tier1RelY ℓ ι.val j.val mθ = y then tier1Nu1 N h B ℓ a δ mθ else 0 :=
        law_MΘ_func_channelMaskDist hPX hW (tier1RelY ℓ ι.val j.val) y
      rw [hlaw_rel, Fintype.sum_prod_type, Finset.mul_sum]
      have hrew : ∀ m : Fin N → Bool,
          (1 - δ) * ∑ θ : Fin h,
            (if tier1RelY ℓ ι.val j.val (m, θ) = y then tier1Nu1 N h B ℓ a δ (m, θ) else 0) =
          (1 / (h : ℝ)) * ∑ r : Fin h,
            if B * ℓ ≤ (retList m).length ∧
                r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y
            then maskWeight a m else 0 := by
        intro m
        rw [← Equiv.sum_comp (finModShift h (pos1 m (ι.val * ℓ)) hh).symm,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmod_r : (pos1 m (ι.val * ℓ) +
            ((finModShift h (pos1 m (ι.val * ℓ)) hh).symm r).val) % h = r.val :=
          congrArg Fin.val ((finModShift h (pos1 m (ι.val * ℓ)) hh).apply_symm_apply r)
        simp only [tier1RelY, hmod_r]
        have hidx : ι.val * ℓ + j.val + 1 = ι.val * ℓ + j1 := by omega
        rw [hidx]
        by_cases hok : B * ℓ ≤ (retList m).length
        · have hE : tier1Eok B ℓ m = true := by simp [tier1Eok, hok]
          by_cases hy : r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y
          · simp only [hok, hy, and_self, ↓reduceIte, tier1Nu1, hE, tier1Nu0]
            field_simp [h1mδ_pos.ne', hh_pos.ne']
          · simp [hok, hy]
        · have hE : tier1Eok B ℓ m = false := by simp [tier1Eok, hok]
          simp [hok, tier1Nu1, hE]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    have hay_nonneg : ∀ y : ℕ, 0 ≤ ay y := fun y =>
      mul_nonneg h1mδ_pos.le (law_nonneg hμ1 (relY j) y)
    have hay_le_q : ∀ y : ℕ, ay y ≤ unifPlusNegBinPMF h j1 a y := by
      intro y
      rw [hay_eq y, unifPlusNegBinPMF_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
      by_cases hry : r.val ≤ y
      · have hrew_m :
            (∑ m : Fin N → Bool,
              if B * ℓ ≤ (retList m).length ∧
                  r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y
              then maskWeight a m else 0) =
            ∑ m : Fin N → Bool,
              if B * ℓ ≤ (retList m).length ∧
                  pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ) = y - r.val
              then maskWeight a m else 0 :=
          Finset.sum_congr rfl fun m _ =>
            if_congr (by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩) rfl rfl
        rw [hrew_m]
        have hdom := mask_gap_le_negBinPMF (N := N) ha0 ha1
          (k₁ := ι.val * ℓ) (k₂ := ι.val * ℓ + j1) (K := B * ℓ)
          (by omega)
          (by
            have h1 : (ι.val + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ ι.isLt
            rw [add_mul, one_mul] at h1; omega)
          (y - r.val)
        have hdiff : ι.val * ℓ + j1 - ι.val * ℓ = j1 := by omega
        rw [hdiff] at hdom
        have hiff : (j1 ≤ y - r.val) ↔ (j1 + r.val ≤ y) := by omega
        have hsub : y - r.val - j1 = y - j1 - r.val := by omega
        simpa only [hiff, hsub] using hdom
      · have hnot : ¬ j1 + r.val ≤ y := by omega
        simp only [hnot, ↓reduceIte]
        have hzero :
            (∑ m : Fin N → Bool,
              if B * ℓ ≤ (retList m).length ∧
                  r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y
              then maskWeight a m else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            have : ¬ (B * ℓ ≤ (retList m).length ∧
                r.val + (pos1 m (ι.val * ℓ + j1) - pos1 m (ι.val * ℓ)) = y) := by omega
            simp [this]
        rw [hzero]
    have hay_supp : ∀ y : ℕ, y ∉ Finset.range (N + h + 1) → ay y = 0 := by
      intro y hy
      have hge : N + h + 1 ≤ y := Nat.le_of_not_lt (Finset.mem_range.not.mp hy)
      have hlt_all : ∀ ω : Ω, relY j ω < N + h + 1 := fun ω => by
        have h1 : (pos1 ω.2.1 (ι.val * ℓ) + ω.2.2.2.val) % h < h := Nat.mod_lt _ hh
        have h2 : pos1 ω.2.1 (ι.val * ℓ + j.val + 1) ≤ N := pos1_le_N _ _
        simp only [relY, tier1RelY]; omega
      have hlaw0 : law μ1 (relY j) y = 0 := by
        unfold law
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hne : relY j ω ≠ y := by have := hlt_all ω; omega
        simp [hne]
      simp [ay, hlaw0]
    have hay_sum : ∑ y ∈ Finset.range (N + h + 1), ay y = 1 - δ := by
      simp only [ay, ← Finset.mul_sum]
      have hmem : ∀ ω : Ω, relY j ω ∈ Finset.range (N + h + 1) := fun ω => by
        refine Finset.mem_range.mpr ?_
        have h1 : (pos1 ω.2.1 (ι.val * ℓ) + ω.2.2.2.val) % h < h := Nat.mod_lt _ hh
        have h2 : pos1 ω.2.1 (ι.val * ℓ + j.val + 1) ≤ N := pos1_le_N _ _
        simp only [relY, tier1RelY]; omega
      rw [sum_law_eq_one_of_subset hμ1 (relY j) (Finset.range (N + h + 1)) hmem, mul_one]
    have hay_hasSum : HasSum ay (1 - δ) := by
      rw [← hay_sum]; exact hasSum_sum_of_ne_finset_zero hay_supp
    have hq_hasSum : HasSum (unifPlusNegBinPMF h j1 a) 1 :=
      hasSum_unifPlusNegBinPMF h j1 hh hj1_ge ha0 ha1
    have hdiff_hasSum : HasSum (fun y => unifPlusNegBinPMF h j1 a y - ay y) δ := by
      simpa [sub_sub_cancel] using hq_hasSum.sub hay_hasSum
    have hay2_summ : Summable (fun y => (ay y) ^ 2) :=
      summable_of_ne_finset_zero fun y hy => by rw [hay_supp y hy]; ring
    have hq2_summ : Summable (fun y => (unifPlusNegBinPMF h j1 a y) ^ 2) :=
      summable_unifPlusNegBinPMF_sq h j1 hh hj1_ge ha0 ha1
    have hsq_diff :
        (∑' y : ℕ, (unifPlusNegBinPMF h j1 a y) ^ 2) - (∑' y : ℕ, (ay y) ^ 2) ≤ 2 * δ := by
      rw [← hq2_summ.tsum_sub hay2_summ]
      have hpt : ∀ y : ℕ,
          (unifPlusNegBinPMF h j1 a y) ^ 2 - (ay y) ^ 2 ≤
            2 * (unifPlusNegBinPMF h j1 a y - ay y) := fun y => by
        have hq1 := unifPlusNegBinPMF_le_one h j1 hh hj1_ge ha0 ha1 y
        have ha_le := hay_le_q y
        have ha0' := hay_nonneg y
        nlinarith
      calc ∑' y : ℕ, ((unifPlusNegBinPMF h j1 a y) ^ 2 - (ay y) ^ 2)
          ≤ ∑' y : ℕ, 2 * (unifPlusNegBinPMF h j1 a y - ay y) :=
            (hq2_summ.sub hay2_summ).tsum_le_tsum hpt (hdiff_hasSum.summable.mul_left 2)
        _ = 2 * δ := by rw [tsum_mul_left, hdiff_hasSum.tsum_eq]
    have hay2_eq : ∑' y : ℕ, (ay y) ^ 2 = ∑ y ∈ Finset.range (N + h + 1), (ay y) ^ 2 :=
      tsum_eq_sum fun y hy => by rw [hay_supp y hy]; ring
    have hay2_le_law2 :
        ∑ y ∈ Finset.range (N + h + 1), (ay y) ^ 2 ≤
          ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [ay, mul_pow]
      have hsq_le1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (law μ1 (relY j) y)]
    linarith
  -- Combine over `j : Fin ℓ` and `uθ ∈ img_ι`
  have hsum_j :
      (κ ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2) -
          κ ^ 2 * (ℓ : ℝ) * δ ≤
        (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 := by
    have hIcc_eq :
        (∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2) =
          ∑ j : Fin ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h (j.val + 1) a y) ^ 2 := by
      symm
      refine Finset.sum_bij (fun (j : Fin ℓ) _ => j.val + 1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
      · intro j₁ _ j₂ _ h12; exact Fin.ext (by omega)
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    have hsum_coll :
        (∑ j : Fin ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h (j.val + 1) a y) ^ 2) - 2 * (ℓ : ℝ) * δ ≤
          ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) fun j _ => hcoord_coll j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_coll (show (0 : ℝ) ≤ κ ^ 2 / 2 by positivity)
    rw [hIcc_eq]
    linarith
  have hsum_uθ :
      (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 ≤
        Real.log 2 * ∑ uθ ∈ img_ι, law μ1 S_ι uθ *
          mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg := by
    have hswap :
        (∑ uθ ∈ img_ι, law μ1 S_ι uθ *
          ((κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
            (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2)) =
        (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
          ∑ uθ ∈ img_ι, law μ1 S_ι uθ * (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 := by
      have hpull : ∀ uθ ∈ img_ι,
          law μ1 S_ι uθ * ((κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
            (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2) =
          (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
            law μ1 S_ι uθ * (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2 := fun uθ _ => by
        rw [← mul_assoc, mul_comm (law μ1 S_ι uθ) (κ ^ 2 / 2), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hjens :
        (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2 ≤
          ∑ uθ ∈ img_ι, law μ1 S_ι uθ *
            ((κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
              (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2) := by
      rw [hswap]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun y _ => hshift_jensen j y) (by positivity)
    calc (κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1), (law μ1 (relY j) y) ^ 2
        ≤ ∑ uθ ∈ img_ι, law μ1 S_ι uθ *
            ((κ ^ 2 / 2) * ∑ j : Fin ℓ, ∑ y ∈ Finset.range (N + h + 1),
              (law (condDist μ1 S_ι uθ) (relY j) y) ^ 2) := hjens
      _ ≤ ∑ uθ ∈ img_ι, law μ1 S_ι uθ *
            (Real.log 2 * mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg) :=
          Finset.sum_le_sum hfiber_dv
      _ = Real.log 2 * ∑ uθ ∈ img_ι, law μ1 S_ι uθ *
            mutInfo (condDist μ1 S_ι uθ) (fun ω => ω.1) Y_seg := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uθ _ => by ring
  linarith

/-- Step 7: dithered grid entropy upper bound `(1 - δ) * log 2 * ent μ1 U_rv ≤ B * segEnt`. -/
private lemma tier1_step7_entropy_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N h B ℓ : ℕ} (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    {a δ ch β_ent : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hch : 0 < ch) (hβ : 0 < β_ent)
    (hδ_nonneg : 0 ≤ δ) (h1mδ_pos : 0 < 1 - δ)
    (hh_ge : ch * Real.sqrt (ℓ : ℝ) / a ≤ (h : ℝ))
    (hν1_prob : IsProb (tier1Nu1 N h B ℓ a δ)) :
    let μ1 := channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)
    let segEnt : ℝ := β_ent * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β_ent)
    (1 - δ) * (Real.log 2 * ent μ1 (fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2))) ≤
      (B : ℝ) * segEnt := by
  intro μ1 segEnt
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hμ1 : IsDist μ1 := isDist_channelMaskDist hPX hW hν1_prob
  have hsegEnt_nonneg : 0 ≤ segEnt :=
    add_nonneg (by positivity) (log_theta3_nonneg hβ)
  let Ω := (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h
  let U_rv : Ω → Fin B → ℕ := fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2)
  let M_inc : Ω → Fin B → ℕ := fun ω k =>
    if hk : k.val = 0 then 0 else U_rv ω k - U_rv ω ⟨k.val - 1, by omega⟩
  let prefSum : (Fin B → ℕ) → Fin B → ℕ := fun v ι =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin B => k.val ≤ ι.val), v k
  have hU_eq_pref : ∀ ω : Ω, μ1 ω ≠ 0 → U_rv ω = prefSum (M_inc ω) := by
    intro ω hω
    have hok : tier1Eok B ℓ ω.2.1 = true := by
      by_contra hne; simp [μ1, channelMaskDist, tier1Nu1, hne] at hω
    have hlen : B * ℓ ≤ (retList ω.2.1).length := by simpa [tier1Eok] using hok
    have hU0 : U_rv ω ⟨0, by omega⟩ = 0 := by
      simp only [U_rv, tier1Umθ, hok, ↓reduceIte, zero_mul, pos1, zero_add]
      exact Nat.div_eq_of_lt ω.2.2.2.isLt
    have hU_mono : ∀ k : Fin B, 1 ≤ k.val → U_rv ω ⟨k.val - 1, by omega⟩ ≤ U_rv ω k := by
      intro k hk1
      simp only [U_rv, tier1Umθ, hok, ↓reduceIte]
      refine Nat.div_le_div_right (Nat.add_le_add_right ?_ _)
      have hle1 : (k.val - 1) * ℓ ≤ k.val * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      have hle2 : k.val * ℓ ≤ (retList ω.2.1).length := by
        have : k.val * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ k.isLt.le; omega
      have := pos1_step_le ω.2.1 hle1 hle2
      omega
    funext ι
    suffices hind : ∀ n (hn : n < B),
        U_rv ω ⟨n, hn⟩ = ∑ k ∈ Finset.univ.filter (fun k : Fin B => k.val ≤ n), M_inc ω k by
      exact hind ι.val ι.isLt
    intro n
    induction n with
    | zero =>
      intro hn
      have hfilt : Finset.univ.filter (fun k : Fin B => k.val ≤ 0) = {⟨0, hn⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h0; ext; dsimp only; omega
        · intro h0; subst h0; simp
      rw [hfilt, Finset.sum_singleton]
      simp [M_inc, hU0]
    | succ n ih =>
      intro hn
      have hfilt :
          Finset.univ.filter (fun k : Fin B => k.val ≤ n + 1) =
            insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun k : Fin B => k.val ≤ n)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hle)
          · exact le_rfl
          · omega
      have hnmem : (⟨n + 1, hn⟩ : Fin B) ∉ Finset.univ.filter (fun k : Fin B => k.val ≤ n) := by simp
      rw [hfilt, Finset.sum_insert hnmem, ← ih (by omega)]
      have hmn : U_rv ω ⟨n, by omega⟩ ≤ U_rv ω ⟨n + 1, hn⟩ := by
        simpa using hU_mono ⟨n + 1, hn⟩ (by dsimp only; omega)
      simp only [M_inc, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      omega
  have hent_U_le : ent μ1 U_rv ≤ ∑ k : Fin B, ent μ1 (fun ω => M_inc ω k) := by
    calc ent μ1 U_rv
        = ent μ1 (fun ω => prefSum (M_inc ω)) := ent_congr_of_supp μ1 U_rv _ hU_eq_pref
      _ ≤ ent μ1 M_inc := ent_comp_le hμ1 M_inc prefSum
      _ ≤ ∑ k : Fin B, ent μ1 (fun ω => M_inc ω k) := ent_fin_le_sum hμ1 M_inc
  have hcoord_ent : ∀ k : Fin B, (1 - δ) * (Real.log 2 * ent μ1 (fun ω => M_inc ω k)) ≤ segEnt := by
    intro k
    by_cases hk0 : k.val = 0
    · have hconst : ∀ ω : Ω, μ1 ω ≠ 0 → M_inc ω k = 0 := fun ω _ => by simp [M_inc, hk0]
      rw [ent_const_eq_zero hμ1 (fun ω => M_inc ω k) 0 hconst, mul_zero, mul_zero]
      exact hsegEnt_nonneg
    · set ι₀ : ℕ := k.val - 1
      have hι0_succ : ι₀ + 1 = k.val := by omega
      let c0 : ℕ := Nat.floor ((ℓ : ℝ) / (a * (h : ℝ)) + 1 / 2)
      have hc0_dist : |((ℓ : ℝ) / (a * (h : ℝ)) - (c0 : ℝ))| ≤ 1 / 2 := by
        have hnn : 0 ≤ (ℓ : ℝ) / (a * (h : ℝ)) + 1 / 2 := by positivity
        have hle : (c0 : ℝ) ≤ (ℓ : ℝ) / (a * (h : ℝ)) + 1 / 2 := Nat.floor_le hnn
        have hlt : (ℓ : ℝ) / (a * (h : ℝ)) + 1 / 2 < (c0 : ℝ) + 1 := Nat.lt_floor_add_one _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hvar_M :
          ∑ ω : Ω, μ1 ω * (((M_inc ω k : ℕ) : ℝ) - (c0 : ℝ)) ^ 2 ≤
            (1 / ch ^ 2 + 1 / 2) / (1 - δ) := by
        let g_mθ : (Fin N → Bool) × Fin h → ℝ := fun mθ =>
          ((((tier1Umθ B ℓ mθ k - tier1Umθ B ℓ mθ ⟨k.val - 1, by omega⟩ : ℕ) : ℝ)) - (c0 : ℝ)) ^ 2
        have hsum_reduce :
            ∑ ω : Ω, μ1 ω * (((M_inc ω k : ℕ) : ℝ) - (c0 : ℝ)) ^ 2 =
              ∑ mθ : (Fin N → Bool) × Fin h, tier1Nu1 N h B ℓ a δ mθ * g_mθ mθ := by
          have heq_f : ∀ ω : Ω,
              μ1 ω * (((M_inc ω k : ℕ) : ℝ) - (c0 : ℝ)) ^ 2 =
                channelMaskDist PX W (tier1Nu1 N h B ℓ a δ) ω * g_mθ (ω.2.1, ω.2.2.2) := fun ω => by
            simp [μ1, M_inc, hk0, g_mθ, U_rv]
          simp_rw [heq_f, channelMaskDist]
          change ∑ ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h,
              (∏ i : Fin N, PX (ω.1 i)) * (∏ i : Fin N, W (ω.1 i) (ω.2.2.1 i)) *
                tier1Nu1 N h B ℓ a δ (ω.2.1, ω.2.2.2) * g_mθ (ω.2.1, ω.2.2.2) = _
          simp_rw [Fintype.sum_prod_type]
          have hinner_z : ∀ (x : Fin N → α) (m : Fin N → Bool),
              ∑ z : Fin N → β, ∑ θ : Fin h,
                (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) *
                  tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ) =
              (∏ i : Fin N, PX (x i)) * ∑ θ : Fin h, tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ) :=
            fun x m => by
              rw [Finset.sum_comm]
              have h1 : ∀ θ : Fin h,
                  ∑ z : Fin N → β,
                    (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) *
                      tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ) =
                  (∏ i : Fin N, PX (x i)) * (tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ)) := fun θ => by
                have hpull : ∀ z : Fin N → β,
                    (∏ i : Fin N, PX (x i)) * (∏ i : Fin N, W (x i) (z i)) *
                        tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ) =
                      ((∏ i : Fin N, PX (x i)) * (tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ))) *
                        (∏ i : Fin N, W (x i) (z i)) := fun z => by ring
                simp_rw [hpull, ← Finset.mul_sum]
                rw [← Fintype.prod_sum (fun i b => W (x i) b)]
                simp [(hW _).2]
              simp_rw [h1, ← Finset.mul_sum]
          simp_rw [hinner_z, ← Finset.mul_sum, ← Finset.sum_mul, (isProb_pi hPX).2, one_mul]
        rw [hsum_reduce, Fintype.sum_prod_type, le_div_iff₀ h1mδ_pos]
        have hper_m : ∀ m : Fin N → Bool,
            (∑ θ : Fin h, tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ)) * (1 - δ) ≤
              if B * ℓ ≤ (retList m).length then
                maskWeight a m *
                  (1 / 4 + (((pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) : ℕ) : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2)
              else 0 := by
          intro m
          by_cases hok : B * ℓ ≤ (retList m).length
          · have hE : tier1Eok B ℓ m = true := by simp [tier1Eok, hok]
            simp only [hok, ↓reduceIte]
            have hle_pos : pos1 m (ι₀ * ℓ) ≤ pos1 m (k.val * ℓ) := by
              have h1 : ι₀ * ℓ ≤ k.val * ℓ := Nat.mul_le_mul_right ℓ (by omega)
              have h2 : k.val * ℓ ≤ (retList m).length := by
                have : k.val * ℓ ≤ B * ℓ := Nat.mul_le_mul_right ℓ k.isLt.le; omega
              have := pos1_step_le m h1 h2; omega
            have hpull :
                (∑ θ : Fin h, tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ)) * (1 - δ) =
                  maskWeight a m * ((1 / (h : ℝ)) * ∑ θ : Fin h,
                    ((((pos1 m (ι₀ * ℓ) + (pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ)) + θ.val) / h : ℕ) : ℝ) -
                      (((pos1 m (ι₀ * ℓ) + θ.val) / h : ℕ) : ℝ) - (c0 : ℝ)) ^ 2) := by
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ => ?_
              have hU_le : (pos1 m (ι₀ * ℓ) + θ.val) / h ≤ (pos1 m (k.val * ℓ) + θ.val) / h :=
                Nat.div_le_div_right (Nat.add_le_add_right hle_pos _)
              have hadd : pos1 m (ι₀ * ℓ) + (pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ)) =
                  pos1 m (k.val * ℓ) := Nat.add_sub_of_le hle_pos
              have hcast_sub :
                  (((tier1Umθ B ℓ (m, θ) k - tier1Umθ B ℓ (m, θ) ⟨k.val - 1, by omega⟩ : ℕ) : ℝ)) =
                    (((pos1 m (k.val * ℓ) + θ.val) / h : ℕ) : ℝ) -
                      (((pos1 m (ι₀ * ℓ) + θ.val) / h : ℕ) : ℝ) := by
                simp only [tier1Umθ, hE, ↓reduceIte]
                exact Nat.cast_sub hU_le
              simp only [tier1Nu1, hE, ↓reduceIte, tier1Nu0, g_mθ, hcast_sub, hadd]
              field_simp [h1mδ_pos.ne', hh_pos.ne']
            rw [hpull]
            exact mul_le_mul_of_nonneg_left
              (dithered_increment_second_moment h (pos1 m (ι₀ * ℓ))
                (pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ)) hh (c0 : ℝ))
              (maskWeight_nonneg_lb ha0.le ha1.le m)
          · have hE : tier1Eok B ℓ m = false := by simp [tier1Eok, hok]
            simp [hok, tier1Nu1, hE]
        -- Evaluate NegBin second moment around `c0`
        let Δc : ℝ := (ℓ : ℝ) / (a * (h : ℝ)) - (c0 : ℝ)
        have hnb0 := hasSum_negBinPMF ℓ hℓ ha0 ha1
        have hnb1 := hasSum_negBinPMF_mean ℓ hℓ ha0 ha1
        have hnbv := hasSum_negBinPMF_var ℓ hℓ ha0 ha1
        have hnb_shift :
            HasSum (fun s : ℕ => ((ℓ + s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 * negBinPMF ℓ a s)
              ((ℓ : ℝ) * (1 - a) / (a ^ 2 * (h : ℝ) ^ 2) + Δc ^ 2) := by
          have hcomb := ((hnbv.mul_left (1 / (h : ℝ) ^ 2)).add
            ((hnb1.sub (hnb0.mul_left ((ℓ : ℝ) * (1 - a) / a))).mul_left (2 * Δc / (h : ℝ)))).add
            (hnb0.mul_left (Δc ^ 2))
          have hval :
              (1 / (h : ℝ) ^ 2) * ((ℓ : ℝ) * (1 - a) / a ^ 2) +
                (2 * Δc / (h : ℝ)) * (((ℓ : ℝ) * (1 - a) / a) - ((ℓ : ℝ) * (1 - a) / a) * 1) +
                Δc ^ 2 * 1 =
              (ℓ : ℝ) * (1 - a) / (a ^ 2 * (h : ℝ) ^ 2) + Δc ^ 2 := by
            field_simp [ha0.ne', hh_pos.ne']; ring
          rw [hval] at hcomb
          refine hcomb.congr_fun fun s => ?_
          have hlin : (ℓ + s : ℝ) / (h : ℝ) - (c0 : ℝ) =
              ((ℓ + s : ℝ) - (ℓ : ℝ) / a) / (h : ℝ) + Δc := by
            simp only [Δc]; field_simp [hh_pos.ne', ha0.ne']; ring
          have hlin2 : (ℓ + s : ℝ) - (ℓ : ℝ) / a = (s : ℝ) - (ℓ : ℝ) * (1 - a) / a := by
            field_simp [ha0.ne']; ring
          rw [hlin]
          symm
          calc (1 / (h : ℝ) ^ 2) * (((ℓ + s : ℝ) - (ℓ : ℝ) / a) ^ 2 * negBinPMF ℓ a s) +
                (2 * Δc / (h : ℝ)) * (((s : ℝ) * negBinPMF ℓ a s) - ((ℓ : ℝ) * (1 - a) / a) * negBinPMF ℓ a s) +
                Δc ^ 2 * negBinPMF ℓ a s
              = (1 / (h : ℝ) ^ 2) * (((ℓ + s : ℝ) - (ℓ : ℝ) / a) ^ 2 * negBinPMF ℓ a s) +
                (2 * Δc / (h : ℝ)) * (((ℓ + s : ℝ) - (ℓ : ℝ) / a) * negBinPMF ℓ a s) +
                Δc ^ 2 * negBinPMF ℓ a s := by rw [hlin2]; ring
            _ = (((ℓ + s : ℝ) - (ℓ : ℝ) / a) / (h : ℝ) + Δc) ^ 2 * negBinPMF ℓ a s := by ring
        rw [Finset.sum_mul]
        calc ∑ m : Fin N → Bool, (∑ θ : Fin h, tier1Nu1 N h B ℓ a δ (m, θ) * g_mθ (m, θ)) * (1 - δ)
            ≤ ∑ m : Fin N → Bool,
                if B * ℓ ≤ (retList m).length then
                  maskWeight a m *
                    (1 / 4 + (((pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) : ℕ) : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2)
                else 0 := Finset.sum_le_sum fun m _ => hper_m m
          _ = (1 / 4) * (∑ m : Fin N → Bool, if B * ℓ ≤ (retList m).length then maskWeight a m else 0) +
              ∑ s ∈ Finset.range (N + 1),
                (∑ m : Fin N → Bool,
                  if B * ℓ ≤ (retList m).length ∧ pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) = s
                  then maskWeight a m else 0) * ((s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 := by
              have hsplit : ∀ m : Fin N → Bool,
                  (if B * ℓ ≤ (retList m).length then
                    maskWeight a m *
                      (1 / 4 + (((pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) : ℕ) : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2)
                  else 0) =
                  (1 / 4) * (if B * ℓ ≤ (retList m).length then maskWeight a m else 0) +
                  (if B * ℓ ≤ (retList m).length then
                    maskWeight a m * (((pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) : ℕ) : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2
                  else 0) := fun m => by split_ifs <;> ring
              simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hgap_mem : pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) ∈ Finset.range (N + 1) := by
                have := pos1_le_N m (k.val * ℓ); exact Finset.mem_range.mpr (by omega)
              symm
              rw [Finset.sum_eq_single (pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ))]
              · by_cases hok : B * ℓ ≤ (retList m).length <;> simp [hok]
              · intro s _ hs; simp [Ne.symm hs]
              · intro h'; exact absurd hgap_mem h'
          _ ≤ 1 / 4 + ((ℓ : ℝ) * (1 - a) / (a ^ 2 * (h : ℝ) ^ 2) + Δc ^ 2) := by
              have h14 : (1 / 4) * (∑ m : Fin N → Bool,
                  if B * ℓ ≤ (retList m).length then maskWeight a m else 0) ≤ 1 / 4 := by
                have hle1 : (∑ m : Fin N → Bool,
                    if B * ℓ ≤ (retList m).length then maskWeight a m else 0) ≤ 1 := by
                  calc _ ≤ ∑ m : Fin N → Bool, maskWeight a m := Finset.sum_le_sum fun m _ => by
                          split_ifs <;> [exact le_rfl; exact maskWeight_nonneg_lb ha0.le ha1.le m]
                    _ = 1 := sum_maskWeight_lb a
                linarith
              have hdom_fin :
                  ∑ s ∈ Finset.range (N + 1),
                    (∑ m : Fin N → Bool,
                      if B * ℓ ≤ (retList m).length ∧ pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) = s
                      then maskWeight a m else 0) * ((s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 ≤
                  (ℓ : ℝ) * (1 - a) / (a ^ 2 * (h : ℝ) ^ 2) + Δc ^ 2 := by
                rw [← hnb_shift.tsum_eq]
                calc ∑ s ∈ Finset.range (N + 1),
                      (∑ m : Fin N → Bool,
                        if B * ℓ ≤ (retList m).length ∧ pos1 m (k.val * ℓ) - pos1 m (ι₀ * ℓ) = s
                        then maskWeight a m else 0) * ((s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2
                    ≤ ∑ s ∈ Finset.range (N + 1),
                        (if ℓ ≤ s then negBinPMF ℓ a (s - ℓ) else 0) * ((s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 := by
                      refine Finset.sum_le_sum fun s _ =>
                        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                      have hdom := mask_gap_le_negBinPMF (N := N) ha0 ha1
                        (k₁ := ι₀ * ℓ) (k₂ := k.val * ℓ) (K := B * ℓ)
                        (Nat.mul_lt_mul_of_pos_right (by omega) hℓ)
                        (Nat.mul_le_mul_right ℓ k.isLt.le) s
                      have hdiff : k.val * ℓ - ι₀ * ℓ = ℓ := by
                        rw [← hι0_succ, add_mul, one_mul]; omega
                      simpa only [hdiff] using hdom
                  _ = ∑ s ∈ (Finset.range (N + 1)).filter (fun s => ℓ ≤ s),
                        ((s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 * negBinPMF ℓ a (s - ℓ) := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
                  _ = ∑ s ∈ ((Finset.range (N + 1)).filter (fun s => ℓ ≤ s)).image (fun s => s - ℓ),
                        ((ℓ + s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 * negBinPMF ℓ a s := by
                      symm
                      rw [Finset.sum_image]
                      · refine Finset.sum_congr rfl fun s hs => ?_
                        have hls : ℓ ≤ s := (Finset.mem_filter.mp hs).2
                        have hcast : (ℓ : ℝ) + ((s - ℓ : ℕ) : ℝ) = (s : ℝ) := by
                          exact_mod_cast Nat.add_sub_of_le hls
                        rw [hcast]
                      · intro s₁ hs₁ s₂ hs₂ heq
                        have h1 := (Finset.mem_filter.mp hs₁).2
                        have h2 := (Finset.mem_filter.mp hs₂).2
                        dsimp only at heq
                        omega
                  _ ≤ ∑' s : ℕ, ((ℓ + s : ℝ) / (h : ℝ) - (c0 : ℝ)) ^ 2 * negBinPMF ℓ a s :=
                      hnb_shift.summable.sum_le_tsum _ fun s _ =>
                        mul_nonneg (sq_nonneg _) (negBinPMF_nonneg ℓ ha0.le ha1.le s)
              linarith
          _ ≤ 1 / ch ^ 2 + 1 / 2 := by
              have hvar_le : (ℓ : ℝ) * (1 - a) / (a ^ 2 * (h : ℝ) ^ 2) ≤ 1 / ch ^ 2 := by
                have hah_ge : ch * Real.sqrt (ℓ : ℝ) ≤ a * (h : ℝ) := by
                  have h1 := (div_le_iff₀ ha0).mp hh_ge
                  linarith
                have hsq_ge : ch ^ 2 * (ℓ : ℝ) ≤ a ^ 2 * (h : ℝ) ^ 2 := by
                  have h1 := pow_le_pow_left₀ (by positivity) hah_ge 2
                  rw [mul_pow, mul_pow, Real.sq_sqrt hℓ_pos.le] at h1
                  exact h1
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have h1ma : (ℓ : ℝ) * (1 - a) ≤ (ℓ : ℝ) := by nlinarith
                nlinarith
              have hΔ_sq : Δc ^ 2 ≤ 1 / 4 := by
                nlinarith [sq_abs Δc, abs_nonneg Δc, hc0_dist]
              linarith
      have hgibbs := log2_mul_ent_nat_le_theta3 hμ1 (fun ω => M_inc ω k) c0
        ((1 / ch ^ 2 + 1 / 2) / (1 - δ)) β_ent hβ hvar_M
      have hmul := mul_le_mul_of_nonneg_left hgibbs h1mδ_pos.le
      have hcancel : (1 - δ) * (β_ent * ((1 / ch ^ 2 + 1 / 2) / (1 - δ)) + Real.log (theta3 β_ent)) =
          β_ent * (1 / ch ^ 2 + 1 / 2) + (1 - δ) * Real.log (theta3 β_ent) := by
        field_simp [h1mδ_pos.ne']
      have hlog_le : (1 - δ) * Real.log (theta3 β_ent) ≤ Real.log (theta3 β_ent) := by
        nlinarith [log_theta3_nonneg hβ]
      simp only [segEnt]
      linarith
  calc (1 - δ) * (Real.log 2 * ent μ1 U_rv)
      ≤ (1 - δ) * (Real.log 2 * ∑ k : Fin B, ent μ1 (fun ω => M_inc ω k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hent_U_le hlog2.le) h1mδ_pos.le
    _ = ∑ k : Fin B, (1 - δ) * (Real.log 2 * ent μ1 (fun ω => M_inc ω k)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ _k : Fin B, segEnt := Finset.sum_le_sum fun k _ => hcoord_ent k
    _ = (B : ℝ) * segEnt := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Finite-block channel mutual-information lower bound (`SI-07d` bridge from `iidDelMutualInfoNats`
to `segGain`, `segEnt`, and the short-output tail probability `δ`). -/
theorem iidDelMutualInfoNats_tier1_finite_block_lower
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (B N : ℕ) (hB : 1 ≤ B)
    (hN : B * Nat.ceil ((40 / ((γ / Kf) ^ 2 * a)) ^ 2) ≤ N) :
    let κ : ℝ := γ / Kf
    let ch : ℝ := 3 / 5
    let β_ent : ℝ := 3 / 20
    let ℓ : ℕ := Nat.ceil ((40 / (κ ^ 2 * a)) ^ 2)
    let h : ℕ := Nat.ceil (ch * Real.sqrt (ℓ : ℝ) / a)
    let δ : ℝ :=
      ∑ m : Fin N → Bool,
        if (Finset.univ.filter (fun i : Fin N => m i = true)).card < B * ℓ
        then maskWeight a m else 0
    let segGain : ℝ :=
      (κ ^ 2 / 2) * ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2
    let segEnt : ℝ := β_ent * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β_ent)
    iidDelMutualInfoNats N a PX W ≥
      (1 - δ) * (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δ) - (B : ℝ) * segEnt := by
  let _instDecα : DecidableEq α := Classical.decEq α
  intro κ ch β_ent ℓ h δ segGain segEnt
  have hκ0 : 0 < κ := div_pos hγ hKf
  have hℓ_pos_nat : 1 ≤ ℓ := by
    have hpos : 0 < (40 / (κ ^ 2 * a)) ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hh_pos_nat : 1 ≤ h := by
    have hpos : 0 < ch * Real.sqrt (ℓ : ℝ) / a := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : 1 ≤ N := le_trans (Nat.mul_pos hB hℓ_pos_nat) hN
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hδ_eq : δ = ∑ m : Fin N → Bool, if tier1Eok B ℓ m = false then maskWeight a m else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff : (Finset.univ.filter (fun i : Fin N => m i = true)).card < B * ℓ ↔
        tier1Eok B ℓ m = false := by
      rw [← retList_length_eq_card]
      simp only [tier1Eok, decide_eq_false_iff_not, not_le]
    exact if_congr hiff rfl rfl
  have h1mδ_eq : 1 - δ = ∑ m : Fin N → Bool, if tier1Eok B ℓ m = true then maskWeight a m else 0 := by
    have hsum1 : (∑ m : Fin N → Bool, if tier1Eok B ℓ m = true then maskWeight a m else 0) +
        (∑ m : Fin N → Bool, if tier1Eok B ℓ m = false then maskWeight a m else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ m : Fin N → Bool,
          (if tier1Eok B ℓ m = true then maskWeight a m else 0) +
            (if tier1Eok B ℓ m = false then maskWeight a m else 0) = maskWeight a m :=
        fun m => by cases tier1Eok B ℓ m <;> simp
      simp_rw [h1]; exact sum_maskWeight_lb a
    rw [hδ_eq]; linarith
  have hδ_nonneg : 0 ≤ δ := by
    rw [hδ_eq]
    exact Finset.sum_nonneg fun m _ => by split_ifs <;> [exact maskWeight_nonneg_lb ha0.le ha1.le m; exact le_rfl]
  have h1mδ_pos : 0 < 1 - δ := by
    rw [h1mδ_eq]
    let m_all : Fin N → Bool := fun _ => true
    have hall_ok : tier1Eok B ℓ m_all = true := by
      simp only [tier1Eok, decide_eq_true_eq, retList_length_eq_card, m_all]
      simpa using hN
    have hpos_all : 0 < maskWeight a m_all := by
      unfold maskWeight
      simp only [m_all, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_pos ha0 N
    have hle : maskWeight a m_all ≤
        ∑ m : Fin N → Bool, if tier1Eok B ℓ m = true then maskWeight a m else 0 := by
      have := Finset.single_le_sum
        (f := fun m : Fin N → Bool => if tier1Eok B ℓ m = true then maskWeight a m else 0)
        (fun m _ => by split_ifs <;> [exact maskWeight_nonneg_lb ha0.le ha1.le m; exact le_rfl])
        (Finset.mem_univ m_all)
      simpa [hall_ok] using this
    linarith
  have hν0 : IsProb (tier1Nu0 N h a) := isProb_tier1Nu0 hh_pos_nat ha0 ha1
  have hpc_eq :
      (∑ mθ : (Fin N → Bool) × Fin h, if tier1Eok B ℓ mθ.1 = true then tier1Nu0 N h a mθ else 0) = 1 - δ := by
    rw [Fintype.sum_prod_type, h1mδ_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : tier1Eok B ℓ m = true
    · simp only [hm, ↓reduceIte, tier1Nu0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hh_pos.ne']
    · simp [hm]
  have hν1_prob : IsProb (tier1Nu1 N h B ℓ a δ) := by
    have h1 := isProb_condNu hν0 (fun mθ => tier1Eok B ℓ mθ.1) (by rw [hpc_eq]; exact h1mδ_pos)
    dsimp only at h1
    rw [hpc_eq] at h1
    exact h1
  have h1 := tier1_step1_mi_eq (N := N) hh_pos_nat PX W hPX hW ha0 ha1
  have h23 := tier1_step23_dpi_reveal (N := N) (B := B) (ℓ := ℓ) hh_pos_nat hN_ge1 PX W hPX hW
    ha0 ha1 h1mδ_pos h1mδ_eq
  have h4 := tier1_step4_segment_chain (N := N) (h := h) (B := B) (ℓ := ℓ) hℓ_pos_nat hN_ge1
    PX W hPX hW hν1_prob
  have h56 : ∀ ι : Fin B,
      segGain - κ ^ 2 * (ℓ : ℝ) * δ ≤
        Real.log 2 *
          ∑ uθ ∈ Finset.univ.image (fun ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h =>
              (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)),
            law (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
              (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ *
              mutInfo (condDist (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
                (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ)
                (fun ω => ω.1) (fun ω j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)) :=
    fun ι => tier1_step56_segment_dv_coll hℓ_pos_nat hh_pos_nat hN_ge1 PX W hPX hW
      f g Kf γ hKf hγ hf_mean hf_bdd hg_mean hg_var hcorr ha0 ha1 hδ_nonneg h1mδ_pos hν1_prob ι
  have h7 := tier1_step7_entropy_bound (N := N) (h := h) (B := B) (ℓ := ℓ) hB hℓ_pos_nat hh_pos_nat
    PX W hPX hW ha0 ha1 (ch := ch) (β_ent := β_ent) (by norm_num [ch]) (by norm_num [β_ent])
    hδ_nonneg h1mδ_pos (Nat.le_ceil _) hν1_prob
  have hgain_all :
      (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δ) ≤
        Real.log 2 * mutInfo (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)) (fun ω => ω.1)
          (fun ω => ((fun ι j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)),
            (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2))) := by
    calc (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δ)
        = ∑ _ι : Fin B, (segGain - κ ^ 2 * (ℓ : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ ι : Fin B, Real.log 2 *
            ∑ uθ ∈ Finset.univ.image (fun ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h =>
                (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)),
              law (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
                (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ *
                mutInfo (condDist (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
                  (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ)
                  (fun ω => ω.1) (fun ω j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)) :=
          Finset.sum_le_sum fun ι _ => h56 ι
      _ = Real.log 2 * ∑ ι : Fin B,
            ∑ uθ ∈ Finset.univ.image (fun ω : (Fin N → α) × (Fin N → Bool) × (Fin N → β) × Fin h =>
                (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)),
              law (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
                (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ *
                mutInfo (condDist (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
                  (fun ω => (tier1Umθ B ℓ (ω.2.1, ω.2.2.2) ι, ω.2.2.2)) uθ)
                  (fun ω => ω.1) (fun ω j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log 2 * mutInfo (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)) (fun ω => ω.1)
            (fun ω => ((fun ι j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)),
              (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2))) :=
          mul_le_mul_of_nonneg_left h4 hlog2.le
  have h23_scaled := mul_le_mul_of_nonneg_left h23 hlog2.le
  have hgain_scaled := mul_le_mul_of_nonneg_left hgain_all h1mδ_pos.le
  dsimp only at h1 h23_scaled h7
  have h23_rew :
      Real.log 2 *
        ((1 - δ) * mutInfo (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)) (fun ω => ω.1)
          (fun ω => ((fun ι j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)),
            (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2))) -
        (1 - δ) * ent (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
          (fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2))) =
      (1 - δ) * (Real.log 2 * mutInfo (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ)) (fun ω => ω.1)
          (fun ω => ((fun ι j => ω.2.2.1 (tier1SegPos B ℓ hN_ge1 ω.2.1 ι j)),
            (tier1Umθ B ℓ (ω.2.1, ω.2.2.2), ω.2.2.2)))) -
        (1 - δ) * (Real.log 2 * ent (channelMaskDist PX W (tier1Nu1 N h B ℓ a δ))
          (fun ω => tier1Umθ B ℓ (ω.2.1, ω.2.2.2))) := by ring
  have hmul_assoc :
      (1 - δ) * (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δ) =
        (1 - δ) * ((B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δ)) := by ring
  have hsegEnt_def : β_ent * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β_ent) = segEnt := rfl
  rw [h23_rew] at h23_scaled
  rw [hsegEnt_def] at h7
  linarith

end FiniteBlockChannelLower

end ShannonInvestigations.CubicDeletionRate
