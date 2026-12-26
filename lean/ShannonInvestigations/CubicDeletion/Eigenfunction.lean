import ShannonInvestigations.CubicDeletion.Chi2Collision
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.LinearCombination

/-!
# Repaired Theorem C Eigenfunction, Variational `R_JP` Recovery, and End-to-End Sun Theorem 2(b)

Establishes all remaining components of `SI-07a` (`IidDelRateAndSunUpperProp`):
1. `eigRoot_unique_in_Ioo` (repaired `D5`: unique root in `(1 - a, 1)`, zero `0/0` at `I2 = 1`).
2. `discrete_eigenfunction_general` (pure geometric `tsum`, zero Fourier integrals).
3. `eigVal_eq_inv_one_sub_zeta_c`: `eigVal I2 a = (1 - zeta_c I2 a)⁻¹`.
4. `collision_upper_bound_nonasymp`: `-a * log (1 - zeta_c I2 a) < I2^2 * a^3 / (4 * (1 - a))`.
5. `variational_recovery_R_JP`: variational optimality of `R_JP a` and `R_JP a < R_coll a`.
6. `iidDelRate_le_sun_upper`: end-to-end Sun Theorem 2(b) rate upper bound on `iidDelRate`.
7. `iidDelRate_and_sun_upper_verified : IidDelRateAndSunUpperProp`.
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators
open Set

/-! ### Part 1: Repaired Theorem C Eigenroot `eigRoot` in `(1 - a, 1)` (`D5` Closed) -/

/-- Repaired Theorem C (part 1): unique root `r₁ = eigRoot I2 a ∈ (1 - a, 1)` of
`Q(r) = ρ (1 - I2) r² + I2 (1 + ρ²) r - ρ (1 + I2)`. -/
theorem eigRoot_unique_in_Ioo (I2 a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    let ρ := 1 - a
    let Q (r : ℝ) : ℝ := ρ * (1 - I2) * r ^ 2 + I2 * (1 + ρ ^ 2) * r - ρ * (1 + I2)
    (ρ < eigRoot I2 a ∧ eigRoot I2 a < 1) ∧
    Q (eigRoot I2 a) = 0 ∧
    ∀ r : ℝ, ρ < r → r < 1 → Q r = 0 → r = eigRoot I2 a := by
  intro ρ Q
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  let disc : ℝ := I2 ^ 2 * (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2
  have hdisc_pos : 0 < disc := by
    simp only [disc]; positivity
  let s : ℝ := Real.sqrt disc
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  let D : ℝ := I2 * (1 + ρ ^ 2) + s
  have hD_pos : 0 < D := by simp only [D]; positivity
  have hr_eq : eigRoot I2 a = 2 * ρ * (1 + I2) / D := rfl
  -- Step 1: `ρ < eigRoot I2 a`
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρ_lt : ρ < eigRoot I2 a := by
    rw [hr_eq, lt_div_iff₀ hD_pos]
    have hs_lt : s < 2 + I2 * (1 - ρ ^ 2) := by
      rw [Real.sqrt_lt' (by positivity)]
      simp only [disc]
      nlinarith [mul_pos hI h1mρ2]
    simp only [D]
    nlinarith
  -- Step 2: `eigRoot I2 a < 1`
  have hr_lt_one : eigRoot I2 a < 1 := by
    rw [hr_eq, div_lt_one hD_pos]
    have hlt_s : 2 * ρ - I2 * (1 - ρ) ^ 2 < s := by
      by_cases hneg : 2 * ρ - I2 * (1 - ρ) ^ 2 ≤ 0
      · linarith
      · push Not at hneg
        rw [Real.lt_sqrt hneg.le]
        simp only [disc]
        have hdiff :
            (I2 ^ 2 * (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2) - (2 * ρ - I2 * (1 - ρ) ^ 2) ^ 2 =
              4 * ρ * I2 * (1 - ρ) ^ 2 * (1 + I2) := by ring
        have hpos : 0 < 4 * ρ * I2 * (1 - ρ) ^ 2 * (1 + I2) := by
          have : 0 < 1 - ρ := by linarith
          positivity
        linarith
    simp only [D]
    nlinarith
  -- Step 3: `Q (eigRoot I2 a) = 0`
  have hQ_zero : Q (eigRoot I2 a) = 0 := by
    simp only [Q, hr_eq]
    field_simp [hD_pos.ne']
    have hD_def : D = I2 * (1 + ρ ^ 2) + s := rfl
    have hdisc_def : disc = I2 ^ 2 * (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 := rfl
    rw [hD_def]
    linear_combination -ρ * (1 + I2) * (hs_sq.trans hdisc_def)
  -- Step 4: Uniqueness in `(ρ, 1)`
  have huniq : ∀ r : ℝ, ρ < r → r < 1 → Q r = 0 → r = eigRoot I2 a := by
    intro r hr_lo hr_hi hQr
    let r₁ := eigRoot I2 a
    have hsub : (r - r₁) * (ρ * (1 - I2) * (r + r₁) + I2 * (1 + ρ ^ 2)) = 0 := by
      have : (r - r₁) * (ρ * (1 - I2) * (r + r₁) + I2 * (1 + ρ ^ 2)) = Q r - Q r₁ := by
        simp only [Q]; ring
      rw [this, hQr, hQ_zero, sub_self]
    have hfac_pos : 0 < ρ * (1 - I2) * (r + r₁) + I2 * (1 + ρ ^ 2) := by
      have hsum_pos : 0 < r + r₁ := by linarith
      by_cases hI1 : I2 ≤ 1
      · have h1 : 0 ≤ ρ * (1 - I2) * (r + r₁) :=
          mul_nonneg (mul_nonneg hρ0.le (by linarith)) hsum_pos.le
        have h2 : 0 < I2 * (1 + ρ ^ 2) := by positivity
        linarith
      · push Not at hI1
        have hsum_lt : r + r₁ < 2 := by linarith
        have hneg_fac : ρ * (1 - I2) < 0 := mul_neg_of_pos_of_neg hρ0 (by linarith)
        have h1 : 2 * ρ * (1 - I2) < ρ * (1 - I2) * (r + r₁) := by nlinarith
        have h2 : 0 < 2 * ρ * (1 - I2) + I2 * (1 + ρ ^ 2) := by
          have : 2 * ρ * (1 - I2) + I2 * (1 + ρ ^ 2) = 2 * ρ + I2 * (1 - ρ) ^ 2 := by ring
          rw [this]
          positivity
        linarith
    rcases mul_eq_zero.mp hsub with h0 | h0
    · linarith
    · linarith
  exact ⟨⟨hρ_lt, hr_lt_one⟩, hQ_zero, huniq⟩

/-! ### Part 2: Exact Discrete Eigenfunction `discrete_eigenfunction_general` (Zero Integrals!) -/

private lemma tsum_int_split (f : ℤ → ℝ)
    (hpos : Summable fun n : ℕ => f (n : ℤ))
    (hneg : Summable fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :
    Summable f ∧ ∑' d : ℤ, f d = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have hneg' : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hneg
  refine ⟨Summable.of_nat_of_neg_add_one hpos hneg', ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hneg']
  simp only [Nat.cast_add, Nat.cast_one]

private lemma sum_geom_diff_range {ρ r : ℝ} (hne : r - ρ ≠ 0) (k : ℕ) :
    (∑ n ∈ Finset.range k, ρ ^ (k - n) * r ^ n) = ρ * (r ^ k - ρ ^ k) / (r - ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : (∑ n ∈ Finset.range k, ρ ^ (k + 1 - n) * r ^ n) =
        ρ * ∑ n ∈ Finset.range k, ρ ^ (k - n) * r ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : n < k := Finset.mem_range.mp hn
      have hexp : k + 1 - n = (k - n) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, ih, Nat.add_sub_cancel_left, pow_one]
    field_simp
    ring

/-- Repaired Theorem C (part 2): exact discrete eigenfunction `(P B ψ)(k) = Λ ψ(k)` for
`ψ(d) = (eigRoot I2 a)^|d|` and `Λ = eigVal I2 a`, for all `k : ℤ`. -/
theorem discrete_eigenfunction_general (I2 a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2)
    (k : ℤ) :
    let ρ := 1 - a
    let r := eigRoot I2 a
    ∑' d : ℤ, (a / (2 - a)) * ρ ^ (d - k).natAbs *
        (if d = 0 then 1 + I2 else (1 : ℝ)) * r ^ d.natAbs =
      eigVal I2 a * r ^ k.natAbs := by
  intro ρ r
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  obtain ⟨⟨hρ_lt_r, hr_lt_one⟩, hQ, _⟩ := eigRoot_unique_in_Ioo I2 a ha0 ha1 hI
  have hr0 : 0 < r := lt_trans hρ0 hρ_lt_r
  have hρr0 : 0 ≤ ρ * r := by positivity
  have hρr1 : ρ * r < 1 := by nlinarith
  have h2a_ne : (2 - a : ℝ) ≠ 0 := by linarith
  have hrρ_ne : r - ρ ≠ 0 := by linarith
  have h1ρr_ne : 1 - ρ * r ≠ 0 := by linarith
  -- Reduce to nonnegative `m = k.natAbs : ℕ` via symmetry `d ↦ -d` when `k < 0`
  suffices hnat : ∀ m : ℕ,
      ∑' d : ℤ, (a / (2 - a)) * ρ ^ (d - (m : ℤ)).natAbs *
          (if d = 0 then 1 + I2 else (1 : ℝ)) * r ^ d.natAbs =
        eigVal I2 a * r ^ m by
    by_cases hk : 0 ≤ k
    · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      simpa only [hk_eq] using hnat k.natAbs
    · push Not at hk
      have hk_eq : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk.le
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      have hsym : ∀ d : ℤ,
          (a / (2 - a)) * ρ ^ (-d - k).natAbs * (if -d = 0 then 1 + I2 else (1 : ℝ)) *
            r ^ (-d).natAbs =
          (a / (2 - a)) * ρ ^ (d - (k.natAbs : ℤ)).natAbs *
            (if d = 0 then 1 + I2 else (1 : ℝ)) * r ^ d.natAbs := by
        intro d
        have habs : (-d - k).natAbs = (d - (k.natAbs : ℤ)).natAbs := by
          rw [hk_eq]
          have : -d - k = -(d - (-k)) := by ring
          rw [this, Int.natAbs_neg]
        simp [habs]
      simp_rw [Equiv.neg_apply, hsym]
      exact hnat k.natAbs
  intro m
  -- Compute `∑' d : ℤ, ρ ^ |d - m| * r ^ |d|` by splitting into `d < 0`, `0 ≤ d < m`, `d ≥ m`
  let f : ℤ → ℝ := fun d => ρ ^ (d - (m : ℤ)).natAbs * r ^ d.natAbs
  have hf_neg_eq : ∀ n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = (ρ ^ (m + 1) * r) * (ρ * r) ^ n := by
    intro n
    simp only [f]
    have h1 : (-((n + 1 : ℕ) : ℤ) - (m : ℤ)).natAbs = n + m + 1 := by omega
    have h2 : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    rw [h1, h2, mul_pow]
    ring
  have hf_neg_sum : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) := by
    simp_rw [hf_neg_eq]
    exact (summable_geometric_of_lt_one hρr0 hρr1).mul_left _
  have hf_neg_val : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = ρ ^ (m + 1) * r / (1 - ρ * r) := by
    simp_rw [hf_neg_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρr0 hρr1, div_eq_mul_inv]
  have hf_tail_eq : ∀ n : ℕ, f (((n + m : ℕ) : ℤ)) = r ^ m * (ρ * r) ^ n := by
    intro n
    simp only [f]
    have h1 : (((n + m : ℕ) : ℤ) - (m : ℤ)).natAbs = n := by omega
    have h2 : (((n + m : ℕ) : ℤ)).natAbs = n + m := by omega
    rw [h1, h2, mul_pow]
    ring
  have hf_tail_sum : Summable (fun n : ℕ => f (((n + m : ℕ) : ℤ))) := by
    simp_rw [hf_tail_eq]
    exact (summable_geometric_of_lt_one hρr0 hρr1).mul_left _
  have hf_pos_sum : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_nat_add_iff m).mp hf_tail_sum
  have hf_pos_val : ∑' n : ℕ, f (n : ℤ) =
      ρ * (r ^ m - ρ ^ m) / (r - ρ) + r ^ m / (1 - ρ * r) := by
    rw [← hf_pos_sum.sum_add_tsum_nat_add m]
    congr 1
    · have hrange : ∀ n ∈ Finset.range m, f (n : ℤ) = ρ ^ (m - n) * r ^ n := by
        intro n hn
        have hlt : n < m := Finset.mem_range.mp hn
        simp only [f]
        have h1 : ((n : ℤ) - (m : ℤ)).natAbs = m - n := by omega
        have h2 : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
        rw [h1, h2]
      rw [Finset.sum_congr rfl hrange, sum_geom_diff_range hrρ_ne m]
    · simp_rw [hf_tail_eq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρr0 hρr1, div_eq_mul_inv]
  obtain ⟨hf_summable, hf_tsum⟩ := tsum_int_split f hf_pos_sum hf_neg_sum
  -- Rewrite the full integrand as `(a / (2 - a)) * (f d + if d = 0 then I2 * ρ^m else 0)`
  have hrew : ∀ d : ℤ,
      (a / (2 - a)) * ρ ^ (d - (m : ℤ)).natAbs * (if d = 0 then 1 + I2 else (1 : ℝ)) * r ^ d.natAbs =
      (a / (2 - a)) * (f d + if d = 0 then I2 * ρ ^ m else 0) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      simp only [f, ↓reduceIte, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero,
        pow_zero, mul_one]
      ring
    · simp only [f, hd, ite_false, add_zero]
      ring
  simp_rw [hrew]
  rw [tsum_mul_left]
  have hspike_sum : Summable (fun d : ℤ => if d = 0 then I2 * ρ ^ m else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun d hd => by
      have hne : d ≠ 0 := by simpa using hd
      simp [hne]
  rw [hf_summable.tsum_add hspike_sum, tsum_ite_eq, hf_tsum, hf_pos_val, hf_neg_val]
  -- Algebraic simplification using `Q(r) = 0`
  unfold eigVal
  have hQ_exp : ρ * (1 - I2) * r ^ 2 + I2 * (1 + ρ ^ 2) * r - ρ * (1 + I2) = 0 := hQ
  have halg :
      ρ * (r ^ m - ρ ^ m) / (r - ρ) + r ^ m / (1 - ρ * r) +
        ρ ^ (m + 1) * r / (1 - ρ * r) + I2 * ρ ^ m =
      r * (1 - ρ ^ 2) / ((r - ρ) * (1 - ρ * r)) * r ^ m := by
    field_simp [hrρ_ne, h1ρr_ne]
    linear_combination ρ ^ m * hQ_exp
  change (a / (2 - a)) *
      (ρ * (r ^ m - ρ ^ m) / (r - ρ) + r ^ m / (1 - ρ * r) +
        ρ ^ (m + 1) * r / (1 - ρ * r) + I2 * ρ ^ m) =
    (a / (2 - a)) * r * (1 - ρ ^ 2) / ((r - ρ) * (1 - ρ * r)) * r ^ m
  rw [halg]
  ring

/-! ### Part 3: `eigVal I2 a = (1 - zeta_c I2 a)⁻¹` and Non-Asymptotic Cubic Upper Bound -/

lemma zeta_c_bounds {I2 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    0 < zeta_c I2 a ∧ zeta_c I2 a < 1 := by
  unfold zeta_c
  dsimp only
  set vρ : ℝ := 2 * (1 - a) / a ^ 2
  have hvρ_pos : 0 < vρ := by
    have h1a : 0 < 1 - a := by linarith
    simp only [vρ]
    positivity
  have hrad_pos : 0 < vρ ^ 2 + 2 * vρ * I2 ^ 2 + I2 ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (vρ ^ 2 + 2 * vρ * I2 ^ 2 + I2 ^ 2) :=
    Real.sqrt_pos.mpr hrad_pos
  have hden_pos : 0 < (vρ + I2 ^ 2) + Real.sqrt (vρ ^ 2 + 2 * vρ * I2 ^ 2 + I2 ^ 2) := by
    positivity
  refine ⟨div_pos (sq_pos_of_pos hI) hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  linarith

/-- Exact identity relating Theorem C's eigenvalue `eigVal I2 a` to Sun's Green's-function root
`zeta_c I2 a`: `eigVal I2 a = (1 - zeta_c I2 a)⁻¹`. -/
theorem eigVal_eq_inv_one_sub_zeta_c {I2 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    eigVal I2 a = (1 - zeta_c I2 a)⁻¹ := by
  set ρ : ℝ := 1 - a with hρ_def
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have ha_ne : a ≠ 0 := ha0.ne'
  have h2a_ne : (2 - a : ℝ) ≠ 0 := by linarith
  set disc : ℝ := I2 ^ 2 * (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 with hdisc_def
  have hdisc_pos : 0 < disc := by positivity
  set s : ℝ := Real.sqrt disc
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  set D : ℝ := I2 * (1 + ρ ^ 2) + s with hD_def
  have hD_pos : 0 < D := by positivity
  obtain ⟨⟨hρ_lt_r, hr_lt_one⟩, _, _⟩ := eigRoot_unique_in_Ioo I2 a ha0 ha1 hI
  have hrρ_ne : eigRoot I2 a - ρ ≠ 0 := by linarith
  have h1ρr_ne : 1 - ρ * eigRoot I2 a ≠ 0 := by nlinarith
  -- Relate the square root in `zeta_c` directly to `s / a^2`
  have hsqrt_rel :
      Real.sqrt ((2 * (1 - a) / a ^ 2) ^ 2 + 2 * (2 * (1 - a) / a ^ 2) * I2 ^ 2 + I2 ^ 2) =
        s / a ^ 2 := by
    have hnn : 0 ≤ (2 * (1 - a) / a ^ 2) ^ 2 + 2 * (2 * (1 - a) / a ^ 2) * I2 ^ 2 + I2 ^ 2 := by
      have h1a : 0 < 1 - a := by linarith
      positivity
    rw [Real.sqrt_eq_iff_eq_sq hnn (div_nonneg hs_pos.le (sq_nonneg a))]
    conv_rhs => rw [div_pow, hs_sq]
    rw [hdisc_def, hρ_def]
    field_simp
    ring
  have hone_sub_zeta : 1 - zeta_c I2 a = (2 * ρ + s) / (2 * ρ + I2 ^ 2 * a ^ 2 + s) := by
    unfold zeta_c
    dsimp only
    rw [hsqrt_rel]
    have hden1 : 2 * (1 - a) / a ^ 2 + I2 ^ 2 + s / a ^ 2 ≠ 0 := by
      have h1a : 0 < 1 - a := by linarith
      have h1 : 0 < 2 * (1 - a) / a ^ 2 := by positivity
      have h2 : 0 < s / a ^ 2 := by positivity
      positivity
    have hden2 : 2 * ρ + I2 ^ 2 * a ^ 2 + s ≠ 0 := by positivity
    rw [hρ_def] at hden2 ⊢
    field_simp [hden1, hden2, ha_ne]
    ring
  have h2ρs_pos : 0 < 2 * ρ + s := by positivity
  have hinv : (1 - zeta_c I2 a)⁻¹ = (2 * ρ + I2 ^ 2 * a ^ 2 + s) / (2 * ρ + s) := by
    rw [hone_sub_zeta, inv_div]
  rw [hinv]
  -- Simplify `eigVal I2 a` using `r = 2 * ρ * (1 + I2) / D` and `1 - ρ^2 = a * (2 - a)`
  have heig_eq : eigVal I2 a = a ^ 2 * eigRoot I2 a / ((eigRoot I2 a - ρ) * (1 - ρ * eigRoot I2 a)) := by
    unfold eigVal
    change (a / (2 - a)) * eigRoot I2 a * (1 - ρ ^ 2) /
      ((eigRoot I2 a - ρ) * (1 - ρ * eigRoot I2 a)) = _
    have h1mρ2 : 1 - ρ ^ 2 = a * (2 - a) := by rw [hρ_def]; ring
    rw [h1mρ2]
    field_simp [h2a_ne, hrρ_ne, h1ρr_ne]
  rw [heig_eq]
  have hr_def : eigRoot I2 a = 2 * ρ * (1 + I2) / D := rfl
  have hden_eig : (eigRoot I2 a - ρ) * (1 - ρ * eigRoot I2 a) ≠ 0 := mul_ne_zero hrρ_ne h1ρr_ne
  rw [div_eq_div_iff hden_eig h2ρs_pos.ne', hr_def]
  have hf1_eq : 2 * ρ * (1 + I2) / D - ρ = (2 * ρ * (1 + I2) - ρ * D) / D := by
    field_simp [hD_pos.ne']
  have hf2_eq : 1 - ρ * (2 * ρ * (1 + I2) / D) = (D - 2 * ρ ^ 2 * (1 + I2)) / D := by
    field_simp [hD_pos.ne']
  rw [hf1_eq, hf2_eq]
  have ha_def : a = 1 - ρ := by linarith
  have hpoly :
      a ^ 2 * (2 * ρ * (1 + I2)) * D * (2 * ρ + s) =
      (2 * ρ * (1 + I2) - ρ * D) * (D - 2 * ρ ^ 2 * (1 + I2)) * (2 * ρ + I2 ^ 2 * a ^ 2 + s) := by
    rw [hD_def, ha_def]
    linear_combination
      (ρ * s + 2 * ρ * I2 + ρ * I2 ^ 2 - 2 * ρ ^ 2 - 4 * ρ ^ 2 * I2 - 2 * ρ ^ 2 * I2 ^ 2 +
        2 * ρ ^ 3 * I2 + ρ ^ 3 * I2 ^ 2) * (hs_sq.trans hdisc_def)
  calc a ^ 2 * (2 * ρ * (1 + I2) / D) * (2 * ρ + s)
      = (a ^ 2 * (2 * ρ * (1 + I2)) * D * (2 * ρ + s)) / D ^ 2 := by field_simp [hD_pos.ne']
    _ = ((2 * ρ * (1 + I2) - ρ * D) * (D - 2 * ρ ^ 2 * (1 + I2)) *
          (2 * ρ + I2 ^ 2 * a ^ 2 + s)) / D ^ 2 := by rw [hpoly]
    _ = (2 * ρ + I2 ^ 2 * a ^ 2 + s) *
          ((2 * ρ * (1 + I2) - ρ * D) / D * ((D - 2 * ρ ^ 2 * (1 + I2)) / D)) := by
        field_simp [hD_pos.ne']

lemma eigVal_gt_one {I2 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    1 < eigVal I2 a := by
  rw [eigVal_eq_inv_one_sub_zeta_c ha0 ha1 hI]
  obtain ⟨hz0, hz1⟩ := zeta_c_bounds ha0 ha1 hI
  exact (one_lt_inv₀ (by linarith)).mpr (by linarith)

/-- Non-asymptotic strict cubic upper bound (Sun Eq. (11)):
`-a * log (1 - zeta_c I2 a) < I2^2 * a^3 / (4 * (1 - a))`. -/
theorem collision_upper_bound_nonasymp (I2 a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    -a * Real.log (1 - zeta_c I2 a) < I2 ^ 2 * a ^ 3 / (4 * (1 - a)) := by
  obtain ⟨hz0, hz1⟩ := zeta_c_bounds ha0 ha1 hI
  set z := zeta_c I2 a
  set vρ : ℝ := 2 * (1 - a) / a ^ 2
  have hvρ_pos : 0 < vρ := by
    have h1a : 0 < 1 - a := by linarith
    simp only [vρ]
    positivity
  set u : ℝ := Real.sqrt (vρ ^ 2 + 2 * vρ * I2 ^ 2 + I2 ^ 2)
  have hvρ_lt_u : vρ < u := by
    rw [Real.lt_sqrt hvρ_pos.le]
    nlinarith [sq_pos_of_pos hI]
  have hden_pos : 0 < vρ + I2 ^ 2 + u := by positivity
  have hz_eq : z = I2 ^ 2 / (vρ + I2 ^ 2 + u) := rfl
  have h1z_eq : 1 - z = (vρ + u) / (vρ + I2 ^ 2 + u) := by
    rw [hz_eq]; field_simp [hden_pos.ne']; ring
  have hratio : z / (1 - z) = I2 ^ 2 / (vρ + u) := by
    rw [h1z_eq, hz_eq]
    have hvu_pos : 0 < vρ + u := by positivity
    field_simp [hden_pos.ne', hvu_pos.ne']
  have hlog_le : -Real.log (1 - z) ≤ z / (1 - z) := by
    have h1z_pos : 0 < 1 - z := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
    rw [Real.log_inv] at h1
    have h2 : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [h1z_pos.ne']; ring
    linarith
  have hstrict : z / (1 - z) < I2 ^ 2 * a ^ 2 / (4 * (1 - a)) := by
    rw [hratio]
    have h2v : 2 * vρ < vρ + u := by linarith
    have hstep1 : I2 ^ 2 / (vρ + u) < I2 ^ 2 / (2 * vρ) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hI) (by positivity) h2v
    have hstep2 : I2 ^ 2 / (2 * vρ) = I2 ^ 2 * a ^ 2 / (4 * (1 - a)) := by
      simp only [vρ]
      have h1a : (1 - a : ℝ) ≠ 0 := by linarith
      field_simp [ha0.ne', h1a]
      ring
    linarith
  have hmul : -a * Real.log (1 - z) ≤ a * (z / (1 - z)) := by
    have := mul_le_mul_of_nonneg_left hlog_le ha0.le
    linarith
  have hmul2 : a * (z / (1 - z)) < a * (I2 ^ 2 * a ^ 2 / (4 * (1 - a))) :=
    mul_lt_mul_of_pos_left hstrict ha0
  have heq : a * (I2 ^ 2 * a ^ 2 / (4 * (1 - a))) = I2 ^ 2 * a ^ 3 / (4 * (1 - a)) := by ring
  linarith

/-! ### Part 4: Variational Recovery of `R_JP` and `R_JP a < R_coll a` -/

private lemma x_JP_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < x_JP a ∧ x_JP a < 1 ∧ (x_JP a) ^ 2 + 3 * a * x_JP a - (1 - a) = 0 := by
  unfold x_JP
  have hrad_pos : 0 < 9 * a ^ 2 - 4 * a + 4 := by nlinarith
  have hsq : (Real.sqrt (9 * a ^ 2 - 4 * a + 4)) ^ 2 = 9 * a ^ 2 - 4 * a + 4 :=
    Real.sq_sqrt hrad_pos.le
  have hlo : 3 * a < Real.sqrt (9 * a ^ 2 - 4 * a + 4) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hhi : Real.sqrt (9 * a ^ 2 - 4 * a + 4) < 2 + 3 * a := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

/-- Sun Theorem 2(c): variational optimality of `R_JP a` and strict improvement `R_JP a < R_coll a`. -/
theorem variational_recovery_R_JP (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ a' : ℝ, 0 < a' → a' < 1 →
      R_JP a ≤ a * Real.log (1 + a' ^ 2 / (2 - a') ^ 2) + 2 * D2_nats a a') ∧
    R_JP a < R_coll a := by
  let G (x : ℝ) : ℝ :=
    -2 * h_nats a - Real.log x - a * Real.log ((1 - x) ^ 2 / (2 * x * (1 + x)))
  have hG_simp : ∀ x : ℝ, 0 < x → x < 1 →
      G x = -2 * h_nats a - (1 - a) * Real.log x - 2 * a * Real.log (1 - x) +
        a * Real.log 2 + a * Real.log (1 + x) := by
    intro x hx0 hx1
    have h1mx : 0 < 1 - x := by linarith
    have h1px : 0 < 1 + x := by linarith
    simp only [G]
    rw [Real.log_div (pow_ne_zero 2 h1mx.ne') (by positivity),
      Real.log_pow, Real.log_mul (by positivity) h1px.ne',
      Real.log_mul (by norm_num) hx0.ne']
    push_cast
    ring
  -- Step 1: Identify `a * log(1 + a'^2 / (2 - a')^2) + 2 * D2_nats a a'` with `G ((1 - a')^2)`
  have hF_eq_G : ∀ a' : ℝ, 0 < a' → a' < 1 →
      a * Real.log (1 + a' ^ 2 / (2 - a') ^ 2) + 2 * D2_nats a a' = G ((1 - a') ^ 2) := by
    intro a' ha'0 ha'1
    set x := (1 - a') ^ 2
    have h1ma' : 0 < 1 - a' := by linarith
    have h2ma' : 0 < 2 - a' := by linarith
    have hx0 : 0 < x := sq_pos_of_pos h1ma'
    have hx1 : x < 1 := by simp only [x]; nlinarith
    have h1mx : 1 - x = a' * (2 - a') := by simp only [x]; ring
    have h1px : 2 * (1 + x) = (2 - a') ^ 2 + a' ^ 2 := by simp only [x]; ring
    have hlog1 : Real.log (1 + a' ^ 2 / (2 - a') ^ 2) =
        Real.log 2 + Real.log (1 + x) - 2 * Real.log (2 - a') := by
      have harg : 1 + a' ^ 2 / (2 - a') ^ 2 = (2 * (1 + x)) / (2 - a') ^ 2 := by
        rw [h1px]; field_simp [h2ma'.ne']
      rw [harg, Real.log_div (by positivity) (pow_ne_zero 2 h2ma'.ne'),
        Real.log_mul (by norm_num) (by linarith), Real.log_pow]
      push_cast; ring
    have hlog1mx : Real.log (1 - x) = Real.log a' + Real.log (2 - a') := by
      rw [h1mx, Real.log_mul ha'0.ne' h2ma'.ne']
    have hlogx : Real.log x = 2 * Real.log (1 - a') := by
      simp only [x, Real.log_pow]; push_cast; ring
    rw [hG_simp x hx0 hx1, hlog1, hlog1mx, hlogx]
    unfold D2_nats h_nats
    have h1ma : 0 < 1 - a := by linarith
    rw [Real.log_div ha0.ne' ha'0.ne', Real.log_div h1ma.ne' h1ma'.ne']
    ring
  -- Step 2: Derivative of `G` on `(0, 1)`
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G ((x ^ 2 + 3 * a * x - (1 - a)) / (x * (1 - x) * (1 + x))) x := by
    intro x ⟨hx0, hx1⟩
    have h1mx : 0 < 1 - x := by linarith
    have h1px : 0 < 1 + x := by linarith
    let G2 (u : ℝ) : ℝ :=
      -2 * h_nats a - (1 - a) * Real.log u - 2 * a * Real.log (1 - u) +
        a * Real.log 2 + a * Real.log (1 + u)
    have h_ev : G =ᶠ[nhds x] G2 := by
      filter_upwards [Ioo_mem_nhds hx0 hx1] with u ⟨hu0, hu1⟩
      exact hG_simp u hu0 hu1
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
    have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have hd_1mx : HasDerivAt (fun u => Real.log (1 - u)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
    have hd_1px : HasDerivAt (fun u => Real.log (1 + u)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log h1px.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
    have hd_G2 :=
      ((((hasDerivAt_const x (-2 * h_nats a)).sub (hd_log.const_mul (1 - a))).sub
        (hd_1mx.const_mul (2 * a))).add (hasDerivAt_const x (a * Real.log 2))).add
        (hd_1px.const_mul a)
    convert hd_G2 using 1
    field_simp [hx0.ne', h1mx.ne', h1px.ne']
    ring
  have hcont : ContinuousOn G (Ioo 0 1) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨hxJP0, hxJP1, hxJP_root⟩ := x_JP_bounds ha0 ha1
  -- Step 3: `G` is strictly decreasing on `(0, x_JP a]` and strictly increasing on `[x_JP a, 1)`
  have hanti : StrictAntiOn G (Ioc 0 (x_JP a)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (x_JP a))
      (hcont.mono (fun x ⟨h0, h1⟩ => ⟨h0, lt_of_le_of_lt h1 hxJP1⟩)) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hx_mem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hxJP1⟩
    rw [(hderiv x hx_mem).deriv]
    have hden_pos : 0 < x * (1 - x) * (1 + x) := by
      have h1 : 0 < 1 - x := by linarith [hx_mem.2]
      have h2 : 0 < 1 + x := by linarith [hx_mem.1]
      exact mul_pos (mul_pos hx_mem.1 h1) h2
    refine div_neg_of_neg_of_pos ?_ hden_pos
    nlinarith [hx.1, hx.2, hxJP_root]
  have hmono : StrictMonoOn G (Ico (x_JP a) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (x_JP a) 1)
      (hcont.mono (fun x ⟨h0, h1⟩ => ⟨lt_of_lt_of_le hxJP0 h0, h1⟩)) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx_mem : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hxJP0 hx.1, hx.2⟩
    rw [(hderiv x hx_mem).deriv]
    have hden_pos : 0 < x * (1 - x) * (1 + x) := by
      have h1 : 0 < 1 - x := by linarith [hx_mem.2]
      have h2 : 0 < 1 + x := by linarith [hx_mem.1]
      exact mul_pos (mul_pos hx_mem.1 h1) h2
    refine div_pos ?_ hden_pos
    nlinarith [hx.1, hx.2, hxJP0, hxJP_root]
  have hG_min : ∀ x : ℝ, 0 < x → x < 1 → G (x_JP a) ≤ G x := by
    intro x hx0 hx1
    rcases lt_trichotomy x (x_JP a) with hlt | rfl | hgt
    · exact (hanti ⟨hx0, hlt.le⟩ ⟨hxJP0, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hmono ⟨le_rfl, hxJP1⟩ ⟨hgt.le, hx1⟩ hgt).le
  refine ⟨?_, ?_⟩
  · intro a' ha'0 ha'1
    rw [hF_eq_G a' ha'0 ha'1]
    have hx0 : 0 < (1 - a') ^ 2 := sq_pos_of_pos (by linarith)
    have hx1 : (1 - a') ^ 2 < 1 := by nlinarith
    exact hG_min ((1 - a') ^ 2) hx0 hx1
  · -- Strict inequality at `a' = a`: `(1 - a)^2 < x_JP a` since `p((1-a)^2) = -(1-a) a^3 < 0`
    have hD2_zero : D2_nats a a = 0 := by
      unfold D2_nats
      have h1ma : (1 - a : ℝ) ≠ 0 := by linarith
      rw [div_self ha0.ne', div_self h1ma, Real.log_one]
      ring
    have hRcoll_eq : R_coll a = G ((1 - a) ^ 2) := by
      have := hF_eq_G a ha0 ha1
      rw [hD2_zero, mul_zero, add_zero] at this
      exact this
    have hx0 : 0 < (1 - a) ^ 2 := sq_pos_of_pos (by linarith)
    have hlt_xJP : (1 - a) ^ 2 < x_JP a := by
      by_contra hge
      push Not at hge
      have hp_neg : ((1 - a) ^ 2) ^ 2 + 3 * a * (1 - a) ^ 2 - (1 - a) < 0 := by
        have hfac : ((1 - a) ^ 2) ^ 2 + 3 * a * (1 - a) ^ 2 - (1 - a) = -(1 - a) * a ^ 3 := by
          ring
        rw [hfac]
        have h1ma : 0 < 1 - a := by linarith
        nlinarith [pow_pos ha0 3]
      nlinarith [hxJP0, hxJP_root, hge]
    rw [hRcoll_eq]
    exact hanti ⟨hx0, hlt_xJP.le⟩ ⟨hxJP0, le_rfl⟩ hlt_xJP

/-! ### Part 5: Unconstrained Collision Markov Chain & End-to-End Sun Theorem 2(b) -/

/-- Two-sided geometric walk kernel `P(d, k) = (a / (2 - a)) * (1 - a)^|d - k|`. -/
noncomputable def symWalkKernel (a : ℝ) (d k : ℤ) : ℝ :=
  (a / (2 - a)) * (1 - a) ^ (d - k).natAbs

/-- Forward collision transfer step `(B P v)(d)`. -/
noncomputable def freeStep (I2 a : ℝ) (v : ℤ → ℝ) (d : ℤ) : ℝ :=
  (if d = 0 then 1 + I2 else (1 : ℝ)) * ∑' k : ℤ, symWalkKernel a d k * v k

/-- `j`-step unconstrained collision weight vector `T^j δ₀` on `ℤ`. -/
noncomputable def freeState (I2 a : ℝ) : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | j + 1, d => freeStep I2 a (freeState I2 a j) d

private lemma symWalkKernel_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d k : ℤ) :
    0 ≤ symWalkKernel a d k := by
  unfold symWalkKernel
  have h1 : 0 < 2 - a := by linarith
  have h2 : 0 ≤ 1 - a := by linarith
  positivity

private lemma symWalkKernel_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d k : ℤ) :
    symWalkKernel a d k ≤ 1 := by
  unfold symWalkKernel
  have h1 : a / (2 - a) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h2 : (1 - a) ^ (d - k).natAbs ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  nlinarith [pow_nonneg (show 0 ≤ 1 - a by linarith) (d - k).natAbs]

private lemma tsum_symWalkKernel_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℤ) :
    Summable (fun d : ℤ => symWalkKernel a d k) ∧
      ∑' d : ℤ, symWalkKernel a d k = 1 := by
  let ρ := 1 - a
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  let e : ℤ ≃ ℤ := Equiv.addRight k
  have hshift : ∀ z : ℤ, symWalkKernel a (e z) k = (a / (2 - a)) * ρ ^ z.natAbs := by
    intro z
    simp [symWalkKernel, e, ρ]
  have hpos : Summable (fun n : ℕ => (a / (2 - a)) * ρ ^ ((n : ℤ)).natAbs) := by
    simp_rw [Int.natAbs_natCast]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hneg : Summable (fun n : ℕ => (a / (2 - a)) * ρ ^ (-((n + 1 : ℕ) : ℤ)).natAbs) := by
    have heq : ∀ n : ℕ, (a / (2 - a)) * ρ ^ (-((n + 1 : ℕ) : ℤ)).natAbs =
        ((a / (2 - a)) * ρ) * ρ ^ n := fun n => by
      have : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [this, pow_succ]; ring
    simp_rw [heq]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  obtain ⟨hs_base, hval_base⟩ :=
    tsum_int_split (fun d : ℤ => (a / (2 - a)) * ρ ^ d.natAbs) hpos hneg
  have hs : Summable (fun d : ℤ => symWalkKernel a d k) := by
    rw [← Equiv.summable_iff e]
    simpa only [Function.comp_def, hshift] using hs_base
  refine ⟨hs, ?_⟩
  rw [← Equiv.tsum_eq e]
  simp_rw [hshift]
  rw [hval_base]
  have hv1 : (∑' n : ℕ, (a / (2 - a)) * ρ ^ ((n : ℤ)).natAbs) = (a / (2 - a)) * (1 - ρ)⁻¹ := by
    simp_rw [Int.natAbs_natCast]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
  have hv2 : (∑' n : ℕ, (a / (2 - a)) * ρ ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
      ((a / (2 - a)) * ρ) * (1 - ρ)⁻¹ := by
    have heq : ∀ n : ℕ, (a / (2 - a)) * ρ ^ (-((n + 1 : ℕ) : ℤ)).natAbs =
        ((a / (2 - a)) * ρ) * ρ ^ n := fun n => by
      have : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [this, pow_succ]; ring
    simp_rw [heq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
  rw [hv1, hv2]
  simp only [ρ]
  have h2a_ne : (2 - a : ℝ) ≠ 0 := by linarith
  field_simp [ha0.ne', h2a_ne]
  ring

private lemma sum_gap_pair_le_symWalkKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℤ) (N : ℕ) :
    (∑ g₁ ∈ Finset.range N, ∑ g₂ ∈ Finset.range N,
      if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * (1 - a) ^ g₁) * (a * (1 - a) ^ g₂) else 0) ≤
    symWalkKernel a δ 0 := by
  let ρ := 1 - a
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by nlinarith
  have hgeom_sum : Summable (fun n : ℕ => (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ n) :=
    (summable_geometric_of_lt_one hρ2_0 hρ2_1).mul_left _
  have hgeom_val : ∑' n : ℕ, (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ n = symWalkKernel a δ 0 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ2_0 hρ2_1]
    unfold symWalkKernel
    simp only [sub_zero, ρ]
    have h2a_ne : (2 - a : ℝ) ≠ 0 := by linarith
    have h1ρ2_ne : 1 - (1 - a) ^ 2 ≠ 0 := by nlinarith
    field_simp [h2a_ne, h1ρ2_ne]
    ring
  by_cases hδ : 0 ≤ δ
  · rw [Finset.sum_comm]
    have hinner : ∀ g₂ ∈ Finset.range N,
        (∑ g₁ ∈ Finset.range N,
          if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) ≤
        (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ := by
      intro g₂ _
      have hrew : ∀ g₁ ∈ Finset.range N,
          (if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) =
          if g₁ = g₂ + δ.natAbs then (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ else 0 := by
        intro g₁ _
        have hiff : ((g₁ : ℤ) - (g₂ : ℤ) = δ) ↔ g₁ = g₂ + δ.natAbs := by omega
        by_cases h : g₁ = g₂ + δ.natAbs
        · have h' := hiff.mpr h
          rw [show (if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) =
              (a * ρ ^ g₁) * (a * ρ ^ g₂) by simp [h'],
            show (if g₁ = g₂ + δ.natAbs then (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ else 0) =
              (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ by simp [h]]
          rw [h, pow_add, ← pow_mul]
          ring
        · have h' : ¬ ((g₁ : ℤ) - (g₂ : ℤ) = δ) := fun h1 => h (hiff.mp h1)
          simp only [h, h', ite_false]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    calc (∑ g₂ ∈ Finset.range N, ∑ g₁ ∈ Finset.range N,
            if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0)
        ≤ ∑ g₂ ∈ Finset.range N, (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ :=
          Finset.sum_le_sum hinner
      _ ≤ ∑' g₂ : ℕ, (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₂ :=
          hgeom_sum.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
      _ = symWalkKernel a δ 0 := hgeom_val
  · push Not at hδ
    have hinner : ∀ g₁ ∈ Finset.range N,
        (∑ g₂ ∈ Finset.range N,
          if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) ≤
        (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ := by
      intro g₁ _
      have hrew : ∀ g₂ ∈ Finset.range N,
          (if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) =
          if g₂ = g₁ + δ.natAbs then (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ else 0 := by
        intro g₂ _
        have hiff : ((g₁ : ℤ) - (g₂ : ℤ) = δ) ↔ g₂ = g₁ + δ.natAbs := by omega
        by_cases h : g₂ = g₁ + δ.natAbs
        · have h' := hiff.mpr h
          rw [show (if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0) =
              (a * ρ ^ g₁) * (a * ρ ^ g₂) by simp [h'],
            show (if g₂ = g₁ + δ.natAbs then (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ else 0) =
              (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ by simp [h]]
          rw [h, pow_add, ← pow_mul]
          ring
        · have h' : ¬ ((g₁ : ℤ) - (g₂ : ℤ) = δ) := fun h1 => h (hiff.mp h1)
          simp only [h, h', ite_false]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    calc (∑ g₁ ∈ Finset.range N, ∑ g₂ ∈ Finset.range N,
            if (g₁ : ℤ) - (g₂ : ℤ) = δ then (a * ρ ^ g₁) * (a * ρ ^ g₂) else 0)
        ≤ ∑ g₁ ∈ Finset.range N, (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ :=
          Finset.sum_le_sum hinner
      _ ≤ ∑' g₁ : ℕ, (a ^ 2 * ρ ^ δ.natAbs) * (ρ ^ 2) ^ g₁ :=
          hgeom_sum.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
      _ = symWalkKernel a δ 0 := hgeom_val

/-- Nonnegativity, summability, exact eigenfunction pairing `∑' d, freeState j d * r^|d| = Λ^j`,
and total mass bound `∑' d, freeState m d ≤ (1 + m) * Λ^m`. -/
private lemma freeState_properties {I2 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    ∀ j : ℕ,
      (∀ d : ℤ, 0 ≤ freeState I2 a j d) ∧
      Summable (freeState I2 a j) ∧
      ∑' d : ℤ, freeState I2 a j d * (eigRoot I2 a) ^ d.natAbs = (eigVal I2 a) ^ j ∧
      ∑' d : ℤ, freeState I2 a j d ≤ (1 + (j : ℝ)) * (eigVal I2 a) ^ j := by
  let r := eigRoot I2 a
  let Λ := eigVal I2 a
  obtain ⟨⟨hρ_lt_r, hr_lt_one⟩, _, _⟩ := eigRoot_unique_in_Ioo I2 a ha0 ha1 hI
  have hr0 : 0 < r := lt_trans (by linarith) hρ_lt_r
  have hΛ_gt1 : 1 < Λ := eigVal_gt_one ha0 ha1 hI
  have hΛ_pos : 0 < Λ := by linarith
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d; unfold freeState; split_ifs <;> norm_num
    · exact summable_of_ne_finset_zero (s := {0}) fun d hd => by
        have hne : d ≠ 0 := by simpa using hd
        simp [freeState, hne]
    · have hrew : ∀ d : ℤ, freeState I2 a 0 d * (eigRoot I2 a) ^ d.natAbs =
          if d = 0 then (1 : ℝ) else 0 := by
        intro d; by_cases hd : d = 0 <;> simp [freeState, hd]
      simp_rw [hrew]
      rw [tsum_ite_eq (0 : ℤ) (fun _ => (1 : ℝ)), pow_zero]
    · have hval : ∑' d : ℤ, freeState I2 a 0 d = 1 := by
        unfold freeState; exact tsum_ite_eq (0 : ℤ) (fun _ => (1 : ℝ))
      rw [hval]; norm_num
  | succ j ih =>
    rcases ih with ⟨hnn, hsum, heig, hmass⟩
    -- Nonnegativity of `freeState (j + 1)`
    have hprod_sum : ∀ d : ℤ, Summable (fun k : ℤ => symWalkKernel a d k * freeState I2 a j k) := by
      intro d
      exact hsum.of_nonneg_of_le
        (fun k => mul_nonneg (symWalkKernel_nonneg ha0 ha1 d k) (hnn k))
        (fun k => by
          calc symWalkKernel a d k * freeState I2 a j k
              ≤ 1 * freeState I2 a j k :=
                mul_le_mul_of_nonneg_right (symWalkKernel_le_one ha0 ha1 d k) (hnn k)
            _ = freeState I2 a j k := one_mul _)
    have hnn_succ : ∀ d : ℤ, 0 ≤ freeState I2 a (j + 1) d := by
      intro d
      unfold freeState freeStep
      refine mul_nonneg (by split_ifs <;> linarith) ?_
      exact tsum_nonneg fun k => mul_nonneg (symWalkKernel_nonneg ha0 ha1 d k) (hnn k)
    -- Double-sum summability of `(d, k) ↦ symWalkKernel a d k * freeState j k`
    have hprod_prod_sum :
        Summable (fun dk : ℤ × ℤ => symWalkKernel a dk.1 dk.2 * freeState I2 a j dk.2) := by
      -- Use `Prod.swap` so `k` is outer and `d` is inner
      have hswap : Summable (fun kd : ℤ × ℤ => symWalkKernel a kd.2 kd.1 * freeState I2 a j kd.1) := by
        rw [summable_prod_of_nonneg (fun kd => mul_nonneg (symWalkKernel_nonneg ha0 ha1 kd.2 kd.1)
          (hnn kd.1))]
        refine ⟨fun k => Summable.mul_right (freeState I2 a j k) (tsum_symWalkKernel_eq_one ha0 ha1 k).1, ?_⟩
        have heq : ∀ k : ℤ, (∑' d : ℤ, symWalkKernel a d k * freeState I2 a j k) =
            freeState I2 a j k := fun k => by
          rw [tsum_mul_right, (tsum_symWalkKernel_eq_one ha0 ha1 k).2, one_mul]
        simp_rw [heq]
        exact hsum
      exact (Equiv.summable_iff (Equiv.prodComm ℤ ℤ)).mp hswap
    have hwalk_sum : Summable (fun d : ℤ => ∑' k : ℤ, symWalkKernel a d k * freeState I2 a j k) :=
      (summable_prod_of_nonneg (fun dk : ℤ × ℤ =>
        mul_nonneg (symWalkKernel_nonneg ha0 ha1 dk.1 dk.2) (hnn dk.2))).mp hprod_prod_sum |>.2
    have hwalk_tsum : (∑' d : ℤ, ∑' k : ℤ, symWalkKernel a d k * freeState I2 a j k) =
        ∑' k : ℤ, freeState I2 a j k := by
      rw [← Summable.tsum_comm (f := fun d k : ℤ => symWalkKernel a d k * freeState I2 a j k)
        hprod_prod_sum]
      refine tsum_congr fun k => ?_
      rw [tsum_mul_right, (tsum_symWalkKernel_eq_one ha0 ha1 k).2, one_mul]
    -- Split `freeState (j + 1) d = walk(d) + (if d = 0 then I2 * walk(0) else 0)`
    let walk (d : ℤ) : ℝ := ∑' k : ℤ, symWalkKernel a d k * freeState I2 a j k
    have hsplit_succ : ∀ d : ℤ,
        freeState I2 a (j + 1) d = walk d + if d = 0 then I2 * walk 0 else 0 := by
      intro d
      unfold freeState freeStep
      change (if d = 0 then 1 + I2 else (1 : ℝ)) * walk d = _
      by_cases hd : d = 0
      · subst hd; simp only [↓reduceIte]; ring
      · simp only [hd, ite_false, one_mul, add_zero]
    have hspike_sum : Summable (fun d : ℤ => if d = 0 then I2 * walk 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun d hd => by
        have hne : d ≠ 0 := by simpa using hd
        simp [hne]
    have hsum_succ : Summable (freeState I2 a (j + 1)) :=
      (hwalk_sum.add hspike_sum).congr fun d => (hsplit_succ d).symm
    -- Eigenfunction pairing `∑' d, freeState (j + 1) d * r^|d| = Λ^(j + 1)`
    have hdouble_eig_sum :
        Summable (fun dk : ℤ × ℤ =>
          (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a dk.1 dk.2 *
            r ^ dk.1.natAbs * freeState I2 a j dk.2) := by
      have hdom : Summable (fun dk : ℤ × ℤ =>
          (1 + I2) * (symWalkKernel a dk.1 dk.2 * freeState I2 a j dk.2)) :=
        Summable.mul_left (1 + I2) hprod_prod_sum
      refine Summable.of_nonneg_of_le (fun dk => ?_) (fun dk => ?_) hdom
      · have h4 : 0 ≤ (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) := by split_ifs <;> linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg h4 (symWalkKernel_nonneg ha0 ha1 dk.1 dk.2))
          (pow_nonneg hr0.le dk.1.natAbs)) (hnn dk.2)
      · have h1 : (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) ≤ 1 + I2 := by split_ifs <;> linarith
        have h2 : r ^ dk.1.natAbs ≤ 1 := pow_le_one₀ hr0.le hr_lt_one.le
        have h3 : 0 ≤ symWalkKernel a dk.1 dk.2 * freeState I2 a j dk.2 :=
          mul_nonneg (symWalkKernel_nonneg ha0 ha1 dk.1 dk.2) (hnn dk.2)
        have hprod12 : (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) * r ^ dk.1.natAbs ≤ 1 + I2 := by
          calc (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) * r ^ dk.1.natAbs
              ≤ (1 + I2) * 1 := mul_le_mul h1 h2 (pow_nonneg hr0.le _) (by linarith)
            _ = 1 + I2 := mul_one _
        calc (if dk.1 = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a dk.1 dk.2 *
              r ^ dk.1.natAbs * freeState I2 a j dk.2
            = ((if dk.1 = 0 then 1 + I2 else (1 : ℝ)) * r ^ dk.1.natAbs) *
                (symWalkKernel a dk.1 dk.2 * freeState I2 a j dk.2) := by ring
          _ ≤ (1 + I2) * (symWalkKernel a dk.1 dk.2 * freeState I2 a j dk.2) :=
              mul_le_mul_of_nonneg_right hprod12 h3
    have heig_succ : ∑' d : ℤ, freeState I2 a (j + 1) d * r ^ d.natAbs = Λ ^ (j + 1) := by
      have hrew_d : ∀ d : ℤ,
          freeState I2 a (j + 1) d * r ^ d.natAbs =
          ∑' k : ℤ, (if d = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a d k *
            r ^ d.natAbs * freeState I2 a j k := by
        intro d
        change (if d = 0 then 1 + I2 else (1 : ℝ)) *
          (∑' k : ℤ, symWalkKernel a d k * freeState I2 a j k) * r ^ d.natAbs = _
        rw [← tsum_mul_left, ← tsum_mul_right]
        refine tsum_congr fun k => by ring
      simp_rw [hrew_d]
      rw [← Summable.tsum_comm
        (f := fun d k : ℤ => (if d = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a d k *
          r ^ d.natAbs * freeState I2 a j k) hdouble_eig_sum]
      have hinner_k : ∀ k : ℤ,
          (∑' d : ℤ, (if d = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a d k *
            r ^ d.natAbs * freeState I2 a j k) =
          Λ * (freeState I2 a j k * r ^ k.natAbs) := by
        intro k
        rw [tsum_mul_right]
        have hcomm : (∑' d : ℤ, (if d = 0 then 1 + I2 else (1 : ℝ)) * symWalkKernel a d k *
            r ^ d.natAbs) =
            ∑' d : ℤ, (a / (2 - a)) * (1 - a) ^ (d - k).natAbs *
              (if d = 0 then 1 + I2 else (1 : ℝ)) * (eigRoot I2 a) ^ d.natAbs :=
          tsum_congr fun d => by unfold symWalkKernel; dsimp only [r]; ring
        rw [hcomm, discrete_eigenfunction_general I2 a ha0 ha1 hI k]
        dsimp only [r, Λ]; ring
      simp_rw [hinner_k]
      rw [tsum_mul_left]
      change Λ * (∑' k : ℤ, freeState I2 a j k * (eigRoot I2 a) ^ k.natAbs) = Λ ^ (j + 1)
      rw [heig]
      dsimp only [Λ]
      rw [pow_succ']
    -- Bound `freeState (j + 1) 0 ≤ Λ^(j + 1)` and telescope total mass
    have h0_le : freeState I2 a (j + 1) 0 ≤ Λ ^ (j + 1) := by
      have hs_eig : Summable (fun d : ℤ => freeState I2 a (j + 1) d * r ^ d.natAbs) :=
        hsum_succ.of_nonneg_of_le
          (fun d => mul_nonneg (hnn_succ d) (pow_nonneg hr0.le d.natAbs))
          (fun d => by
            calc freeState I2 a (j + 1) d * r ^ d.natAbs
                ≤ freeState I2 a (j + 1) d * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr_lt_one.le) (hnn_succ d)
              _ = freeState I2 a (j + 1) d := mul_one _)
      calc freeState I2 a (j + 1) 0
          = freeState I2 a (j + 1) 0 * r ^ (0 : ℤ).natAbs := by simp
        _ ≤ ∑' d : ℤ, freeState I2 a (j + 1) d * r ^ d.natAbs :=
            hs_eig.le_tsum 0 (fun d _ => mul_nonneg (hnn_succ d) (pow_nonneg hr0.le d.natAbs))
        _ = Λ ^ (j + 1) := heig_succ
    have hI2_walk0 : I2 * walk 0 ≤ Λ ^ (j + 1) := by
      have hw0 : freeState I2 a (j + 1) 0 = (1 + I2) * walk 0 := by
        unfold freeState freeStep; simp [walk]
      have hw0_nn : 0 ≤ walk 0 :=
        tsum_nonneg fun k => mul_nonneg (symWalkKernel_nonneg ha0 ha1 0 k) (hnn k)
      nlinarith
    have hmass_succ : ∑' d : ℤ, freeState I2 a (j + 1) d ≤ (1 + ((j + 1 : ℕ) : ℝ)) * Λ ^ (j + 1) := by
      have htsum_split : ∑' d : ℤ, freeState I2 a (j + 1) d =
          (∑' k : ℤ, freeState I2 a j k) + I2 * walk 0 := by
        have h1 : (∑' d : ℤ, freeState I2 a (j + 1) d) =
            (∑' d : ℤ, walk d) + ∑' d : ℤ, if d = 0 then I2 * walk 0 else 0 := by
          simp_rw [hsplit_succ]
          exact hwalk_sum.tsum_add hspike_sum
        rw [h1, hwalk_tsum, tsum_ite_eq]
      rw [htsum_split]
      have hpow_le : Λ ^ j ≤ Λ ^ (j + 1) := by
        rw [pow_succ]; nlinarith [pow_pos hΛ_pos j]
      have hcast : (1 + ((j + 1 : ℕ) : ℝ)) = (1 + (j : ℝ)) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨hnn_succ, hsum_succ, heig_succ, hmass_succ⟩

/-- Last coordinate difference `(t_{m-1} - t'_{m-1}) : ℤ` (or `0` when `m = 0`). -/
private def lastDiff {M : ℕ} : ∀ {m : ℕ}, (Fin m → Fin M) → (Fin m → Fin M) → ℤ
  | 0, _, _ => 0
  | k + 1, t, t' =>
      ((t ⟨k, Nat.lt_succ_self k⟩).val : ℤ) - ((t' ⟨k, Nat.lt_succ_self k⟩).val : ℤ)

/-- Truncated collision sum grouped by the last coordinate difference `d : ℤ`. -/
private noncomputable def truncCollAt (M m : ℕ) (I2 a : ℝ) (d : ℤ) : ℝ :=
  ∑ t : Fin m → Fin M, ∑ t' : Fin m → Fin M,
    if lastDiff t t' = d then
      truncMaskUnnorm M m a t * truncMaskUnnorm M m a t' *
        (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = t' j)).card
    else 0

private lemma truncCollAt_le_freeState {M : ℕ} {I2 a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    ∀ (m : ℕ) (d : ℤ), truncCollAt M m I2 a d ≤ freeState I2 a m d := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  intro m
  induction m with
  | zero =>
    intro d
    unfold truncCollAt freeState
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have ht : StrictMono (default : Fin 0 → Fin M) := fun i => Fin.elim0 i
    have hun : truncMaskUnnorm M 0 a (default : Fin 0 → Fin M) = 1 := by
      classical
      unfold truncMaskUnnorm
      simp [ht]
    simp only [lastDiff, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, pow_zero,
      mul_one, hun]
    by_cases hd : d = 0
    · subst hd; simp
    · have hne : (0 : ℤ) ≠ d := Ne.symm hd
      simp [hd, hne]
  | succ m ih =>
    intro d
    -- Split `t, t' : Fin (m + 1) → Fin M` into `(init, last)` via `Fin.snoc`
    let eT : (Fin m → Fin M) × Fin M ≃ (Fin (m + 1) → Fin M) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun t => (Fin.init t, t (Fin.last m))
        left_inv := fun ⟨ti, x⟩ => by
          ext i
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun t => by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last]
          · intro i; simp [Fin.init, Fin.snoc_castSucc] }
    have hsnoc_unnorm : ∀ (ti : Fin m → Fin M) (x : Fin M),
        truncMaskUnnorm M (m + 1) a (Fin.snoc ti x) =
          if StrictMono (Fin.snoc ti x) then
            truncMaskUnnorm M m a ti * (a * (1 - a) ^ maskGap (Fin.snoc ti x) (Fin.last m))
          else 0 := by
      classical
      intro ti x
      unfold truncMaskUnnorm
      by_cases hs : StrictMono (Fin.snoc ti x)
      · have hti : StrictMono ti := fun i j hij => by
          simpa [Fin.snoc_castSucc] using hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
        simp only [hs, hti, ↓reduceIte, Fin.prod_univ_castSucc]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hgap : maskGap (Fin.snoc ti x) j.castSucc = maskGap ti j := by
          unfold maskGap
          by_cases hj0 : j.val = 0
          · simp [hj0, Fin.snoc_castSucc]
          · have hprev : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) =
                (⟨j.val - 1, by omega⟩ : Fin m).castSucc := rfl
            simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.snoc_castSucc, hprev]
        rw [hgap]
      · simp [hs]
    have hsnoc_diff : ∀ (ti ti' : Fin m → Fin M) (x x' : Fin M),
        StrictMono (Fin.snoc ti x) → StrictMono (Fin.snoc ti' x') →
        ((x.val : ℤ) - (x'.val : ℤ)) - lastDiff ti ti' =
          (maskGap (Fin.snoc ti x) (Fin.last m) : ℤ) -
            (maskGap (Fin.snoc ti' x') (Fin.last m) : ℤ) := by
      intro ti ti' x x' hs hs'
      cases m with
      | zero =>
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        simp only [lastDiff, maskGap, Fin.val_last, ↓reduceDIte, Fin.snoc_last]
        omega
      | succ k =>
        have hlt1 : (ti ⟨k, Nat.lt_succ_self k⟩).val < x.val := by
          have h := hs (show ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc : Fin (k + 2)) <
            Fin.last (k + 1) from Fin.castSucc_lt_last _)
          rw [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact h
        have hlt2 : (ti' ⟨k, Nat.lt_succ_self k⟩).val < x'.val := by
          have h := hs' (show ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc : Fin (k + 2)) <
            Fin.last (k + 1) from Fin.castSucc_lt_last _)
          rw [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact h
        have hg1 : maskGap (Fin.snoc ti x) (Fin.last (k + 1)) =
            x.val - (ti ⟨k, Nat.lt_succ_self k⟩).val - 1 := by
          unfold maskGap
          simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Fin.snoc_last]
          have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)) =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
        have hg2 : maskGap (Fin.snoc ti' x') (Fin.last (k + 1)) =
            x'.val - (ti' ⟨k, Nat.lt_succ_self k⟩).val - 1 := by
          unfold maskGap
          simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Fin.snoc_last]
          have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)) =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
        rw [hg1, hg2]
        simp only [lastDiff]
        omega
    -- Rewrite `truncCollAt M (m + 1) I2 a d` by splitting via `eT` and grouping by `k = lastDiff ti ti'`
    unfold truncCollAt
    rw [← Equiv.sum_comp eT, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eT, Fintype.sum_prod_type]
    -- Swap inner `x` and `ti'` so `(ti, ti')` are outside and `(x, x')` are inside
    have hswap_sums :
        (∑ ti : Fin m → Fin M, ∑ x : Fin M, ∑ ti' : Fin m → Fin M, ∑ x' : Fin M,
          if lastDiff (eT (ti, x)) (eT (ti', x')) = d then
            truncMaskUnnorm M (m + 1) a (eT (ti, x)) *
              truncMaskUnnorm M (m + 1) a (eT (ti', x')) *
              (1 + I2) ^ (Finset.univ.filter (fun j : Fin (m + 1) =>
                eT (ti, x) j = eT (ti', x') j)).card
          else 0) =
        ∑ ti : Fin m → Fin M, ∑ ti' : Fin m → Fin M,
          (if d = 0 then 1 + I2 else (1 : ℝ)) *
            (truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
              (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card) *
            (∑ x : Fin M, ∑ x' : Fin M,
              if StrictMono (Fin.snoc ti x) ∧ StrictMono (Fin.snoc ti' x') ∧
                  (x.val : ℤ) - (x'.val : ℤ) = d then
                (a * (1 - a) ^ maskGap (Fin.snoc ti x) (Fin.last m)) *
                  (a * (1 - a) ^ maskGap (Fin.snoc ti' x') (Fin.last m))
              else 0) := by
      refine Finset.sum_congr rfl fun ti _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ti' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have hld : lastDiff (eT (ti, x)) (eT (ti', x')) = (x.val : ℤ) - (x'.val : ℤ) := by
        simp only [eT, Equiv.coe_fn_mk, lastDiff]
        have hl : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hl, Fin.snoc_last, Fin.snoc_last]
      have hcard :
          (Finset.univ.filter (fun j : Fin (m + 1) => eT (ti, x) j = eT (ti', x') j)).card =
          (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card + if x = x' then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [eT, Fin.snoc_castSucc, Fin.snoc_last]
      change (if lastDiff (eT (ti, x)) (eT (ti', x')) = d then
          truncMaskUnnorm M (m + 1) a (Fin.snoc ti x) *
            truncMaskUnnorm M (m + 1) a (Fin.snoc ti' x') *
            (1 + I2) ^ (Finset.univ.filter (fun j : Fin (m + 1) =>
              eT (ti, x) j = eT (ti', x') j)).card
        else 0) = _
      rw [hld, hcard, hsnoc_unnorm, hsnoc_unnorm]
      by_cases hcond : StrictMono (Fin.snoc ti x) ∧ StrictMono (Fin.snoc ti' x') ∧
          (x.val : ℤ) - (x'.val : ℤ) = d
      · rcases hcond with ⟨hs1, hs2, hxd⟩
        have hxx : (x = x') ↔ d = 0 := by
          constructor
          · intro h; subst h; omega
          · intro h; exact Fin.ext (by omega)
        simp only [hs1, hs2, hxd, and_self, ↓reduceIte]
        by_cases hd0 : d = 0
        · have hx_eq : x = x' := hxx.mpr hd0
          simp only [hd0, hx_eq, ↓reduceIte, pow_succ]
          ring
        · have hx_ne : x ≠ x' := fun h => hd0 (hxx.mp h)
          simp only [hd0, hx_ne, ite_false, add_zero]
          ring
      · simp only [hcond, ite_false, mul_zero]
        by_cases hxd : (x.val : ℤ) - (x'.val : ℤ) = d
        · by_cases hs1 : StrictMono (Fin.snoc ti x)
          · have hs2 : ¬ StrictMono (Fin.snoc ti' x') := fun h2 => hcond ⟨hs1, h2, hxd⟩
            simp [hxd, hs1, hs2]
          · simp [hxd, hs1]
        · simp [hxd]
    rw [hswap_sums]
    -- Bound the inner `(x, x')` sum by `symWalkKernel a d (lastDiff ti ti')`
    have hinner_le : ∀ ti ti' : Fin m → Fin M,
        (∑ x : Fin M, ∑ x' : Fin M,
          if StrictMono (Fin.snoc ti x) ∧ StrictMono (Fin.snoc ti' x') ∧
              (x.val : ℤ) - (x'.val : ℤ) = d then
            (a * (1 - a) ^ maskGap (Fin.snoc ti x) (Fin.last m)) *
              (a * (1 - a) ^ maskGap (Fin.snoc ti' x') (Fin.last m))
          else 0) ≤
        symWalkKernel a d (lastDiff ti ti') := by
      intro ti ti'
      let δ : ℤ := d - lastDiff ti ti'
      have hsym : symWalkKernel a d (lastDiff ti ti') = symWalkKernel a δ 0 := by
        simp [symWalkKernel, δ]
      rw [hsym]
      refine le_trans ?_ (sum_gap_pair_le_symWalkKernel ha0 ha1 δ M)
      -- Injection `(x, x') ↦ (maskGap (snoc ti x) last, maskGap (snoc ti' x') last)` into `(range M)²`
      let g (u : Fin m → Fin M) (x : Fin M) : ℕ := maskGap (Fin.snoc u x) (Fin.last m)
      have hg_lt : ∀ (u : Fin m → Fin M) (x : Fin M), g u x < M := by
        intro u x
        simp only [g, maskGap, Fin.val_last, Fin.snoc_last]
        split_ifs
        · exact x.isLt
        · exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)
      have hg_inj : ∀ (u : Fin m → Fin M) (x₁ x₂ : Fin M),
          StrictMono (Fin.snoc u x₁) → StrictMono (Fin.snoc u x₂) →
          g u x₁ = g u x₂ → x₁ = x₂ := by
        intro u x₁ x₂ hs1 hs2 heq
        cases m with
        | zero =>
          simp only [g, maskGap, Fin.val_last, ↓reduceDIte, Fin.snoc_last] at heq
          exact Fin.ext heq
        | succ k =>
          have hlt1 : (u ⟨k, Nat.lt_succ_self k⟩).val < x₁.val := by
            have h := hs1 (show ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc : Fin (k + 2)) <
              Fin.last (k + 1) from Fin.castSucc_lt_last _)
            rw [Fin.snoc_castSucc, Fin.snoc_last] at h
            exact h
          have hlt2 : (u ⟨k, Nat.lt_succ_self k⟩).val < x₂.val := by
            have h := hs2 (show ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc : Fin (k + 2)) <
              Fin.last (k + 1) from Fin.castSucc_lt_last _)
            rw [Fin.snoc_castSucc, Fin.snoc_last] at h
            exact h
          have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)) =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          simp only [g, maskGap, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Fin.snoc_last,
            hidx, Fin.snoc_castSucc] at heq
          exact Fin.ext (by omega)
      -- Rewrite both sides as sums over `Finset` products and use `Finset.sum_le_sum_of_subset`
      rw [← Fintype.sum_prod_type', ← Finset.sum_product']
      let S : Finset (Fin M × Fin M) :=
        Finset.univ.filter fun p =>
          StrictMono (Fin.snoc ti p.1) ∧ StrictMono (Fin.snoc ti' p.2) ∧
            (p.1.val : ℤ) - (p.2.val : ℤ) = d
      have hLHS :
          (∑ p : Fin M × Fin M,
            if StrictMono (Fin.snoc ti p.1) ∧ StrictMono (Fin.snoc ti' p.2) ∧
                (p.1.val : ℤ) - (p.2.val : ℤ) = d then
              (a * (1 - a) ^ g ti p.1) * (a * (1 - a) ^ g ti' p.2)
            else 0) =
          ∑ p ∈ S, (a * (1 - a) ^ g ti p.1) * (a * (1 - a) ^ g ti' p.2) := by
        rw [Finset.sum_filter]
      rw [hLHS]
      let φ : Fin M × Fin M → ℕ × ℕ := fun p => (g ti p.1, g ti' p.2)
      have hφ_inj : Set.InjOn φ S := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hs1, hs1', _⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, hs2, hs2', _⟩
        rcases Prod.mk.inj heq with ⟨he1, he2⟩
        exact Prod.ext (hg_inj ti p₁.1 p₂.1 hs1 hs2 he1) (hg_inj ti' p₁.2 p₂.2 hs1' hs2' he2)
      have hφ_sub : S.image φ ⊆ Finset.range M ×ˢ Finset.range M := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hg_lt ti p.1),
          Finset.mem_range.mpr (hg_lt ti' p.2)⟩
      have hLHS_img :
          (∑ p ∈ S, (a * (1 - a) ^ g ti p.1) * (a * (1 - a) ^ g ti' p.2)) =
          ∑ q ∈ S.image φ,
            if (q.1 : ℤ) - (q.2 : ℤ) = δ then
              (a * (1 - a) ^ q.1) * (a * (1 - a) ^ q.2)
            else 0 := by
        rw [Finset.sum_image hφ_inj]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨_, hs1, hs2, hxd⟩
        have hdiff := hsnoc_diff ti ti' p.1 p.2 hs1 hs2
        have hδ_eq : ((φ p).1 : ℤ) - ((φ p).2 : ℤ) = δ := by
          simp only [φ, g, δ]; linarith
        simp only [hδ_eq, ↓reduceIte, φ]
      rw [hLHS_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun q _ _ => by
        split_ifs
        · have : 0 ≤ 1 - a := by linarith
          positivity
        · exact le_rfl
    -- Group `(ti, ti')` by `k = lastDiff ti ti' ∈ Finset.Icc (-M) M` and apply IH
    have hcoeff_nn : ∀ ti ti' : Fin m → Fin M,
        0 ≤ (if d = 0 then 1 + I2 else (1 : ℝ)) *
          (truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
            (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card) := fun ti ti' => by
      have h1 : 0 ≤ (if d = 0 then 1 + I2 else (1 : ℝ)) := by split_ifs <;> linarith
      have h2 := truncMaskUnnorm_nonneg ha ti
      have h3 := truncMaskUnnorm_nonneg ha ti'
      have h4 : 0 ≤ (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card := by
        positivity
      positivity
    have hstep1 :
        (∑ ti : Fin m → Fin M, ∑ ti' : Fin m → Fin M,
          (if d = 0 then 1 + I2 else (1 : ℝ)) *
            (truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
              (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card) *
            (∑ x : Fin M, ∑ x' : Fin M,
              if StrictMono (Fin.snoc ti x) ∧ StrictMono (Fin.snoc ti' x') ∧
                  (x.val : ℤ) - (x'.val : ℤ) = d then
                (a * (1 - a) ^ maskGap (Fin.snoc ti x) (Fin.last m)) *
                  (a * (1 - a) ^ maskGap (Fin.snoc ti' x') (Fin.last m))
              else 0)) ≤
        (if d = 0 then 1 + I2 else (1 : ℝ)) *
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            symWalkKernel a d k * truncCollAt M m I2 a k := by
      have hbound1 := Finset.sum_le_sum (s := Finset.univ) fun ti _ =>
        Finset.sum_le_sum (s := Finset.univ) fun ti' _ =>
          mul_le_mul_of_nonneg_left (hinner_le ti ti') (hcoeff_nn ti ti')
      refine le_trans hbound1 ?_
      have hmem_Icc : ∀ ti ti' : Fin m → Fin M, lastDiff ti ti' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        intro ti ti'
        rw [Finset.mem_Icc]
        cases m with
        | zero => simp [lastDiff]
        | succ k =>
          simp only [lastDiff]
          have h1 := (ti ⟨k, Nat.lt_succ_self k⟩).isLt
          have h2 := (ti' ⟨k, Nat.lt_succ_self k⟩).isLt
          omega
      have hgroup :
          (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), symWalkKernel a d k * truncCollAt M m I2 a k) =
          ∑ ti : Fin m → Fin M, ∑ ti' : Fin m → Fin M,
            truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
              (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card *
              symWalkKernel a d (lastDiff ti ti') := by
        unfold truncCollAt
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ti _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ti' _ => ?_
        have hrew : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            symWalkKernel a d k *
              (if lastDiff ti ti' = k then
                truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
                  (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card
              else 0) =
            if k = lastDiff ti ti' then
              truncMaskUnnorm M m a ti * truncMaskUnnorm M m a ti' *
                (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => ti j = ti' j)).card *
                symWalkKernel a d (lastDiff ti ti')
            else 0 := by
          intro k _
          by_cases hk : k = lastDiff ti ti'
          · subst hk; simp only [↓reduceIte]; ring
          · have hk' : lastDiff ti ti' ≠ k := Ne.symm hk; simp [hk, hk']
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
        simp [hmem_Icc ti ti']
      rw [hgroup, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun ti _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ti' _ => by ring
    refine le_trans hstep1 ?_
    unfold freeState freeStep
    refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> linarith)
    have hprops := freeState_properties ha0 ha1 hI m
    have hprod_sum : Summable (fun k : ℤ => symWalkKernel a d k * freeState I2 a m k) :=
      hprops.2.1.of_nonneg_of_le
        (fun k => mul_nonneg (symWalkKernel_nonneg ha0 ha1 d k) (hprops.1 k))
        (fun k => by
          calc symWalkKernel a d k * freeState I2 a m k
              ≤ 1 * freeState I2 a m k :=
                mul_le_mul_of_nonneg_right (symWalkKernel_le_one ha0 ha1 d k) (hprops.1 k)
            _ = freeState I2 a m k := one_mul _)
    calc (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), symWalkKernel a d k * truncCollAt M m I2 a k)
        ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), symWalkKernel a d k * freeState I2 a m k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (ih k) (symWalkKernel_nonneg ha0 ha1 d k)
      _ ≤ ∑' k : ℤ, symWalkKernel a d k * freeState I2 a m k :=
          hprod_sum.sum_le_tsum _ (fun k _ =>
            mul_nonneg (symWalkKernel_nonneg ha0 ha1 d k) (hprops.1 k))

/-- Annealed truncated collision partition function bound via Theorem C telescoping:
`∑_{t, tstar} truncMaskUnnorm t * truncMaskUnnorm tstar * (1 + I2)^{N_pos} ≤ (1 + m) * Λ^m`. -/
private lemma truncColl_total_le {M m : ℕ} {I2 a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hI : 0 < I2) :
    (∑ tstar : Fin m → Fin M, ∑ t : Fin m → Fin M,
      truncMaskUnnorm M m a tstar * truncMaskUnnorm M m a t *
        (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) ≤
    (1 + (m : ℝ)) * (eigVal I2 a) ^ m := by
  have hmem_Icc : ∀ t tstar : Fin m → Fin M,
      lastDiff t tstar ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro t tstar
    rw [Finset.mem_Icc]
    cases m with
    | zero => simp [lastDiff]
    | succ k =>
      simp only [lastDiff]
      have h1 := (t ⟨k, Nat.lt_succ_self k⟩).isLt
      have h2 := (tstar ⟨k, Nat.lt_succ_self k⟩).isLt
      omega
  have hsum_eq :
      (∑ tstar : Fin m → Fin M, ∑ t : Fin m → Fin M,
        truncMaskUnnorm M m a tstar * truncMaskUnnorm M m a t *
          (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) =
      ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), truncCollAt M m I2 a d := by
    rw [Finset.sum_comm]
    unfold truncCollAt
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tstar _ => ?_
    have hrew : ∀ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if lastDiff t tstar = d then
          truncMaskUnnorm M m a t * truncMaskUnnorm M m a tstar *
            (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card
        else 0) =
        if d = lastDiff t tstar then
          truncMaskUnnorm M m a tstar * truncMaskUnnorm M m a t *
            (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card
        else 0 := by
      intro d _
      by_cases h : d = lastDiff t tstar
      · subst h; simp only [↓reduceIte]; ring
      · have h' : lastDiff t tstar ≠ d := Ne.symm h; simp [h, h']
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
    simp [hmem_Icc t tstar]
  rw [hsum_eq]
  have hprops := freeState_properties ha0 ha1 hI m
  calc (∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), truncCollAt M m I2 a d)
      ≤ ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), freeState I2 a m d :=
        Finset.sum_le_sum fun d _ => truncCollAt_le_freeState ha0 ha1 hI m d
    _ ≤ ∑' d : ℤ, freeState I2 a m d :=
        hprops.2.1.sum_le_tsum _ (fun d _ => hprops.1 d)
    _ ≤ (1 + (m : ℝ)) * (eigVal I2 a) ^ m := hprops.2.2.2

/-- Elementary `log x ≤ 2 * √x` bound for all `x > 0`. -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; push_cast; ring
  linarith

/-- End-to-end Sun Theorem 2(b) rate upper bound on `iidDelRate`:
`iidDelRate a PX W ≤ -a * Real.log (1 - zeta_c (chi2MI PX W) a)`. -/
theorem iidDelRate_le_sun_upper {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (hI : 0 < chi2MI PX W) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    iidDelRate a PX W ≤ -a * Real.log (1 - zeta_c (chi2MI PX W) a) := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  set I2 := chi2MI PX W
  set Λ := eigVal I2 a
  have hΛ_eq : Λ = (1 - zeta_c I2 a)⁻¹ := eigVal_eq_inv_one_sub_zeta_c ha0 ha1 hI
  have hΛ_gt1 : 1 < Λ := eigVal_gt_one ha0 ha1 hI
  have hΛ_pos : 0 < Λ := by linarith
  have hlogΛ_pos : 0 < Real.log Λ := Real.log_pos hΛ_gt1
  have htarget_eq : -a * Real.log (1 - zeta_c I2 a) = a * Real.log Λ := by
    rw [hΛ_eq, Real.log_inv]; ring
  rw [htarget_eq]
  -- Finite-horizon KL bound for any `m ≤ M`
  have hKL_bound : ∀ {M m : ℕ}, m ≤ M →
      KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) ≤
        Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ - 2 * Real.log (truncMaskMass M m a) := by
    intro M m hmM
    have hP_mask := isProb_truncMaskCond hmM ha0 ha1
    have hmass_pos := truncMaskMass_pos hmM ha0 ha1
    let W_mask : (Fin m → Fin M) → ℝ := fun tstar =>
      ∑ t : Fin m → Fin M, truncMaskCond M m a t *
        (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card
    have hW_pos : ∀ tstar, 0 < W_mask tstar := by
      intro tstar
      have hge1 : 1 ≤ W_mask tstar := by
        calc (1 : ℝ) = ∑ t : Fin m → Fin M, truncMaskCond M m a t * 1 := by
              simp_rw [mul_one]; exact hP_mask.2.symm
          _ ≤ W_mask tstar := Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (hP_mask.1 t)
      linarith
    have hq := quenched_mask_jensen PX W hPX hW (truncMaskCond M m a) hP_mask
      (fun t ht => strictMono_of_truncMaskCond_ne_zero ht)
    have hannealed :
        (∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * Real.log (W_mask tstar)) ≤
        Real.log (∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar) := by
      have hjen := sum_mul_log_le_log_sum hP_mask (f := W_mask) (fun tstar _ => hW_pos tstar)
      have hrew : (∑ tstar : Fin m → Fin M,
          if truncMaskCond M m a tstar = 0 then 0
          else truncMaskCond M m a tstar * Real.log (W_mask tstar)) =
          ∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * Real.log (W_mask tstar) :=
        Finset.sum_congr rfl fun tstar _ => by
          by_cases h0 : truncMaskCond M m a tstar = 0 <;> simp [h0]
      rwa [hrew] at hjen
    have hsum_pos : 0 < ∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = ∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * 1 := by
            simp_rw [mul_one]; exact hP_mask.2.symm
        _ ≤ ∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar :=
            Finset.sum_le_sum fun tstar _ =>
              mul_le_mul_of_nonneg_left (by
                calc (1 : ℝ) = ∑ t : Fin m → Fin M, truncMaskCond M m a t * 1 := by
                      simp_rw [mul_one]; exact hP_mask.2.symm
                  _ ≤ W_mask tstar := Finset.sum_le_sum fun t _ =>
                      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (hP_mask.1 t))
                (hP_mask.1 tstar)
    have hdouble_eq :
        (∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar) =
        (∑ tstar : Fin m → Fin M, ∑ t : Fin m → Fin M,
          truncMaskUnnorm M m a tstar * truncMaskUnnorm M m a t *
            (1 + I2) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) /
          (truncMaskMass M m a) ^ 2 := by
      simp only [W_mask, truncMaskCond, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun tstar _ => Finset.sum_congr rfl fun t _ => by ring
    have hdouble_le :
        (∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar) ≤
        ((1 + (m : ℝ)) * Λ ^ m) / (truncMaskMass M m a) ^ 2 := by
      rw [hdouble_eq]
      exact div_le_div_of_nonneg_right (truncColl_total_le ha0 ha1 hI) (sq_nonneg _)
    have hlog_mono :
        Real.log (∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar * W_mask tstar) ≤
        Real.log (((1 + (m : ℝ)) * Λ ^ m) / (truncMaskMass M m a) ^ 2) :=
      Real.log_le_log hsum_pos hdouble_le
    have hlog_expand :
        Real.log (((1 + (m : ℝ)) * Λ ^ m) / (truncMaskMass M m a) ^ 2) =
        Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ - 2 * Real.log (truncMaskMass M m a) := by
      have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      rw [Real.log_div (by positivity) (pow_ne_zero 2 hmass_pos.ne'),
        Real.log_mul h1m.ne' (pow_ne_zero m hΛ_pos.ne'),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  -- Proof by contradiction: assume `a * log Λ < iidDelRate a PX W`
  by_contra hlt
  push Not at hlt
  set gap : ℝ := iidDelRate a PX W - a * Real.log Λ
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set ε : ℝ := min (1 / 8 : ℝ) (gap / (8 * (a * Real.log Λ) + gap))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hε_le_eighth : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_gap : ε ≤ gap / (8 * (a * Real.log Λ) + gap) := min_le_right _ _
  have h1m2ε_ge : (3 / 4 : ℝ) ≤ 1 - 2 * ε := by linarith
  have h1m2ε_pos : 0 < 1 - 2 * ε := by linarith
  have hrate_slack : (a / (1 - 2 * ε)) * Real.log Λ ≤ a * Real.log Λ + gap / 3 := by
    have h1 : ε * (8 * (a * Real.log Λ) + gap) ≤ gap :=
      (le_div_iff₀ (by positivity)).mp hε_le_gap
    have h2 : 8 * ε * (a * Real.log Λ) ≤ gap := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h1m2ε_pos]
    nlinarith
  set Kα : ℝ := Real.log (Fintype.card α : ℝ)
  have hKα_nn : 0 ≤ Kα := Real.log_nonneg (Nat.one_le_cast.mpr hPX.card_pos)
  set C_err : ℝ := 3 * Kα / ε ^ 2 + 6 * Real.log 2 + 8 * Real.sqrt (2 / a)
  have hC_pos : 0 < C_err := by
    have hlog2 := HighDeletionLimit.log_two_pos
    have hsq := Real.sqrt_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 2) ha0)
    have h1 : 0 ≤ 3 * Kα / ε ^ 2 := by positivity
    linarith
  -- Choose an explicit large `m : ℕ`
  let m : ℕ := max 4 (max (Nat.ceil (4 / ε ^ 2)) (Nat.ceil ((C_err / (gap / 3)) ^ 2) + 1))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_eps : 4 / ε ^ 2 ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hm_err : (C_err / (gap / 3)) ^ 2 < (m : ℝ) := by
    have h1 : (Nat.ceil ((C_err / (gap / 3)) ^ 2) + 1 : ℕ) ≤ m :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : ((Nat.ceil ((C_err / (gap / 3)) ^ 2) : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast h1
    have h3 : (C_err / (gap / 3)) ^ 2 ≤ (Nat.ceil ((C_err / (gap / 3)) ^ 2) : ℝ) := Nat.le_ceil _
    linarith
  have hsqrtm_gt : C_err / (gap / 3) < Real.sqrt (m : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    exact hm_err
  have herr_lt : C_err / Real.sqrt (m : ℝ) < gap / 3 := by
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    rw [div_lt_iff₀ hsm_pos]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < gap / 3)).mp hsqrtm_gt
    linarith
  -- Define `N = ⌊(1 - ε) * m / a⌋` and `M = ⌈(1 + ε) * m / a⌉`
  let N : ℕ := Nat.floor ((1 - ε) * (m : ℝ) / a)
  let M : ℕ := Nat.ceil ((1 + ε) * (m : ℝ) / a)
  have h1mε_nn : 0 ≤ 1 - ε := by linarith only [hε_le_eighth]
  have hN_le_real : (N : ℝ) ≤ (1 - ε) * (m : ℝ) / a :=
    Nat.floor_le (div_nonneg (mul_nonneg h1mε_nn hm_pos.le) ha0.le)
  have hN_gt_real : (1 - ε) * (m : ℝ) / a - 1 < (N : ℝ) :=
    Nat.sub_one_lt_floor _
  have hm_eps_mul : 4 ≤ ε ^ 2 * (m : ℝ) := by
    have h1 : 4 ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hm_eps
    linarith only [h1]
  have hN_ge_scaled : (1 - 2 * ε) * (m : ℝ) / a ≤ (N : ℝ) := by
    have hεm : 1 ≤ ε * (m : ℝ) / a := by
      have h2 : a ≤ ε * (m : ℝ) := by nlinarith only [hm_eps_mul, hε_le_eighth, ha1, hε_pos, hm_pos]
      exact (one_le_div ha0).mpr h2
    have hdiff : (1 - ε) * (m : ℝ) / a - (1 - 2 * ε) * (m : ℝ) / a = ε * (m : ℝ) / a := by ring
    linarith only [hN_gt_real, hεm, hdiff]
  have hN_ge_half_m : (m : ℝ) / 2 ≤ (N : ℝ) := by
    have h1 : (m : ℝ) / 2 ≤ (1 - 2 * ε) * (m : ℝ) / a := by
      rw [div_le_div_iff₀ (by norm_num) ha0]
      nlinarith only [h1m2ε_ge, ha1, hm_pos]
    linarith only [h1, hN_ge_scaled]
  have hN_pos_nat : 1 ≤ N := by
    have hgt1 : (1 : ℝ) < (N : ℝ) := by linarith only [hm4, hN_ge_half_m]
    have : 1 < N := by exact_mod_cast hgt1
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hM_ge_real : (1 + ε) * (m : ℝ) / a ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt_real : (M : ℝ) < (1 + ε) * (m : ℝ) / a + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hNM : N ≤ M := by
    have hle : (N : ℝ) ≤ (M : ℝ) := by
      have h1 : (1 - ε) * (m : ℝ) / a ≤ (1 + ε) * (m : ℝ) / a :=
        div_le_div_of_nonneg_right (by nlinarith only [hε_pos, hm_pos]) ha0.le
      linarith only [hN_le_real, h1, hM_ge_real]
    exact_mod_cast hle
  have hmM : m ≤ M := by
    have hle : (m : ℝ) ≤ (M : ℝ) := by
      have h1 : (m : ℝ) ≤ (1 + ε) * (m : ℝ) / a := by
        rw [le_div_iff₀ ha0]; nlinarith only [hε_pos, ha1, hm_pos]
      linarith only [h1, hM_ge_real]
    exact_mod_cast hle
  -- Chebyshev bounds on `probMaskCountGt N m a` and `probMaskCountLt M m a`
  have hNa_le : (N : ℝ) * a ≤ (1 - ε) * (m : ℝ) := (le_div_iff₀ ha0).mp hN_le_real
  have hNa_lt_m : (N : ℝ) * a < (m : ℝ) := by nlinarith only [hNa_le, hε_pos, hm_pos]
  have hgt_le : probMaskCountGt N m a ≤ 1 / (ε ^ 2 * (m : ℝ)) := by
    have h1 := probMaskCountGt_le_chebyshev ha hNa_lt_m
    have hsub : ε * (m : ℝ) ≤ (m : ℝ) - (N : ℝ) * a := by linarith only [hNa_le]
    have hsq : (ε * (m : ℝ)) ^ 2 ≤ ((m : ℝ) - (N : ℝ) * a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsub 2
    have hnum : (N : ℝ) * a * (1 - a) ≤ (m : ℝ) := by
      nlinarith only [hNa_lt_m, ha0, ha1, hN_pos]
    calc probMaskCountGt N m a
        ≤ (N : ℝ) * a * (1 - a) / ((m : ℝ) - (N : ℝ) * a) ^ 2 := h1
      _ ≤ (m : ℝ) / (ε * (m : ℝ)) ^ 2 :=
          div_le_div₀ hm_pos.le hnum (sq_pos_of_pos (mul_pos hε_pos hm_pos)) hsq
      _ = 1 / (ε ^ 2 * (m : ℝ)) := by field_simp [hm_pos.ne', hε_pos.ne']
  have hMa_ge : (1 + ε) * (m : ℝ) ≤ (M : ℝ) * a := (div_le_iff₀ ha0).mp hM_ge_real
  have hm_lt_Ma : (m : ℝ) < (M : ℝ) * a := by nlinarith only [hMa_ge, hε_pos, hm_pos]
  have hlt_le : probMaskCountLt M m a ≤ 2 / (ε ^ 2 * (m : ℝ)) := by
    have h1 := probMaskCountLt_le_chebyshev ha hm_lt_Ma
    have hsub : ε * (m : ℝ) ≤ (M : ℝ) * a - (m : ℝ) := by linarith only [hMa_ge]
    have hsq : (ε * (m : ℝ)) ^ 2 ≤ ((M : ℝ) * a - (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsub 2
    have hMa_lt : (M : ℝ) * a < (1 + ε) * (m : ℝ) + a := by
      have hmul := mul_lt_mul_of_pos_right hM_lt_real ha0
      have hrew : ((1 + ε) * (m : ℝ) / a + 1) * a = (1 + ε) * (m : ℝ) + a := by
        field_simp [ha0.ne']
      linarith only [hmul, hrew]
    have hnum : (M : ℝ) * a * (1 - a) ≤ 2 * (m : ℝ) := by
      have hMa_le_2m : (M : ℝ) * a ≤ 2 * (m : ℝ) := by
        nlinarith only [hMa_lt, hε_le_eighth, ha1, hm4]
      nlinarith only [hMa_le_2m, hm_lt_Ma, ha0, ha1, hm_pos]
    calc probMaskCountLt M m a
        ≤ (M : ℝ) * a * (1 - a) / ((M : ℝ) * a - (m : ℝ)) ^ 2 := h1
      _ ≤ (2 * (m : ℝ)) / (ε * (m : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos (mul_pos hε_pos hm_pos)) hsq
      _ = 2 / (ε ^ 2 * (m : ℝ)) := by field_simp [hm_pos.ne', hε_pos.ne']
  -- Bound `-2 * Real.log (truncMaskMass M m a) ≤ 2 * Real.log 2`
  have hmass_ge_half : (1 / 2 : ℝ) ≤ truncMaskMass M m a := by
    have hlt_half : probMaskCountLt M m a ≤ 1 / 2 := by
      have h1 : 2 / (ε ^ 2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hm_eps_mul]
      linarith only [hlt_le, h1]
    linarith only [hlt_half, truncMaskMass_add_probMaskCountLt M m a]
  have hlog_mass : -2 * Real.log (truncMaskMass M m a) ≤ 2 * Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (truncMaskMass M m a) :=
      Real.log_le_log (by norm_num) hmass_ge_half
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith only [h1, h2]
  -- Apply `iidDelRate_le_div`, `iidDelMutualInfoNats_le_truncMask_KL`, and `hKL_bound`
  have hrate_le := iidDelRate_le_div hPX hW ha hN_pos_nat
  have hcoupl := iidDelMutualInfoNats_le_truncMask_KL hNM hmM ha0 ha1 hPX hW
  have hKL := hKL_bound hmM
  have hKL_rhs_nn : 0 ≤ Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ -
      2 * Real.log (truncMaskMass M m a) := by
    have h1 : 0 ≤ Real.log (1 + (m : ℝ)) := Real.log_nonneg (by linarith only [hm_pos])
    have h2 : 0 ≤ (m : ℝ) * Real.log Λ := mul_nonneg hm_pos.le hlogΛ_pos.le
    have h3 : Real.log (truncMaskMass M m a) ≤ 0 :=
      Real.log_nonpos (truncMaskMass_nonneg ha) (truncMaskMass_le_one ha)
    linarith only [h1, h2, h3]
  have hmass_mul :
      truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) ≤
      Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ + 2 * Real.log 2 := by
    calc truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W)
        ≤ truncMaskMass M m a *
            (Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ -
              2 * Real.log (truncMaskMass M m a)) :=
          mul_le_mul_of_nonneg_left hKL (truncMaskMass_nonneg ha)
      _ ≤ 1 * (Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ -
            2 * Real.log (truncMaskMass M m a)) :=
          mul_le_mul_of_nonneg_right (truncMaskMass_le_one ha) hKL_rhs_nn
      _ ≤ Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log Λ + 2 * Real.log 2 := by
          linarith only [hlog_mass]
  have hmi_le : iidDelMutualInfoNats N a PX W ≤
      (m : ℝ) * Real.log Λ + Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) +
      3 * Real.log 2 + (probMaskCountGt N m a + probMaskCountLt M m a) * ((N : ℝ) * Kα) := by
    linarith only [hcoupl, hmass_mul]
  have hdiv_le : iidDelRate a PX W ≤
      ((m : ℝ) / (N : ℝ)) * Real.log Λ +
      (Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) + 3 * Real.log 2) / (N : ℝ) +
      (probMaskCountGt N m a + probMaskCountLt M m a) * Kα := by
    have h1 := div_le_div_of_nonneg_right hmi_le hN_pos.le
    have hrw :
        ((m : ℝ) * Real.log Λ + Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) +
          3 * Real.log 2 + (probMaskCountGt N m a + probMaskCountLt M m a) * ((N : ℝ) * Kα)) /
          (N : ℝ) =
        ((m : ℝ) / (N : ℝ)) * Real.log Λ +
          (Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) + 3 * Real.log 2) / (N : ℝ) +
          (probMaskCountGt N m a + probMaskCountLt M m a) * Kα := by
      field_simp [hN_pos.ne']; ring
    linarith only [hrate_le, h1, hrw]
  -- Bound each of the three terms on the RHS
  have hterm1 : ((m : ℝ) / (N : ℝ)) * Real.log Λ ≤ a * Real.log Λ + gap / 3 := by
    have hmN : (m : ℝ) / (N : ℝ) ≤ a / (1 - 2 * ε) := by
      rw [div_le_div_iff₀ hN_pos h1m2ε_pos]
      have h1 := (div_le_iff₀ ha0).mp hN_ge_scaled
      nlinarith only [h1]
    exact le_trans (mul_le_mul_of_nonneg_right hmN hlogΛ_pos.le) hrate_slack
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrtm_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    rw [Real.sqrt_le_left hm_pos.le]; nlinarith only [hm4]
  have hinv_m_le : 1 / (m : ℝ) ≤ 1 / Real.sqrt (m : ℝ) :=
    one_div_le_one_div_of_le hsqrtm_pos hsqrtm_le_m
  have hterm3 : (probMaskCountGt N m a + probMaskCountLt M m a) * Kα ≤
      (3 * Kα / ε ^ 2) / Real.sqrt (m : ℝ) := by
    have hsum_t : probMaskCountGt N m a + probMaskCountLt M m a ≤ 3 / (ε ^ 2 * (m : ℝ)) := by
      have hadd : 1 / (ε ^ 2 * (m : ℝ)) + 2 / (ε ^ 2 * (m : ℝ)) = 3 / (ε ^ 2 * (m : ℝ)) := by ring
      linarith only [hgt_le, hlt_le, hadd]
    calc (probMaskCountGt N m a + probMaskCountLt M m a) * Kα
        ≤ (3 / (ε ^ 2 * (m : ℝ))) * Kα := mul_le_mul_of_nonneg_right hsum_t hKα_nn
      _ = (3 * Kα / ε ^ 2) * (1 / (m : ℝ)) := by ring
      _ ≤ (3 * Kα / ε ^ 2) * (1 / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_m_le (by positivity)
      _ = (3 * Kα / ε ^ 2) / Real.sqrt (m : ℝ) := by ring
  have hterm2 : (Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) + 3 * Real.log 2) / (N : ℝ) ≤
      (6 * Real.log 2 + 8 * Real.sqrt (2 / a)) / Real.sqrt (m : ℝ) := by
    have h1m_le : 1 + (m : ℝ) ≤ 2 * (m : ℝ) / a := by
      rw [le_div_iff₀ ha0]; nlinarith only [ha1, hm4]
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) / a := by
      push_cast
      have h1 : (N : ℝ) ≤ (m : ℝ) / a := le_trans hN_le_real
        (div_le_div_of_nonneg_right (by nlinarith only [hε_pos, hm_pos]) ha0.le)
      have h2 : (1 : ℝ) ≤ (m : ℝ) / a := by rw [le_div_iff₀ ha0]; nlinarith only [ha1, hm4]
      have h3 : (m : ℝ) / a + (m : ℝ) / a = 2 * (m : ℝ) / a := by ring
      linarith only [h1, h2, h3]
    have hlog1 : Real.log (1 + (m : ℝ)) ≤ 2 * Real.sqrt (2 * (m : ℝ) / a) :=
      le_trans (Real.log_le_log (by positivity) h1m_le) (log_le_two_sqrt (by positivity))
    have hlog2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ) / a) :=
      le_trans (Real.log_le_log (by positivity) hN1_le) (log_le_two_sqrt (by positivity))
    have hnum_le : Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) + 3 * Real.log 2 ≤
        3 * Real.log 2 + 4 * Real.sqrt (2 * (m : ℝ) / a) := by linarith only [hlog1, hlog2]
    have hsqrt_split : Real.sqrt (2 * (m : ℝ) / a) = Real.sqrt (2 / a) * Real.sqrt (m : ℝ) := by
      rw [show 2 * (m : ℝ) / a = (2 / a) * (m : ℝ) by ring, Real.sqrt_mul (by positivity)]
    have hnum_nn : 0 ≤ 3 * Real.log 2 + 4 * Real.sqrt (2 * (m : ℝ) / a) := by
      have := HighDeletionLimit.log_two_pos
      positivity
    calc (Real.log (1 + (m : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) + 3 * Real.log 2) / (N : ℝ)
        ≤ (3 * Real.log 2 + 4 * Real.sqrt (2 * (m : ℝ) / a)) / ((m : ℝ) / 2) :=
          div_le_div₀ hnum_nn hnum_le (by positivity) hN_ge_half_m
      _ = 6 * Real.log 2 * (1 / (m : ℝ)) + 8 * Real.sqrt (2 / a) / Real.sqrt (m : ℝ) := by
          rw [hsqrt_split]
          have hsm_sq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          field_simp [hm_pos.ne', hsqrtm_pos.ne']
          linear_combination 8 * Real.sqrt (2 / a) * hsm_sq
      _ ≤ 6 * Real.log 2 * (1 / Real.sqrt (m : ℝ)) + 8 * Real.sqrt (2 / a) / Real.sqrt (m : ℝ) := by
          gcongr
      _ = (6 * Real.log 2 + 8 * Real.sqrt (2 / a)) / Real.sqrt (m : ℝ) := by ring
  have hsum_err :
      (3 * Kα / ε ^ 2) / Real.sqrt (m : ℝ) +
        (6 * Real.log 2 + 8 * Real.sqrt (2 / a)) / Real.sqrt (m : ℝ) =
      C_err / Real.sqrt (m : ℝ) := by
    simp only [C_err]; ring
  linarith only [hdiv_le, hterm1, hterm2, hterm3, hsum_err, herr_lt, hgap_pos]

/-! ### Part 6: Bundled Verification of `SI-07a` (`IidDelRateAndSunUpperProp`) -/

/-- Complete verification of `SI-07a` (`IidDelRateAndSunUpperProp`). -/
theorem iidDelRate_and_sun_upper_verified : IidDelRateAndSunUpperProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ _ PX W hPX hW a ha
    exact ⟨iidDelMutualInfoNats_subadditive hPX hW ha,
      tendsto_iidDelMutualInfoNats_div hPX hW ha,
      iidDelRate_nonneg hPX hW ha,
      iidDelRate_le_mul_log hPX hW ha⟩
  · intro α β _ _ PX W hPX hW
    exact chi2MI_nonneg PX W hPX hW
  · intro α _ _ PX hPX
    exact chi2MI_id_eq_support_card_sub_one PX hPX
  · intro α β _ _ N m PX W hPX hW t t' ht ht'
    exact chi2_collision_identity PX W hPX hW t t' ht ht'
  · intro α β _ _ N m PX W hPX hW P_mask hP_mask h_mono
    exact quenched_mask_jensen PX W hPX hW P_mask hP_mask h_mono
  · intro I2 a ha0 ha1 hI
    exact ⟨eigRoot_unique_in_Ioo I2 a ha0 ha1 hI,
      discrete_eigenfunction_general I2 a ha0 ha1 hI,
      collision_upper_bound_nonasymp I2 a ha0 ha1 hI⟩
  · intro a ha0 ha1
    exact variational_recovery_R_JP a ha0 ha1
  · intro α β _ _ _ PX W hPX hW hI a ha0 ha1
    exact iidDelRate_le_sun_upper PX W hPX hW hI a ha0 ha1

end ShannonInvestigations.CubicDeletionRate
