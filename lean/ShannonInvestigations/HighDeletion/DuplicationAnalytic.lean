import ShannonInvestigations.HighDeletion.CapacityAndMono
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Data.Rat.Floor

/-!
# Analytic and Combinatorial Tail Bounds for the Sharpened Duplication-Loss Lemma

Proves the pure real-analytic and combinatorial core of sharpened Zhang–Yang Lemma 12
(achieving `B = log₂(4e²)` via paired discrete layer-cake + Hermite–Hadamard with zero
`MeasureTheory`):
1. Hermite–Hadamard inequality for `F(t) = t * log t - t`: `F(b) - F(a) ≤ (b - a) * log ((a + b) / 2)`.
2. Finite-sum layer-cake lower bound: if a positive integer RV `M ≥ 1` on a finite probability
   space satisfies `Pr(M ≤ 2k) ≤ α * k` for all `k ≥ 1`, then `E[log₂ M] ≥ log₂ (2 / (e * α))`.
3. Binary entropy bounds `h₂(a) ≤ a * log₂(e / a)` and `h₂(1 / M) ≥ (log₂ M) / M`.
4. Combinatorial candidate-set tail bound `Pr(candCount x · J ≤ 2k) ≤ (4s + 2/n) * k` and
   resulting expectation lower bound `E[log₂ (candCount x · J)] ≥ log₂ (2 / (e * (4s + 2/n)))`.
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators
open Set

/-! ### Part 1: Elementary Binary Entropy Inequalities -/

lemma binary_entropy_le_mul_logb {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    hBit a + hBit (1 - a) ≤ a * Real.logb 2 (Real.exp 1 / a) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hlog : Real.log ((1 - a)⁻¹) ≤ (1 - a)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1ma)
  have hmul : -(1 - a) * Real.log (1 - a) ≤ a := by
    have h1 := mul_le_mul_of_nonneg_left hlog h1ma.le
    rw [Real.log_inv] at h1
    have h2 : (1 - a) * ((1 - a)⁻¹ - 1) = a := by field_simp; ring
    linarith
  have hnat : -a * Real.log a + (-(1 - a) * Real.log (1 - a)) ≤ a * Real.log (Real.exp 1 / a) := by
    rw [Real.log_div (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
    linarith
  have hlhs : hBit a + hBit (1 - a) =
      (-a * Real.log a + (-(1 - a) * Real.log (1 - a))) / Real.log 2 := by
    simp only [hBit, Real.logb]; ring
  have hrhs : a * Real.logb 2 (Real.exp 1 / a) =
      (a * Real.log (Real.exp 1 / a)) / Real.log 2 := by
    simp only [Real.logb]; ring
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right hnat log_two_pos.le

lemma logb_div_le_binary_entropy {M : ℕ} (hM : 1 ≤ M) :
    Real.logb 2 (M : ℝ) / (M : ℝ) ≤ hBit (1 / (M : ℝ)) + hBit (1 - 1 / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_le : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast hM
  have hnonneg : 0 ≤ hBit (1 - 1 / (M : ℝ)) :=
    hBit_nonneg (sub_nonneg.mpr hinv_le) (by linarith [div_pos zero_lt_one hM_pos])
  have h1 : hBit (1 / (M : ℝ)) = Real.logb 2 (M : ℝ) / (M : ℝ) := by
    unfold hBit
    rw [one_div, Real.logb_inv]
    ring
  linarith

/-! ### Part 2: Hermite–Hadamard for `F(t) = t * log t - t` (Zero MeasureTheory) -/

/-- Auxiliary antiderivative `F(t) = t * log t - t`. -/
noncomputable def xLogXSubX (t : ℝ) : ℝ :=
  t * Real.log t - t

lemma hermite_hadamard_unit {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u ≤ 0 := by
  let φ : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt φ (Real.log (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
      have hb := (Real.hasDerivAt_mul_log h1p.ne').comp t ha
      have hfun : ((fun x : ℝ => x * Real.log x) ∘ fun x => 1 + x) =
          fun x => (1 + x) * Real.log (1 + x) := rfl
      rw [hfun, mul_one] at hb
      exact hb
    have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - t) + 1)) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hb := (Real.hasDerivAt_mul_log h1m.ne').comp t ha
      have hfun : ((fun x : ℝ => x * Real.log x) ∘ fun x => 1 - x) =
          fun x => (1 - x) * Real.log (1 - x) := rfl
      rw [hfun] at hb
      have hmul : (Real.log (1 - t) + 1) * (-1) = -(Real.log (1 - t) + 1) := by ring
      rwa [hmul] at hb
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have htot := (hd1.sub hd2).sub hd3
    have hval : (Real.log (1 + t) + 1) - -(Real.log (1 - t) + 1) - 2 = Real.log (1 - t ^ 2) := by
      have hprod : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
      rw [← hprod, Real.log_mul h1p.ne' h1m.ne']
      ring
    rwa [hval] at htot
  have hanti : AntitoneOn φ (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact Real.log_nonpos (by nlinarith [ht'.1, ht'.2]) (by nlinarith [ht'.1])
  have hle := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have h0 : φ 0 = 0 := by simp [φ]
  simpa [φ, h0] using hle

/-- Hermite–Hadamard upper bound for `log`: for `0 < a ≤ b`,
`(b log b - b) - (a log a - a) ≤ (b - a) * log ((a + b) / 2)`. -/
lemma xLogXSubX_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    xLogXSubX b - xLogXSubX a ≤ (b - a) * Real.log ((a + b) / 2) := by
  set m := (a + b) / 2
  have hab_pos : 0 < a + b := by linarith
  have hm : 0 < m := by simp only [m]; linarith
  set u := (b - a) / (a + b)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hab) hab_pos.le
  have hu1 : u < 1 := by
    rw [div_lt_one hab_pos]; linarith
  have h1pu : m * (1 + u) = b := by
    simp only [m, u]; field_simp [hab_pos.ne']; ring
  have h1mu : m * (1 - u) = a := by
    simp only [m, u]; field_simp [hab_pos.ne']; ring
  have hunit := hermite_hadamard_unit hu0 hu1
  have hmul := mul_nonpos_of_nonneg_of_nonpos hm.le hunit
  have h1p_pos : 0 < 1 + u := by linarith
  have h1m_pos : 0 < 1 - u := by linarith
  have hlogb : Real.log b = Real.log m + Real.log (1 + u) := by
    rw [← h1pu, Real.log_mul hm.ne' h1p_pos.ne']
  have hloga : Real.log a = Real.log m + Real.log (1 - u) := by
    rw [← h1mu, Real.log_mul hm.ne' h1m_pos.ne']
  have hid : xLogXSubX b - xLogXSubX a - (b - a) * Real.log m =
      m * ((1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u) := by
    unfold xLogXSubX
    rw [hlogb, hloga, ← h1pu, ← h1mu]
    ring
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  linarith

/-- Summation-by-parts identity for the paired layer-cake lower bound. -/
lemma sum_paired_layerCake (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N,
        (1 - α * ((k + 1 : ℕ) : ℝ)) * Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))) =
      (1 - α * (N : ℝ)) * Real.log ((2 * N + 1 : ℕ) : ℝ) +
        α * ∑ k ∈ Finset.range (N - 1), Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction m with
  | zero =>
    simp; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m)]
    have hlog : Real.log (((2 * (m + 2) + 1 : ℕ) : ℝ) / ((2 * (m + 2) - 1 : ℕ) : ℝ)) =
        Real.log ((2 * (m + 2) + 1 : ℕ) : ℝ) - Real.log ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
      have heq : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
      rw [heq, Real.log_div (by positivity) (by positivity)]
    rw [hlog]
    have hsub : m + 2 - 1 = m + 1 := by omega
    have hsub' : m + 1 - 1 = m := by omega
    rw [hsub, hsub', Finset.sum_range_succ]
    push_cast
    ring

/-- Pure-algebraic discrete layer-cake lower bound (for `0 < α < 1`, `N = ⌊1 / α⌋ ≥ 1`). -/
lemma paired_layerCake_ge_log {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (2 / (Real.exp 1 * α)) ≤
      ∑ k ∈ Finset.range (Nat.floor (1 / α)),
        (1 - α * ((k + 1 : ℕ) : ℝ)) *
          Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ)) := by
  set N := Nat.floor (1 / α)
  have h1_lt : 1 < 1 / α := (one_lt_div hα0).mpr hα1
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1_lt.le).ne'
  rw [sum_paired_layerCake α N hN_ge1]
  set x := 2 / α
  have hx_pos : 0 < x := div_pos (by norm_num) hα0
  have hN_le : (N : ℝ) ≤ 1 / α := Nat.floor_le (div_nonneg zero_le_one hα0.le)
  have hlt_N1 : 1 / α < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
  have h2N_le : (2 * N : ℝ) ≤ x := by
    have h1 : 2 * (N : ℝ) ≤ 2 * (1 / α) := by linarith
    have h2 : 2 * (1 / α) = x := by simp only [x]; ring
    linarith
  have hx_lt : x < (2 * N : ℝ) + 2 := by
    have h1 : 2 * (1 / α) < 2 * ((N : ℝ) + 1) := by linarith
    have h2 : 2 * (1 / α) = x := by simp only [x]; ring
    linarith
  -- Piece 1: F(2) < 0
  have hF2 : xLogXSubX 2 ≤ 0 := by
    unfold xLogXSubX
    linarith [log_two_lt_one]
  -- Piece 2: ∑_{k=0}^{N-2} (F(2k+4) - F(2k+2)) ≤ ∑_{k=0}^{N-2} 2 log (2k+3)
  have htel : xLogXSubX (2 * N : ℝ) - xLogXSubX 2 ≤
      ∑ k ∈ Finset.range (N - 1), 2 * Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
    have hsum_eq : xLogXSubX (2 * N : ℝ) - xLogXSubX 2 =
        ∑ k ∈ Finset.range (N - 1),
          (xLogXSubX ((2 * (k + 2) : ℕ) : ℝ) - xLogXSubX ((2 * (k + 1) : ℕ) : ℝ)) := by
      have h := Finset.sum_range_sub (fun k => xLogXSubX ((2 * (k + 1) : ℕ) : ℝ)) (N - 1)
      have hN1 : N - 1 + 1 = N := by omega
      simp only [hN1, zero_add, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1 <;> (congr 1; push_cast; ring)
    rw [hsum_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    have hhh := xLogXSubX_sub_le
      (a := ((2 * (k + 1) : ℕ) : ℝ)) (b := ((2 * (k + 2) : ℕ) : ℝ))
      (by positivity) (by exact_mod_cast (by omega : 2 * (k + 1) ≤ 2 * (k + 2)))
    have hdiff : ((2 * (k + 2) : ℕ) : ℝ) - ((2 * (k + 1) : ℕ) : ℝ) = 2 := by
      push_cast; ring
    have hmid : (((2 * (k + 1) : ℕ) : ℝ) + ((2 * (k + 2) : ℕ) : ℝ)) / 2 =
        ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hdiff, hmid] at hhh
    exact hhh
  -- Piece 3: F(x) - F(2N) ≤ (x - 2N) * log (2N + 1)
  have hend : xLogXSubX x - xLogXSubX (2 * N : ℝ) ≤
      (x - 2 * (N : ℝ)) * Real.log ((2 * N + 1 : ℕ) : ℝ) := by
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hhh := xLogXSubX_sub_le h2N_pos h2N_le
    have hmid_le : (2 * (N : ℝ) + x) / 2 ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlog_le : Real.log ((2 * (N : ℝ) + x) / 2) ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hmid_le
    exact le_trans hhh (mul_le_mul_of_nonneg_left hlog_le (sub_nonneg.mpr h2N_le))
  -- Combine Pieces 1 + 2 + 3 and divide by x = 2 / α
  have hcomb : xLogXSubX x ≤
      (x - 2 * (N : ℝ)) * Real.log ((2 * N + 1 : ℕ) : ℝ) +
        2 * ∑ k ∈ Finset.range (N - 1), Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hx_pos.le
  have hlhs : xLogXSubX x / x = Real.log (2 / (Real.exp 1 * α)) := by
    unfold xLogXSubX
    have h1 : (x * Real.log x - x) / x = Real.log x - 1 := by field_simp
    rw [h1]
    have h2 : 2 / (Real.exp 1 * α) = x / Real.exp 1 := by simp only [x]; ring
    rw [h2, Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hrhs : ((x - 2 * (N : ℝ)) * Real.log ((2 * N + 1 : ℕ) : ℝ) +
        2 * ∑ k ∈ Finset.range (N - 1), Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ)) / x =
      (1 - α * (N : ℝ)) * Real.log ((2 * N + 1 : ℕ) : ℝ) +
        α * ∑ k ∈ Finset.range (N - 1), Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
    simp only [x]
    field_simp
  linarith

/-- Pointwise finite layer-cake inequality for any positive integer `M ≥ 1` and `N : ℕ`:
`∑_{k=0}^{N-1} 1_{2(k+1) < M} log((2(k+1)+1)/(2(k+1)-1)) ≤ log M`. -/
lemma sum_indicator_log_le_log (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.range N,
        if 2 * (k + 1) < M then
          Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))
        else 0) ≤ Real.log (M : ℝ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Real.log_nonneg (by exact_mod_cast hM)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hlt : 2 * (N + 1) < M
    · -- All indices k ≤ N satisfy 2*(k+1) < M, so the entire sum telescopes to log(2*(N+1)+1)
      have hall : ∀ k ∈ Finset.range (N + 1), 2 * (k + 1) < M := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        omega
      have htel : (∑ k ∈ Finset.range (N + 1),
            if 2 * (k + 1) < M then
              Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))
            else 0) = Real.log ((2 * (N + 1) + 1 : ℕ) : ℝ) := by
        have hstep : ∀ k ∈ Finset.range (N + 1),
            (if 2 * (k + 1) < M then
              Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))
             else 0) =
              Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * k + 1 : ℕ) : ℝ) := by
          intro k hk
          simp only [hall k hk, ↓reduceIte]
          have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [heq, Real.log_div (by positivity) (by positivity)]
        rw [Finset.sum_congr rfl hstep]
        have h := Finset.sum_range_sub (fun k => Real.log ((2 * k + 1 : ℕ) : ℝ)) (N + 1)
        simpa using h
      rw [← Finset.sum_range_succ, htel]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * (N + 1) + 1 ≤ M))
    · simp only [hlt, ↓reduceIte, add_zero]
      exact ih

/-- Master finite-space tail-to-log-expectation lower bound:
if `w` is a probability distribution on a `Fintype ι`, `M : ι → ℕ` satisfies `1 ≤ M i`, and
`∀ k ≥ 1, Pr(M ≤ 2k) ≤ α * k` (with `α > 0`), then
`log₂ (2 / (e * α)) ≤ ∑ i, w i * log₂ (M i)`. -/
lemma expected_logb_ge_of_even_tail {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsDist w) (M : ι → ℕ) (hM : ∀ i, 1 ≤ M i)
    {α : ℝ} (hα : 0 < α)
    (htail : ∀ k : ℕ, 1 ≤ k → (∑ i : ι, if M i ≤ 2 * k then w i else 0) ≤ α * (k : ℝ)) :
    Real.logb 2 (2 / (Real.exp 1 * α)) ≤ ∑ i : ι, w i * Real.logb 2 (M i : ℝ) := by
  suffices hnat : Real.log (2 / (Real.exp 1 * α)) ≤ ∑ i : ι, w i * Real.log (M i : ℝ) by
    have hrhs : (∑ i : ι, w i * Real.logb 2 (M i : ℝ)) =
        (∑ i : ι, w i * Real.log (M i : ℝ)) / Real.log 2 := by
      simp only [Real.logb, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Real.logb, hrhs]
    exact div_le_div_of_nonneg_right hnat log_two_pos.le
  by_cases hα1 : α < 1
  · set N := Nat.floor (1 / α)
    have h1 : Real.log (2 / (Real.exp 1 * α)) ≤
        ∑ k ∈ Finset.range N,
          (1 - α * ((k + 1 : ℕ) : ℝ)) *
            Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ)) :=
      paired_layerCake_ge_log hα hα1
    have h2 : (∑ k ∈ Finset.range N,
          (1 - α * ((k + 1 : ℕ) : ℝ)) *
            Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))) ≤
        ∑ k ∈ Finset.range N,
          (∑ i : ι, if 2 * (k + 1) < M i then w i else 0) *
            Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hlog_nonneg : 0 ≤ Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ)) := by
        refine Real.log_nonneg ?_
        have hden : (0 : ℝ) < ((2 * (k + 1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [one_le_div hden]
        exact_mod_cast (by omega : 2 * (k + 1) - 1 ≤ 2 * (k + 1) + 1)
      refine mul_le_mul_of_nonneg_right ?_ hlog_nonneg
      have hcomp : (∑ i : ι, if 2 * (k + 1) < M i then w i else 0) +
          (∑ i : ι, if M i ≤ 2 * (k + 1) then w i else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hw.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : 2 * (k + 1) < M i
        · have h' : ¬ M i ≤ 2 * (k + 1) := by omega
          simp [h, h']
        · have h' : M i ≤ 2 * (k + 1) := by omega
          simp [h, h']
      linarith [htail (k + 1) (Nat.succ_pos k)]
    have h3 : (∑ k ∈ Finset.range N,
          (∑ i : ι, if 2 * (k + 1) < M i then w i else 0) *
            Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))) ≤
        ∑ i : ι, w i * Real.log (M i : ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      have hrew : (∑ k ∈ Finset.range N,
            (if 2 * (k + 1) < M i then w i else 0) *
              Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))) =
          w i * ∑ k ∈ Finset.range N,
            if 2 * (k + 1) < M i then
              Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1) - 1 : ℕ) : ℝ))
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (sum_indicator_log_le_log N (hM i)) (hw.1 i)
    linarith
  · -- When α ≥ 1, LHS = log(2/(e*α)) ≤ log(2/e) < 0 ≤ RHS
    have hα_ge : 1 ≤ α := le_of_not_gt hα1
    have hlhs : Real.log (2 / (Real.exp 1 * α)) ≤ 0 := by
      have hle : 2 / (Real.exp 1 * α) ≤ 2 / Real.exp 1 := by
        refine div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 1) ?_
        nlinarith [Real.exp_pos 1]
      have hpos_arg : 0 < 2 / (Real.exp 1 * α) :=
        div_pos (by norm_num) (mul_pos (Real.exp_pos 1) hα)
      have h1 : Real.log (2 / (Real.exp 1 * α)) ≤ Real.log (2 / Real.exp 1) :=
        Real.log_le_log hpos_arg hle
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith [log_two_lt_one]
    have hrhs : 0 ≤ ∑ i : ι, w i * Real.log (M i : ℝ) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw.1 i) (Real.log_nonneg (by exact_mod_cast hM i))
    linarith

/-! ### Part 3: Combinatorial Candidate Set and Even-Tail Bound -/

/-- Candidate positions strictly after `2*j` and strictly before the next survivor after `2*j + 1`
carrying bit `x j`. Notice this depends ONLY on `m q` for `q.1 > 2 * j.1 + 1`! -/
def candSet {n : ℕ} (x : Fin n → Bool) (m : Fin (2 * n) → Bool) (j : Fin n) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun pos : Fin (2 * n) =>
    2 * j.1 + 1 ≤ pos.1 ∧
    (∀ q : Fin (2 * n), 2 * j.1 + 1 < q.1 → q.1 ≤ pos.1 → m q = false) ∧
    doubleWord x pos = x j

/-- Number of candidate positions for pair `j`. -/
def candCount {n : ℕ} (x : Fin n → Bool) (m : Fin (2 * n) → Bool) (j : Fin n) : ℕ :=
  (candSet x m j).card

lemma self_mem_candSet {n : ℕ} (x : Fin n → Bool) (m : Fin (2 * n) → Bool) (j : Fin n) :
    (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n)) ∈ candSet x m j := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, le_refl, true_and]
  refine ⟨fun q h1 h2 => False.elim (by omega), ?_⟩
  unfold doubleWord
  congr 1
  ext
  simp
  omega

lemma one_le_candCount {n : ℕ} (x : Fin n → Bool) (m : Fin (2 * n) → Bool) (j : Fin n) :
    1 ≤ candCount x m j :=
  Finset.one_le_card.mpr ⟨⟨2 * j.1 + 1, by omega⟩, self_mem_candSet x m j⟩

lemma candSet_congr_gt {n : ℕ} (x : Fin n → Bool) {m₁ m₂ : Fin (2 * n) → Bool} (j : Fin n)
    (h : ∀ q : Fin (2 * n), 2 * j.1 + 1 < q.1 → m₁ q = m₂ q) :
    candSet x m₁ j = candSet x m₂ j := by
  ext pos
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun q hq1 hq2 => (h q hq1).symm ▸ h2 q hq1 hq2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun q hq1 hq2 => (h q hq1) ▸ h2 q hq1 hq2, h3⟩

/-- Independence factorization for functions invariant under coordinates `2*j` and `2*j + 1`. -/
lemma sum_maskWeight_pair_mul {n : ℕ} (s : ℝ) (j : Fin n) (g : (Fin (2 * n) → Bool) → ℝ)
    (hg : ∀ m₁ m₂ : Fin (2 * n) → Bool,
      (∀ q : Fin (2 * n), 2 * j.1 + 1 < q.1 → m₁ q = m₂ q) → g m₁ = g m₂) :
    (∑ m : Fin (2 * n) → Bool,
        if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
        then maskWeight s m * g m else 0) =
      s ^ 2 * ∑ m : Fin (2 * n) → Bool, maskWeight s m * g m := by
  let p0 : Fin (2 * n) := ⟨2 * j.1, by omega⟩
  let p1 : Fin (2 * n) := ⟨2 * j.1 + 1, by omega⟩
  have hne : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
  -- Group all masks by setting coordinates p0, p1 to false: `clearPair m`
  let clearPair : (Fin (2 * n) → Bool) → (Fin (2 * n) → Bool) :=
    fun m => Function.update (Function.update m p0 false) p1 false
  have hg_clear : ∀ m, g m = g (clearPair m) := fun m =>
    hg m (clearPair m) fun q hq => by
      have hq0 : q ≠ p0 := by intro h; subst h; simp [p0] at hq
      have hq1 : q ≠ p1 := by intro h; subst h; simp [p1] at hq
      simp [clearPair, Function.update, hq0, hq1]
  -- Equivalence splitting coordinates (p0, p1) from the remaining coordinates
  let setPair : (Fin (2 * n) → Bool) → Bool → Bool → (Fin (2 * n) → Bool) :=
    fun m b0 b1 => Function.update (Function.update m p0 b0) p1 b1
  have hwt_set : ∀ m b0 b1,
      maskWeight s (setPair (clearPair m) b0 b1) =
        (if b0 then s else 1 - s) * (if b1 then s else 1 - s) *
          (∏ q ∈ (Finset.univ.erase p0).erase p1, if m q then s else 1 - s) := by
    intro m b0 b1
    unfold maskWeight
    have hp1_mem : p1 ∈ (Finset.univ : Finset (Fin (2 * n))) := Finset.mem_univ p1
    have hp0_mem : p0 ∈ (Finset.univ : Finset (Fin (2 * n))).erase p1 :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p0⟩
    rw [← Finset.mul_prod_erase _ _ hp1_mem, ← Finset.mul_prod_erase _ _ hp0_mem]
    have hval1 : setPair (clearPair m) b0 b1 p1 = b1 := by simp [setPair]
    have hval0 : setPair (clearPair m) b0 b1 p0 = b0 := by simp [setPair, hne]
    rw [hval1, hval0]
    have hprod : (∏ q ∈ (Finset.univ.erase p1).erase p0,
        if setPair (clearPair m) b0 b1 q then s else 1 - s) =
        ∏ q ∈ (Finset.univ.erase p0).erase p1, if m q then s else 1 - s := by
      rw [Finset.erase_right_comm]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq1 : q ≠ p1 := (Finset.mem_erase.mp hq).1
      have hq0 : q ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [setPair, clearPair, hq0, hq1]
    rw [hprod]
    ring
  -- Sum over all masks m with clearPair m = m₀
  let S0 := Finset.univ.filter fun m : Fin (2 * n) → Bool => m p0 = false ∧ m p1 = false
  have hpart_rhs : (∑ m : Fin (2 * n) → Bool, maskWeight s m * g m) =
      ∑ m₀ ∈ S0, (∏ q ∈ (Finset.univ.erase p0).erase p1, if m₀ q then s else 1 - s) * g m₀ := by
    have hbij : ∀ m₀ ∈ S0,
        (∑ b0 : Bool, ∑ b1 : Bool,
            maskWeight s (setPair m₀ b0 b1) * g (setPair m₀ b0 b1)) =
          (∏ q ∈ (Finset.univ.erase p0).erase p1, if m₀ q then s else 1 - s) * g m₀ := by
      intro m₀ hm₀
      have hm₀_eq : clearPair m₀ = m₀ := by
        have h01 := (Finset.mem_filter.mp hm₀).2
        funext q
        by_cases hq1 : q = p1
        · subst hq1; simp [clearPair, h01.2]
        · by_cases hq0 : q = p0
          · subst hq0; simp [clearPair, hq1, h01.1]
          · simp [clearPair, hq0, hq1]
      have hterm : ∀ b0 b1 : Bool,
          maskWeight s (setPair m₀ b0 b1) * g (setPair m₀ b0 b1) =
            (if b0 then s else 1 - s) * (if b1 then s else 1 - s) *
              ((∏ q ∈ (Finset.univ.erase p0).erase p1, if m₀ q then s else 1 - s) * g m₀) := by
        intro b0 b1
        have hwt := hwt_set m₀ b0 b1
        rw [hm₀_eq] at hwt
        have hg_eq : g (setPair m₀ b0 b1) = g m₀ := by
          rw [hg_clear (setPair m₀ b0 b1), ← hm₀_eq]
          congr 1
          funext q
          by_cases hq1 : q = p1
          · subst hq1; simp [clearPair, setPair]
          · by_cases hq0 : q = p0
            · subst hq0; simp [clearPair, setPair, hq1]
            · simp [clearPair, setPair, hq0, hq1]
        rw [hwt, hg_eq]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      simp
      ring
    rw [← Finset.sum_congr rfl hbij]
    -- Bijection (S0 × Bool × Bool) ↔ (Fin (2*n) → Bool)
    have hsplit : (∑ m : Fin (2 * n) → Bool, maskWeight s m * g m) =
        ∑ m₀ ∈ S0, ∑ m : Fin (2 * n) → Bool,
          if clearPair m = m₀ then maskWeight s m * g m else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmem : clearPair m ∈ S0 := by
        simp [S0, clearPair, hne]
      rw [Finset.sum_ite_eq S0 (clearPair m)]
      simp [hmem]
    rw [hsplit]
    refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
    have h01 := (Finset.mem_filter.mp hm₀).2
    have hinner : (∑ m : Fin (2 * n) → Bool,
          if clearPair m = m₀ then maskWeight s m * g m else 0) =
        ∑ b0 : Bool, ∑ b1 : Bool, maskWeight s (setPair m₀ b0 b1) * g (setPair m₀ b0 b1) := by
      -- Only the 4 masks setPair m₀ b0 b1 have clearPair m = m₀
      have hchar : ∀ m, clearPair m = m₀ ↔ m = setPair m₀ (m p0) (m p1) := by
        intro m
        constructor
        · intro hc
          funext q
          by_cases hq1 : q = p1
          · subst hq1; simp [setPair]
          · by_cases hq0 : q = p0
            · subst hq0; simp [setPair, hq1]
            · have := congrFun hc q
              simp [clearPair, setPair, hq0, hq1] at this ⊢
              exact this
        · intro hm
          funext q
          by_cases hq1 : q = p1
          · subst hq1; simp [clearPair, h01.2]
          · by_cases hq0 : q = p0
            · subst hq0; simp [clearPair, hq1, h01.1]
            · rw [hm]; simp [clearPair, setPair, hq0, hq1]
      have hsum4 : (∑ b0 : Bool, ∑ b1 : Bool,
            maskWeight s (setPair m₀ b0 b1) * g (setPair m₀ b0 b1)) =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ m : Fin (2 * n) → Bool,
            if m = setPair m₀ b0 b1 then maskWeight s m * g m else 0 := by
        refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
        simp
      have hswap : (∑ m : Fin (2 * n) → Bool, ∑ b0 : Bool, ∑ b1 : Bool,
            if m = setPair m₀ b0 b1 then maskWeight s m * g m else 0) =
          ∑ m : Fin (2 * n) → Bool,
            if clearPair m = m₀ then maskWeight s m * g m else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hc : clearPair m = m₀
        · have hm_eq := (hchar m).mp hc
          simp only [hc, ↓reduceIte]
          have huniq : ∀ b0 b1 : Bool, m = setPair m₀ b0 b1 ↔ b0 = m p0 ∧ b1 = m p1 := by
            intro b0 b1
            constructor
            · intro h
              have h0 := congrFun h p0
              have h1 := congrFun h p1
              simp [setPair, hne] at h0 h1
              exact ⟨h0.symm, h1.symm⟩
            · rintro ⟨rfl, rfl⟩; exact hm_eq
          simp_rw [huniq]
          cases m p0 <;> cases m p1 <;> simp
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun b1 _ => ?_
          have hne_m : m ≠ setPair m₀ b0 b1 := by
            intro h
            apply hc
            rw [hchar m]
            have h0 := congrFun h p0
            have h1 := congrFun h p1
            simp [setPair, hne] at h0 h1
            rwa [h0, h1]
          simp [hne_m]
      have h3swap : (∑ m : Fin (2 * n) → Bool, ∑ b0 : Bool, ∑ b1 : Bool,
            if m = setPair m₀ b0 b1 then maskWeight s m * g m else 0) =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ m : Fin (2 * n) → Bool,
            if m = setPair m₀ b0 b1 then maskWeight s m * g m else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b0 _ => Finset.sum_comm
      exact hswap.symm.trans (h3swap.trans hsum4.symm)
    exact hinner
  have hpart_lhs : (∑ m : Fin (2 * n) → Bool,
        if m p0 = true ∧ m p1 = true then maskWeight s m * g m else 0) =
      s ^ 2 * ∑ m₀ ∈ S0,
        (∏ q ∈ (Finset.univ.erase p0).erase p1, if m₀ q then s else 1 - s) * g m₀ := by
    rw [Finset.mul_sum]
    have hsplit : (∑ m : Fin (2 * n) → Bool,
          if m p0 = true ∧ m p1 = true then maskWeight s m * g m else 0) =
        ∑ m₀ ∈ S0, ∑ m : Fin (2 * n) → Bool,
          if clearPair m = m₀ then
            (if m p0 = true ∧ m p1 = true then maskWeight s m * g m else 0)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmem : clearPair m ∈ S0 := by simp [S0, clearPair, hne]
      rw [Finset.sum_ite_eq S0 (clearPair m)]
      simp [hmem]
    rw [hsplit]
    refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
    have h01 := (Finset.mem_filter.mp hm₀).2
    have hm₀_eq : clearPair m₀ = m₀ := by
      funext q
      by_cases hq1 : q = p1
      · subst hq1; simp [clearPair, h01.2]
      · by_cases hq0 : q = p0
        · subst hq0; simp [clearPair, hq1, h01.1]
        · simp [clearPair, hq0, hq1]
    have hchar : ∀ m, (clearPair m = m₀ ∧ m p0 = true ∧ m p1 = true) ↔ m = setPair m₀ true true := by
      intro m
      constructor
      · rintro ⟨hc, hp0, hp1⟩
        funext q
        by_cases hq1 : q = p1
        · subst hq1; simp [setPair, hp1]
        · by_cases hq0 : q = p0
          · subst hq0; simp [setPair, hq1, hp0]
          · have := congrFun hc q
            simp [clearPair, setPair, hq0, hq1] at this ⊢
            exact this
      · intro hm
        refine ⟨?_, ?_, ?_⟩
        · funext q
          by_cases hq1 : q = p1
          · subst hq1; simp [clearPair, h01.2]
          · by_cases hq0 : q = p0
            · subst hq0; simp [clearPair, hq1, h01.1]
            · rw [hm]; simp [clearPair, setPair, hq0, hq1]
        · rw [hm]; simp [setPair, hne]
        · rw [hm]; simp [setPair]
    have hterm_eq : ∀ m,
        (if clearPair m = m₀ then
          (if m p0 = true ∧ m p1 = true then maskWeight s m * g m else 0)
         else 0) =
        if m = setPair m₀ true true then maskWeight s m * g m else 0 := by
      intro m
      by_cases hc : clearPair m = m₀ ∧ m p0 = true ∧ m p1 = true
      · have hm := (hchar m).mp hc
        simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte]
        rw [hm]; simp
      · have hne' : m ≠ setPair m₀ true true := fun h => hc ((hchar m).mpr h)
        by_cases h1 : clearPair m = m₀
        · have h2 : ¬ (m p0 = true ∧ m p1 = true) := fun h => hc ⟨h1, h⟩
          simp [h1, h2, hne']
        · simp [h1, hne']
    simp_rw [hterm_eq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hwt := hwt_set m₀ true true
    rw [hm₀_eq] at hwt
    have hg_eq : g (setPair m₀ true true) = g m₀ := by
      rw [hg_clear (setPair m₀ true true), ← hm₀_eq]
      congr 1
      funext q
      by_cases hq1 : q = p1
      · subst hq1; simp [clearPair, setPair]
      · by_cases hq0 : q = p0
        · subst hq0; simp [clearPair, setPair, hq1]
        · simp [clearPair, setPair, hq0, hq1]
    rw [hwt, hg_eq]
    simp only [↓reduceIte]
    ring
  rw [hpart_lhs, hpart_rhs]

/-- Positions in `Fin n` where `x` takes value `b`, in strictly increasing order. -/
def bitOccs {n : ℕ} (x : Fin n → Bool) (b : Bool) : List (Fin n) :=
  (List.finRange n).filter (fun r => decide (x r = b))

lemma pairwise_lt_bitOccs {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (bitOccs x b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

lemma mem_bitOccs {n : ℕ} (x : Fin n → Bool) (b : Bool) (r : Fin n) :
    r ∈ bitOccs x b ↔ x r = b := by
  simp [bitOccs]

/-- Pure gap-sum telescoping bound: for any sequence `f : ℕ → ℝ` bounded in `[0, n]`,
`∑_{ℓ < a - k} (f (ℓ + k) - f ℓ) ≤ k * n`. -/
lemma sum_gap_le_mul {a k : ℕ} {n : ℝ} (hn : 0 ≤ n) (f : ℕ → ℝ)
    (hf : ∀ i < a, 0 ≤ f i ∧ f i ≤ n) :
    (∑ ℓ ∈ Finset.range (a - k), (f (ℓ + k) - f ℓ)) ≤ (k : ℝ) * n := by
  by_cases hka : k ≤ a
  · have hsplit1 : (∑ i ∈ Finset.range a, f i) =
        (∑ ℓ ∈ Finset.range (a - k), f ℓ) + ∑ j ∈ Finset.range k, f (a - k + j) := by
      have ha : a - k + k = a := Nat.sub_add_cancel hka
      conv_lhs => rw [← ha]
      exact Finset.sum_range_add f (a - k) k
    have hsplit2 : (∑ i ∈ Finset.range a, f i) =
        (∑ j ∈ Finset.range k, f j) + ∑ ℓ ∈ Finset.range (a - k), f (k + ℓ) := by
      have ha : k + (a - k) = a := Nat.add_sub_of_le hka
      conv_lhs => rw [← ha]
      exact Finset.sum_range_add f k (a - k)
    have hcomm : (∑ ℓ ∈ Finset.range (a - k), f (ℓ + k)) =
        ∑ ℓ ∈ Finset.range (a - k), f (k + ℓ) :=
      Finset.sum_congr rfl fun ℓ _ => by rw [Nat.add_comm]
    have hdiff : (∑ ℓ ∈ Finset.range (a - k), (f (ℓ + k) - f ℓ)) =
        (∑ j ∈ Finset.range k, f (a - k + j)) - ∑ j ∈ Finset.range k, f j := by
      rw [Finset.sum_sub_distrib, hcomm]
      linarith
    rw [hdiff]
    have hhi : (∑ j ∈ Finset.range k, f (a - k + j)) ≤ (k : ℝ) * n := by
      calc (∑ j ∈ Finset.range k, f (a - k + j))
          ≤ ∑ _j ∈ Finset.range k, n :=
            Finset.sum_le_sum fun j hj => (hf (a - k + j) (by have := Finset.mem_range.mp hj; omega)).2
        _ = (k : ℝ) * n := by simp
    have hlo : 0 ≤ ∑ j ∈ Finset.range k, f j :=
      Finset.sum_nonneg fun j hj => (hf j (by have := Finset.mem_range.mp hj; omega)).1
    linarith
  · have h0 : a - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hka)
    rw [h0, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg k) hn

/-- Even-tail combinatorial bound for `candCount`:
for `n ≥ 1`, `s ∈ (0, 1)`, `x : Fin n → Bool`, and `k ≥ 1`,
`(1/n) ∑ j, Pr(candCount x · j ≤ 2k) ≤ (4s + 2/n) * k`. -/
lemma candCount_even_tail {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin n → Bool) (k : ℕ) (hk : 1 ≤ k) :
    (∑ jm : Fin n × (Fin (2 * n) → Bool),
        if candCount x jm.2 jm.1 ≤ 2 * k then (1 / (n : ℝ)) * maskWeight s jm.2 else 0) ≤
      (4 * s + 2 / (n : ℝ)) * (k : ℝ) := by
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Pull out 1/n and sum over j : Fin n
  have hpull : (∑ jm : Fin n × (Fin (2 * n) → Bool),
        if candCount x jm.2 jm.1 ≤ 2 * k then (1 / (n : ℝ)) * maskWeight s jm.2 else 0) =
      (1 / (n : ℝ)) * ∑ j : Fin n,
        ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hpull]
  -- Suffices to show ∑ j, Pr(candCount ≤ 2k | J = j) ≤ (4 * s * n + 2) * k
  suffices hsum : (∑ j : Fin n,
        ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0) ≤
      (4 * s * (n : ℝ) + 2) * (k : ℝ) by
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hn_pos.le)
    have hrhs : (1 / (n : ℝ)) * ((4 * s * (n : ℝ) + 2) * (k : ℝ)) =
        (4 * s + 2 / (n : ℝ)) * (k : ℝ) := by
      field_simp
    linarith
  -- Partition Fin n by x j = false vs x j = true, then sum over bitOccs x b
  have hbit_bound : ∀ b : Bool,
      (∑ j ∈ (bitOccs x b).toFinset,
          ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0) ≤
        2 * s * (k : ℝ) * (n : ℝ) + (k : ℝ) := by
    intro b
    let L := bitOccs x b
    let a := L.length
    have hpw : L.Pairwise (· < ·) := pairwise_lt_bitOccs x b
    have hnd : L.Nodup := hpw.imp ne_of_lt
    have hlt_get : ∀ {i₁ i₂ : ℕ} (h1 : i₁ < a) (h2 : i₂ < a), i₁ < i₂ → L[i₁] < L[i₂] := by
      intro i₁ i₂ h1 h2 h12
      exact (List.pairwise_iff_getElem.mp hpw) i₁ i₂ h1 h2 h12
    -- Rewrite sum over L.toFinset as sum over ℓ ∈ Finset.range a
    have hsum_range : (∑ j ∈ L.toFinset,
          ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0) =
        ∑ ℓ ∈ Finset.range a,
          if hℓ : ℓ < a then
            ∑ m : Fin (2 * n) → Bool, if candCount x m L[ℓ] ≤ 2 * k then maskWeight s m else 0
          else 0 := by
      rw [List.sum_toFinset (fun j =>
        ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0) hnd]
      have hlist : (L.map fun j =>
            ∑ m : Fin (2 * n) → Bool, if candCount x m j ≤ 2 * k then maskWeight s m else 0).sum =
          ∑ ℓ ∈ Finset.range a,
            if hℓ : ℓ < a then
              ∑ m : Fin (2 * n) → Bool, if candCount x m L[ℓ] ≤ 2 * k then maskWeight s m else 0
            else 0 := by
        rw [Finset.sum_range]
        have hget : (∑ ℓ : Fin a,
              if hℓ : ℓ.1 < a then
                ∑ m : Fin (2 * n) → Bool, if candCount x m L[ℓ.1] ≤ 2 * k then maskWeight s m else 0
              else 0) =
            ∑ ℓ : Fin a,
              ∑ m : Fin (2 * n) → Bool, if candCount x m L[ℓ.1] ≤ 2 * k then maskWeight s m else 0 :=
          Finset.sum_congr rfl fun ℓ _ => by simp [ℓ.2]
        rw [hget, ← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [a]
        · intro i h1 h2; simp
      exact hlist
    rw [hsum_range]
    -- Bound each term ℓ < a:
    -- if ℓ < a - k, bound by 2 * s * (L[ℓ + k] - L[ℓ]); else bound by 1
    have hterm_le : ∀ ℓ ∈ Finset.range a,
        (if hℓ : ℓ < a then
          ∑ m : Fin (2 * n) → Bool, if candCount x m L[ℓ] ≤ 2 * k then maskWeight s m else 0
         else 0) ≤
        if hℓk : ℓ + k < a then
          2 * s * ((L[ℓ + k].1 : ℝ) - (L[ℓ].1 : ℝ))
        else 1 := by
      intro ℓ hℓ_mem
      have hℓ : ℓ < a := Finset.mem_range.mp hℓ_mem
      simp only [hℓ, ↓reduceDIte]
      by_cases hℓk : ℓ + k < a
      · simp only [hℓk, ↓reduceDIte]
        set j := L[ℓ]
        set j' := L[ℓ + k]
        have hjj' : j < j' := hlt_get hℓ hℓk (by omega)
        -- If candCount x m j ≤ 2*k, then some q ∈ (2*j+1, 2*j'+1] must have m q = true
        let W : Finset (Fin (2 * n)) :=
          Finset.univ.filter fun q : Fin (2 * n) => 2 * j.1 + 1 < q.1 ∧ q.1 ≤ 2 * j'.1 + 1
        have hhit : ∀ m : Fin (2 * n) → Bool,
            candCount x m j ≤ 2 * k → ∃ q ∈ W, m q = true := by
          intro m hle
          by_contra hnone
          push Not at hnone
          have hall_false : ∀ q : Fin (2 * n), 2 * j.1 + 1 < q.1 → q.1 ≤ 2 * j'.1 + 1 →
              m q = false := by
            intro q hq1 hq2
            have hmemW : q ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2⟩
            exact Bool.eq_false_iff.mpr (hnone q hmemW)
          -- Construct an injection Fin (1 + 2*k) → candSet x m j
          let emb : Fin (1 + 2 * k) → Fin (2 * n) := fun t =>
            if ht0 : t.1 = 0 then ⟨2 * j.1 + 1, by omega⟩
            else
              let u := (t.1 - 1) / 2
              have hu : ℓ + 1 + u < a := by omega
              if (t.1 - 1) % 2 = 0 then ⟨2 * (L[ℓ + 1 + u]).1, by omega⟩
              else ⟨2 * (L[ℓ + 1 + u]).1 + 1, by omega⟩
          have hemb_mem : ∀ t : Fin (1 + 2 * k), emb t ∈ candSet x m j := by
            intro t
            simp only [emb]
            by_cases ht0 : t.1 = 0
            · simp only [ht0, ↓reduceDIte]; exact self_mem_candSet x m j
            · simp only [ht0, ↓reduceDIte]
              have hu : ℓ + 1 + (t.1 - 1) / 2 < a := by omega
              have hju : j.1 < (L[ℓ + 1 + (t.1 - 1) / 2]).1 := hlt_get hℓ hu (by omega)
              have huj' : (L[ℓ + 1 + (t.1 - 1) / 2]).1 ≤ j'.1 := by
                by_cases heq : ℓ + 1 + (t.1 - 1) / 2 = ℓ + k
                · simp [j', heq]
                · exact le_of_lt (hlt_get hu hℓk (by omega))
              have hx_eq : x L[ℓ + 1 + (t.1 - 1) / 2] = x j := by
                have hmem1 : L[ℓ + 1 + (t.1 - 1) / 2] ∈ bitOccs x b := List.getElem_mem hu
                have hmem2 : j ∈ bitOccs x b := List.getElem_mem hℓ
                rw [(mem_bitOccs x b _).mp hmem1, (mem_bitOccs x b _).mp hmem2]
              split_ifs
              · simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨by show 2 * j.1 + 1 ≤ 2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1; omega,
                  fun q hq1 hq2 => hall_false q hq1 (by omega), ?_⟩
                unfold doubleWord
                have hdiv : (⟨(2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1) / 2, by omega⟩ : Fin n) =
                    L[ℓ + 1 + (t.1 - 1) / 2] := by
                  ext; simp
                change x ⟨(2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1) / 2, _⟩ = x j
                rwa [hdiv]
              · simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨by show 2 * j.1 + 1 ≤ 2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1 + 1; omega,
                  fun q hq1 hq2 => hall_false q hq1 (by omega), ?_⟩
                unfold doubleWord
                have hdiv : (⟨(2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1 + 1) / 2, by omega⟩ : Fin n) =
                    L[ℓ + 1 + (t.1 - 1) / 2] := by
                  ext; simp; omega
                change x ⟨(2 * (L[ℓ + 1 + (t.1 - 1) / 2]).1 + 1) / 2, _⟩ = x j
                rwa [hdiv]
          have hemb_val : ∀ t : Fin (1 + 2 * k),
              (emb t).1 =
                if ht0 : t.1 = 0 then 2 * j.1 + 1
                else
                  let u := (t.1 - 1) / 2
                  have hu : ℓ + 1 + u < a := by omega
                  if (t.1 - 1) % 2 = 0 then 2 * (L[ℓ + 1 + u]).1
                  else 2 * (L[ℓ + 1 + u]).1 + 1 := by
            intro t
            simp only [emb]
            split_ifs <;> rfl
          have hemb_inj : Function.Injective emb := by
            intro t₁ t₂ h
            have hv := congrArg Fin.val h
            rw [hemb_val t₁, hemb_val t₂] at hv
            by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
            · ext; omega
            · exfalso
              simp only [h1, h2, ↓reduceDIte] at hv
              have hu₂ : ℓ + 1 + (t₂.1 - 1) / 2 < a := by omega
              have hju₂ : j.1 < (L[ℓ + 1 + (t₂.1 - 1) / 2]).1 := hlt_get hℓ hu₂ (by omega)
              split_ifs at hv <;> omega
            · exfalso
              simp only [h1, h2, ↓reduceDIte] at hv
              have hu₁ : ℓ + 1 + (t₁.1 - 1) / 2 < a := by omega
              have hju₁ : j.1 < (L[ℓ + 1 + (t₁.1 - 1) / 2]).1 := hlt_get hℓ hu₁ (by omega)
              split_ifs at hv <;> omega
            · simp only [h1, h2, ↓reduceDIte] at hv
              have hu₁ : ℓ + 1 + (t₁.1 - 1) / 2 < a := by omega
              have hu₂ : ℓ + 1 + (t₂.1 - 1) / 2 < a := by omega
              have hL_inj : ∀ {p q : ℕ} (hp : p < a) (hq : q < a), L[p].1 = L[q].1 → p = q := by
                intro p q hp hq hpq
                rcases lt_trichotomy p q with hlt | rfl | hgt
                · exfalso; have : L[p].1 < L[q].1 := hlt_get hp hq hlt; omega
                · rfl
                · exfalso; have : L[q].1 < L[p].1 := hlt_get hq hp hgt; omega
              by_cases hp1 : (t₁.1 - 1) % 2 = 0 <;> by_cases hp2 : (t₂.1 - 1) % 2 = 0
              · simp only [hp1, hp2, ↓reduceIte] at hv
                have hLu : (L[ℓ + 1 + (t₁.1 - 1) / 2]).1 = (L[ℓ + 1 + (t₂.1 - 1) / 2]).1 := by omega
                have hequ := hL_inj hu₁ hu₂ hLu
                ext; omega
              · simp only [hp1, hp2, ↓reduceIte] at hv; omega
              · simp only [hp1, hp2, ↓reduceIte] at hv; omega
              · simp only [hp1, hp2, ↓reduceIte] at hv
                have hLu : (L[ℓ + 1 + (t₁.1 - 1) / 2]).1 = (L[ℓ + 1 + (t₂.1 - 1) / 2]).1 := by omega
                have hequ := hL_inj hu₁ hu₂ hLu
                ext; omega
          have hcard_ge : 1 + 2 * k ≤ candCount x m j := by
            unfold candCount
            calc 1 + 2 * k = (Finset.univ : Finset (Fin (1 + 2 * k))).card := (Fintype.card_fin _).symm
              _ = (Finset.univ.image emb).card :=
                (Finset.card_image_of_injective _ hemb_inj).symm
              _ ≤ (candSet x m j).card := Finset.card_le_card fun pos hpos => by
                rcases Finset.mem_image.mp hpos with ⟨t, _, rfl⟩
                exact hemb_mem t
          omega
        -- Union bound over W
        have hunion : (∑ m : Fin (2 * n) → Bool,
              if candCount x m j ≤ 2 * k then maskWeight s m else 0) ≤
            ∑ q ∈ W, ∑ m : Fin (2 * n) → Bool, if m q = true then maskWeight s m else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hle : candCount x m j ≤ 2 * k
          · simp only [hle, ↓reduceIte]
            rcases hhit m hle with ⟨q₀, hq₀W, hq₀⟩
            calc maskWeight s m
                = (if m q₀ = true then maskWeight s m else 0) := by simp [hq₀]
              _ ≤ ∑ q ∈ W, if m q = true then maskWeight s m else 0 :=
                Finset.single_le_sum (f := fun q => if m q = true then maskWeight s m else 0)
                  (fun q _ => by split_ifs <;> [exact maskWeight_nonneg hs_mem m; exact le_rfl]) hq₀W
          · simp only [hle, ↓reduceIte]
            exact Finset.sum_nonneg fun q _ => by
              split_ifs <;> [exact maskWeight_nonneg hs_mem m; exact le_rfl]
        have hW_card : W.card = 2 * (j'.1 - j.1) := by
          let f : Fin (2 * (j'.1 - j.1)) → Fin (2 * n) := fun t => ⟨2 * j.1 + 2 + t.1, by omega⟩
          have hW_eq : W = Finset.univ.image f := by
            ext q
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hq1, hq2⟩
              refine ⟨⟨q.1 - (2 * j.1 + 2), by omega⟩, ?_⟩
              ext; dsimp [f]; omega
            · rintro ⟨t, rfl⟩
              dsimp [f]; omega
          rw [hW_eq, Finset.card_image_of_injective _ (fun t₁ t₂ h => by
            have := congrArg Fin.val h; dsimp [f] at this; ext; omega), Finset.card_univ, Fintype.card_fin]
        calc (∑ m : Fin (2 * n) → Bool,
                if candCount x m j ≤ 2 * k then maskWeight s m else 0)
            ≤ ∑ q ∈ W, ∑ m : Fin (2 * n) → Bool, if m q = true then maskWeight s m else 0 := hunion
          _ = (W.card : ℝ) * s := by simp [sum_maskWeight_indicator]
          _ = 2 * s * ((j'.1 : ℝ) - (j.1 : ℝ)) := by
            rw [hW_card]
            have hle_val : j.1 ≤ j'.1 := le_of_lt hjj'
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle_val]
            ring
      · simp only [hℓk, ↓reduceDIte]
        calc (∑ m : Fin (2 * n) → Bool,
                if candCount x m L[ℓ] ≤ 2 * k then maskWeight s m else 0)
            ≤ ∑ m : Fin (2 * n) → Bool, maskWeight s m :=
              Finset.sum_le_sum fun m _ => by
                split_ifs <;> [exact le_rfl; exact maskWeight_nonneg hs_mem m]
          _ = 1 := sum_maskWeight (2 * n) s
    -- Sum hterm_le over ℓ ∈ Finset.range a
    have h1 := Finset.sum_le_sum hterm_le
    -- Split Finset.range a into range (a - k) and tail of length min a k ≤ k
    let fval : ℕ → ℝ := fun i => if hi : i < a then (L[i].1 : ℝ) else 0
    have hfval : ∀ i < a, 0 ≤ fval i ∧ fval i ≤ (n : ℝ) := by
      intro i hi
      simp only [fval, hi, ↓reduceDIte]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast le_of_lt (L[i].2)⟩
    have hrew_fval : (∑ ℓ ∈ Finset.range a,
          if hℓk : ℓ + k < a then 2 * s * ((L[ℓ + k].1 : ℝ) - (L[ℓ].1 : ℝ)) else 1) =
        ∑ ℓ ∈ Finset.range a,
          if ℓ + k < a then 2 * s * (fval (ℓ + k) - fval ℓ) else 1 := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hℓk : ℓ + k < a
      · have hℓ : ℓ < a := by omega
        simp only [hℓk, ↓reduceDIte, ↓reduceIte, fval, hℓ]
      · simp [hℓk]
    have hsplit_rhs : (∑ ℓ ∈ Finset.range a,
          if hℓk : ℓ + k < a then 2 * s * ((L[ℓ + k].1 : ℝ) - (L[ℓ].1 : ℝ)) else 1) ≤
        2 * s * (k : ℝ) * (n : ℝ) + (k : ℝ) := by
      rw [hrew_fval]
      have hs0 : 0 < s := hs.1
      by_cases hka : k ≤ a
      · have ha_eq : a - k + k = a := Nat.sub_add_cancel hka
        have hsp := Finset.sum_range_add
          (fun ℓ => if ℓ + k < a then 2 * s * (fval (ℓ + k) - fval ℓ) else 1) (a - k) k
        rw [ha_eq] at hsp
        rw [hsp]
        have hhead : (∑ ℓ ∈ Finset.range (a - k),
              if ℓ + k < a then 2 * s * (fval (ℓ + k) - fval ℓ) else 1) =
            2 * s * ∑ ℓ ∈ Finset.range (a - k), (fval (ℓ + k) - fval ℓ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          have hℓ' : ℓ + k < a := by have := Finset.mem_range.mp hℓ; omega
          simp [hℓ']
        have htail_sum : (∑ t ∈ Finset.range k,
              if a - k + t + k < a then 2 * s * (fval (a - k + t + k) - fval (a - k + t)) else 1) =
            (k : ℝ) := by
          have hzero : ∀ t ∈ Finset.range k,
              (if a - k + t + k < a then 2 * s * (fval (a - k + t + k) - fval (a - k + t)) else 1) =
                (1 : ℝ) := fun t _ => by
            have hnot : ¬ (a - k + t + k < a) := by omega
            simp [hnot]
          rw [Finset.sum_congr rfl hzero]; simp
        rw [hhead, htail_sum]
        have hgap := sum_gap_le_mul (a := a) (k := k) hn_pos.le fval hfval
        have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * s)
        linarith
      · have hzero : ∀ ℓ ∈ Finset.range a,
            (if ℓ + k < a then 2 * s * (fval (ℓ + k) - fval ℓ) else 1) = (1 : ℝ) := by
          intro ℓ _
          have hnot : ¬ (ℓ + k < a) := by omega
          simp [hnot]
        rw [Finset.sum_congr rfl hzero]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hak : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_ge hka
        have hnonneg : 0 ≤ 2 * s * (k : ℝ) * (n : ℝ) := by positivity
        linarith
    linarith
  -- Partition Finset.univ : Finset (Fin n) into (bitOccs x false).toFinset ∪ (bitOccs x true).toFinset
  have hunion : (Finset.univ : Finset (Fin n)) =
      (bitOccs x false).toFinset ∪ (bitOccs x true).toFinset := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, mem_bitOccs, true_iff]
    cases x j <;> simp
  have hdisj : Disjoint (bitOccs x false).toFinset (bitOccs x true).toFinset := by
    rw [Finset.disjoint_left]
    intro j hf ht
    rw [List.mem_toFinset, mem_bitOccs] at hf ht
    rw [hf] at ht; simp at ht
  rw [hunion, Finset.sum_union hdisj]
  linarith [hbit_bound false, hbit_bound true]

/-- Expected candidate-set log lower bound for every fixed input word `x : Fin n → Bool` (`n ≥ 1`):
`log₂ (2 / (e * (4s + 2/n))) ≤ (1/n) ∑ j, ∑ m, maskWeight s m * log₂ (candCount x m j)`. -/
lemma expected_logb_candCount_ge {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin n → Bool) :
    Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) ≤
      (1 / (n : ℝ)) * ∑ j : Fin n,
        ∑ m : Fin (2 * n) → Bool, maskWeight s m * Real.logb 2 (candCount x m j : ℝ) := by
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let w : Fin n × (Fin (2 * n) → Bool) → ℝ := fun jm => (1 / (n : ℝ)) * maskWeight s jm.2
  have hw : IsDist w := by
    refine ⟨fun jm => mul_nonneg (div_nonneg zero_le_one hn_pos.le) (maskWeight_nonneg hs_mem jm.2), ?_⟩
    simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, sum_maskWeight, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hs0 : 0 < s := hs.1
  have hα : 0 < 4 * s + 2 / (n : ℝ) := by positivity
  have hle := expected_logb_ge_of_even_tail w hw
    (fun jm => candCount x jm.2 jm.1)
    (fun jm => one_le_candCount x jm.2 jm.1)
    hα
    (fun k hk => candCount_even_tail hn hs x k hk)
  have hrhs : (∑ jm : Fin n × (Fin (2 * n) → Bool), w jm * Real.logb 2 (candCount x jm.2 jm.1 : ℝ)) =
      (1 / (n : ℝ)) * ∑ j : Fin n,
        ∑ m : Fin (2 * n) → Bool, maskWeight s m * Real.logb 2 (candCount x m j : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [w]; ring
  linarith

end ShannonInvestigations.HighDeletionLimit
