import ShannonInvestigations.CubicDeletion.CollisionRemainder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Pure-Discrete `ℓ²(ℤ)` Sub-`1/4` Engine (`SI-07b`) & `SI-07c` Glue Lemmas

Completes the pure-discrete `ℓ²(ℤ)` strictly sub-`1/4` upper-bound engine
(`DiscreteSubQuarterEngineProp`) and provides the two pure-discrete finite-horizon
bridge lemmas for `SI-07c` (`EndToEndSubQuarterRateProp`), with zero `MeasureTheory`,
zero continuum limits, zero `sorry`, and strict axioms `{propext, Classical.choice, Quot.sound}`:

1. **Lemma 1.4(1) (`blockMix_l2_norm_le_pureDiscrete`):** exact 3-way decomposition
   `blockMixKernel = walk + spike + coll` and symmetric rank-2 Gram norm bound on `ℓ²(ℤ)`.
2. **Lemma 1.1 (`blockMix_telescoping_bound`):** exact `δ₀` telescoping bound
   `∑' d, (M_K^b δ₀) d ≤ b * 2^K * U_K^b`.
3. **Theorem E(1) (`pure_discrete_sub_quarter_all_small_a`):** uniform finite-`a` analytic bound
   `(a / K) * log U_K + (a / K) * KL_quartic ≤ (249 / 1000) * a^3` for all `a ∈ (0, 1/500]`.
4. **Theorem E(2) (`closed_form_sub_quarter_witness`):** explicit asymptotic closed-form witness
   `< 249 / 1000`.
5. **Bundled theorem:** `discrete_sub_quarter_engine_verified : DiscreteSubQuarterEngineProp`.
6. **Two `SI-07c` glue lemmas:**
   - `trunc_collision_sum_le_blockMix_iter`
   - `trunc_blockMix_KL_le_pureDiscrete`
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators
open Filter Set

/-! ### Part 1: 3-Way Split & Symmetric Rank-2 `ℓ²(ℤ)` Norm Bound (`Lemma 1.4(1)`) -/

/-- Exact 3-way split of `transferPowBin a ap K d k` via `walkPow` and `collRemBin`. -/
lemma transferPowBin_three_way_split {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) {K : ℕ} (hK : 1 ≤ K) (d k : ℤ) :
    let ρ := 1 - a
    let ap := 1 - ρ * Real.exp θ
    let at_ := 1 - ρ * Real.exp (θ / 2)
    let κ := a * ap / at_ ^ 2
    transferPowBin a ap K d k =
      walkPow a ap K d k +
        (if d = 0 then (1 : ℝ) else 0) * walkPow a ap K 0 k +
        (if d = 0 then (2 : ℝ) else 1) *
          κ ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * collRemBin at_ K d k *
            Real.exp (θ * (k : ℝ) / 2) := by
  cases K with
  | zero => omega
  | succ K' =>
    dsimp only
    set ap := 1 - (1 - a) * Real.exp θ
    set at_ := 1 - (1 - a) * Real.exp (θ / 2)
    set κ := a * ap / at_ ^ 2
    have hT := transferPowBin_exp_tilt ha0 ha1 hrp (K' + 1) d k
    have hW := walkPow_exp_tilt ha0 ha1 hrp (K' + 1) d k
    have hW0 := walkPow_exp_tilt ha0 ha1 hrp (K' + 1) 0 k
    dsimp only at hT hW hW0
    have hsym : transferPowBin at_ at_ (K' + 1) d k =
        walkPow at_ at_ (K' + 1) d k +
          (if d = 0 then (1 : ℝ) else 0) * walkPow at_ at_ (K' + 1) 0 k +
          (if d = 0 then (2 : ℝ) else 1) * collRemBin at_ (K' + 1) d k := by
      have hcr : collRemBin at_ (K' + 1) d k =
          (∑' x : ℤ, walkKernel at_ at_ d x * transferPowBin at_ at_ K' x k) -
            walkPow at_ at_ (K' + 1) d k := rfl
      have htd : transferPowBin at_ at_ (K' + 1) d k =
          (if d = 0 then (2 : ℝ) else 1) *
            ∑' x : ℤ, walkKernel at_ at_ d x * transferPowBin at_ at_ K' x k := rfl
      rw [htd, hcr]
      by_cases hd : d = 0
      · subst hd; simp; ring
      · simp [hd]
    rw [hT, hsym, hW, hW0]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero,
        one_mul, mul_one]
      ring
    · simp only [hd, ↓reduceIte, zero_mul, add_zero, one_mul]
      ring

/-- Monotonicity of `x ↦ 2x / (1 + x^2)` on `(0, 1)`. -/
lemma bin_eigRoot_mono {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    2 * x / (1 + x ^ 2) ≤ 2 * y / (1 + y ^ 2) := by
  have hxden : 0 < 1 + x ^ 2 := by positivity
  have hyden : 0 < 1 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ hxden hyden]
  have hdiff : 2 * y * (1 + x ^ 2) - 2 * x * (1 + y ^ 2) = 2 * (y - x) * (1 - x * y) := by ring
  have h1 : 0 ≤ y - x := by linarith
  have h2 : 0 ≤ 1 - x * y := by nlinarith
  nlinarith

/-- Symmetric rank-2 `ℓ²(ℤ)` bilinear form bound:
if `‖wp‖₂² = ‖wm‖₂² = N2` and `⟨wp, wm⟩ = N0 ≥ 0`, then
`|⟨f, wp⟩⟨g, wm⟩ + ⟨f, wm⟩⟨g, wp⟩| ≤ (N2 + N0) ‖f‖₂ ‖g‖₂`. -/
lemma rank2_symm_bilinear_le {wp wm f g : ℤ → ℝ} {N2 N0 : ℝ}
    (hwp : Summable (fun d => (wp d) ^ 2))
    (hwm : Summable (fun d => (wm d) ^ 2))
    (hwp_sum : ∑' d, (wp d) ^ 2 = N2)
    (hwm_sum : ∑' d, (wm d) ^ 2 = N2)
    (hcross : ∑' d, wp d * wm d = N0)
    (hN0 : 0 ≤ N0) (hApos : 0 < N2 + N0)
    (hf : Summable (fun d => (f d) ^ 2))
    (hg : Summable (fun k => (g k) ^ 2)) :
    |(∑' d, f d * wp d) * (∑' k, g k * wm k) +
      (∑' d, f d * wm d) * (∑' k, g k * wp k)| ≤
      (N2 + N0) * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by
  let u : ℤ → ℝ := fun d => wp d + wm d
  let v : ℤ → ℝ := fun d => wp d - wm d
  have hpw := l2_mul_summable hwp hwm
  have hu2 : Summable (fun d => (u d) ^ 2) := by
    have heq : (fun d => (u d) ^ 2) = fun d => (wp d) ^ 2 + 2 * (wp d * wm d) + (wm d) ^ 2 := by
      ext d; dsimp only [u]; ring
    rw [heq]
    exact (hwp.add (hpw.mul_left 2)).add hwm
  have hv2 : Summable (fun d => (v d) ^ 2) := by
    have heq : (fun d => (v d) ^ 2) = fun d => (wp d) ^ 2 - 2 * (wp d * wm d) + (wm d) ^ 2 := by
      ext d; dsimp only [v]; ring
    rw [heq]
    exact (hwp.sub (hpw.mul_left 2)).add hwm
  have hA : ∑' d, (u d) ^ 2 = 2 * (N2 + N0) := by
    have heq : (fun d => (u d) ^ 2) = fun d => ((wp d) ^ 2 + 2 * (wp d * wm d)) + (wm d) ^ 2 := by
      ext d; dsimp only [u]; ring
    rw [heq, (hwp.add (hpw.mul_left 2)).tsum_add hwm, hwp.tsum_add (hpw.mul_left 2),
      tsum_mul_left, hwp_sum, hwm_sum, hcross]
    ring
  have hB : ∑' d, (v d) ^ 2 = 2 * (N2 - N0) := by
    have heq : (fun d => (v d) ^ 2) = fun d => ((wp d) ^ 2 - 2 * (wp d * wm d)) + (wm d) ^ 2 := by
      ext d; dsimp only [v]; ring
    rw [heq, (hwp.sub (hpw.mul_left 2)).tsum_add hwm, hwp.tsum_sub (hpw.mul_left 2),
      tsum_mul_left, hwp_sum, hwm_sum, hcross]
    ring
  have huv_orth : ∑' d, u d * v d = 0 := by
    have heq : (fun d => u d * v d) = fun d => (wp d) ^ 2 - (wm d) ^ 2 := by
      ext d; dsimp only [u, v]; ring
    rw [heq, hwp.tsum_sub hwm, hwp_sum, hwm_sum, sub_self]
  set A := ∑' d, (u d) ^ 2
  set B := ∑' d, (v d) ^ 2
  have hA0 : 0 < A := by linarith
  have hB0 : 0 ≤ B := tsum_nonneg fun d => sq_nonneg (v d)
  have hBleA : B ≤ A := by linarith
  -- Express bilinear form in orthogonal (u, v) basis
  set uf := ∑' d, f d * u d
  set vf := ∑' d, f d * v d
  set ug := ∑' k, g k * u k
  set vg := ∑' k, g k * v k
  have huf_eq : uf = (∑' d, f d * wp d) + ∑' d, f d * wm d := by
    have heq : (fun d => f d * u d) = fun d => f d * wp d + f d * wm d := by
      ext d; dsimp only [u]; ring
    rw [show uf = ∑' d, f d * u d from rfl, heq,
      (l2_mul_summable hf hwp).tsum_add (l2_mul_summable hf hwm)]
  have hvf_eq : vf = (∑' d, f d * wp d) - ∑' d, f d * wm d := by
    have heq : (fun d => f d * v d) = fun d => f d * wp d - f d * wm d := by
      ext d; dsimp only [v]; ring
    rw [show vf = ∑' d, f d * v d from rfl, heq,
      (l2_mul_summable hf hwp).tsum_sub (l2_mul_summable hf hwm)]
  have hug_eq : ug = (∑' k, g k * wp k) + ∑' k, g k * wm k := by
    have heq : (fun k => g k * u k) = fun k => g k * wp k + g k * wm k := by
      ext k; dsimp only [u]; ring
    rw [show ug = ∑' k, g k * u k from rfl, heq,
      (l2_mul_summable hg hwp).tsum_add (l2_mul_summable hg hwm)]
  have hvg_eq : vg = (∑' k, g k * wp k) - ∑' k, g k * wm k := by
    have heq : (fun k => g k * v k) = fun k => g k * wp k - g k * wm k := by
      ext k; dsimp only [v]; ring
    rw [show vg = ∑' k, g k * v k from rfl, heq,
      (l2_mul_summable hg hwp).tsum_sub (l2_mul_summable hg hwm)]
  have hident : (∑' d, f d * wp d) * (∑' k, g k * wm k) +
      (∑' d, f d * wm d) * (∑' k, g k * wp k) = (1 / 2 : ℝ) * (uf * ug - vf * vg) := by
    rw [huf_eq, hvf_eq, hug_eq, hvg_eq]; ring
  rw [hident, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  suffices hmain : |uf * ug - vf * vg| ≤ A * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) by
    rw [hA] at hmain
    linarith
  by_cases hBzero : B = 0
  · have hv0 : ∀ d : ℤ, v d = 0 := by
      intro d
      have hle : (v d) ^ 2 ≤ B := by
        simpa using hv2.sum_le_tsum {d} (fun j _ => sq_nonneg (v j))
      rw [hBzero] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hvf0 : vf = 0 := by simp [vf, hv0]
    have hvg0 : vg = 0 := by simp [vg, hv0]
    rw [hvf0, hvg0, mul_zero, sub_zero, abs_mul]
    have h1 := l2_inner_abs_le hf hu2
    have h2 := l2_inner_abs_le hg hu2
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
    calc |uf| * |ug|
        ≤ (Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt A) *
            (Real.sqrt (∑' k, (g k) ^ 2) * Real.sqrt A) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (Real.sqrt A * Real.sqrt A) *
            Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by ring
      _ = A * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by rw [hsqA]
  · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
    -- 2-vector Bessel inequality for any h ∈ ℓ²(ℤ)
    have hbessel : ∀ (h : ℤ → ℝ), Summable (fun d => (h d) ^ 2) →
        (∑' d, h d * u d) ^ 2 / A + (∑' d, h d * v d) ^ 2 / B ≤ ∑' d, (h d) ^ 2 := by
      intro h hh
      set c1 := (∑' d, h d * u d) / A
      set c2 := (∑' d, h d * v d) / B
      have hhu := l2_mul_summable hh hu2
      have hhv := l2_mul_summable hh hv2
      have huv := l2_mul_summable hu2 hv2
      have hcomb_eq : ∀ d, (h d - c1 * u d - c2 * v d) ^ 2 =
          ((h d) ^ 2 - 2 * c1 * (h d * u d) - 2 * c2 * (h d * v d)) +
            (c1 ^ 2 * (u d) ^ 2 + 2 * c1 * c2 * (u d * v d) + c2 ^ 2 * (v d) ^ 2) := by
        intro d; ring
      have hs1 : Summable (fun d => (h d) ^ 2 - 2 * c1 * (h d * u d) - 2 * c2 * (h d * v d)) :=
        (hh.sub (hhu.mul_left (2 * c1))).sub (hhv.mul_left (2 * c2))
      have hs2 : Summable (fun d => c1 ^ 2 * (u d) ^ 2 + 2 * c1 * c2 * (u d * v d) + c2 ^ 2 * (v d) ^ 2) :=
        ((hu2.mul_left (c1 ^ 2)).add (huv.mul_left (2 * c1 * c2))).add (hv2.mul_left (c2 ^ 2))
      have hnn : 0 ≤ ∑' d, (h d - c1 * u d - c2 * v d) ^ 2 := tsum_nonneg fun d => sq_nonneg _
      simp_rw [hcomb_eq] at hnn
      rw [hs1.tsum_add hs2, (hh.sub (hhu.mul_left (2 * c1))).tsum_sub (hhv.mul_left (2 * c2)),
        hh.tsum_sub (hhu.mul_left (2 * c1)),
        ((hu2.mul_left (c1 ^ 2)).add (huv.mul_left (2 * c1 * c2))).tsum_add (hv2.mul_left (c2 ^ 2)),
        (hu2.mul_left (c1 ^ 2)).tsum_add (huv.mul_left (2 * c1 * c2)),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
        huv_orth] at hnn
      have hsimp :
          ((∑' d, (h d) ^ 2) - 2 * c1 * (∑' d, h d * u d) - 2 * c2 * (∑' d, h d * v d)) +
            (c1 ^ 2 * A + 2 * c1 * c2 * 0 + c2 ^ 2 * B) =
          (∑' d, (h d) ^ 2) - (∑' d, h d * u d) ^ 2 / A - (∑' d, h d * v d) ^ 2 / B := by
        dsimp only [c1, c2]
        field_simp [hA0.ne', hBpos.ne']
        ring
      linarith
    have hbf := hbessel f hf
    have hbg := hbessel g hg
    set F := ∑' d, (f d) ^ 2
    set G := ∑' k, (g k) ^ 2
    have hF0 : 0 ≤ F := tsum_nonneg fun d => sq_nonneg _
    have hG0 : 0 ≤ G := tsum_nonneg fun k => sq_nonneg _
    -- 2D Cauchy-Schwarz on (|uf|/√A, |vf|/√B) and (|ug|/√A, |vg|/√B)
    have hcs2_sq : (|uf * ug| / A + |vf * vg| / B) ^ 2 ≤ F * G := by
      have hcs : (|uf| * |ug| / A + |vf| * |vg| / B) ^ 2 ≤
          (uf ^ 2 / A + vf ^ 2 / B) * (ug ^ 2 / A + vg ^ 2 / B) := by
        have hcross_sq : 0 ≤ (|uf| * |vg| - |vf| * |ug|) ^ 2 / (A * B) := by positivity
        have hdiff : (uf ^ 2 / A + vf ^ 2 / B) * (ug ^ 2 / A + vg ^ 2 / B) -
            (|uf| * |ug| / A + |vf| * |vg| / B) ^ 2 =
            (|uf| * |vg| - |vf| * |ug|) ^ 2 / (A * B) := by
          have h1 : |uf| ^ 2 = uf ^ 2 := sq_abs uf
          have h2 : |ug| ^ 2 = ug ^ 2 := sq_abs ug
          have h3 : |vf| ^ 2 = vf ^ 2 := sq_abs vf
          have h4 : |vg| ^ 2 = vg ^ 2 := sq_abs vg
          field_simp [hA0.ne', hBpos.ne']
          rw [← h1, ← h2, ← h3, ← h4]
          ring
        linarith
      rw [abs_mul, abs_mul]
      calc (|uf| * |ug| / A + |vf| * |vg| / B) ^ 2
          ≤ (uf ^ 2 / A + vf ^ 2 / B) * (ug ^ 2 / A + vg ^ 2 / B) := hcs
        _ ≤ F * G := mul_le_mul hbf hbg (by positivity) hF0
    have hcs2 : |uf * ug| / A + |vf * vg| / B ≤ Real.sqrt F * Real.sqrt G := by
      rw [← Real.sqrt_mul hF0]
      exact Real.le_sqrt_of_sq_le hcs2_sq
    have hAB : 1 ≤ A / B := (one_le_div hBpos).mpr hBleA
    have hmul_AB : A * (|uf * ug| / A + |vf * vg| / B) = |uf * ug| + (A / B) * |vf * vg| := by
      rw [mul_add, mul_div_cancel₀ _ hA0.ne']
      ring
    calc |uf * ug - vf * vg|
        ≤ |uf * ug| + |vf * vg| := abs_sub _ _
      _ ≤ |uf * ug| + (A / B) * |vf * vg| := by
          nlinarith [abs_nonneg (vf * vg)]
      _ = A * (|uf * ug| / A + |vf * vg| / B) := hmul_AB.symm
      _ ≤ A * (Real.sqrt F * Real.sqrt G) := mul_le_mul_of_nonneg_left hcs2 hA0.le
      _ = A * Real.sqrt F * Real.sqrt G := by ring

lemma blockMixKernel_nonneg {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1) (K : ℕ) (d k : ℤ) :
    0 ≤ blockMixKernel a θ K d k := by
  unfold blockMixKernel; dsimp only
  have hrm : (1 - a) * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hρ0 : 0 < 1 - a := by linarith
    have hρ1 : 1 - a < 1 := by linarith
    nlinarith
  have ⟨hap0, hap1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrp
  have ⟨ham0, ham1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrm
  have h1 := transferPowBin_nonneg ha0 ha1 hap0 hap1 K d k
  have h2 := transferPowBin_nonneg ha0 ha1 ham0 ham1 K d k
  linarith

/-- **Lemma 1.4(1):** Exact pure-discrete rank-2 `ℓ²(ℤ)` operator norm bound on `blockMixKernel`. -/
theorem blockMix_l2_norm_le_pureDiscrete
    (a θ : ℝ) (K : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1)
    (hK : 1 ≤ K)
    (f g : ℤ → ℝ) (hf : Summable (fun d => (f d) ^ 2)) (hg : Summable (fun k => (g k) ^ 2)) :
    |∑' d : ℤ, ∑' k : ℤ, f d * blockMixKernel a θ K d k * g k| ≤
      pureDiscreteOpBound a θ K *
        Real.sqrt (∑' d : ℤ, (f d) ^ 2) * Real.sqrt (∑' k : ℤ, (g k) ^ 2) := by
  -- Set up tilted parameters
  set ρ := 1 - a
  set ap := 1 - ρ * Real.exp θ
  set am := 1 - ρ * Real.exp (-θ)
  set ρtp := ρ * Real.exp (θ / 2)
  set ρtm := ρ * Real.exp (-θ / 2)
  set atp := 1 - ρtp
  set atm := 1 - ρtm
  set κp := a * ap / atp ^ 2
  set κm := a * am / atm ^ 2
  set rp := 2 * ρtp / (1 + ρtp ^ 2)
  set rm := 2 * ρtm / (1 + ρtm ^ 2)
  set Λp := 2 * (1 + ρtp ^ 2) / (2 - atp) ^ 2
  set Λm := 2 * (1 + ρtm ^ 2) / (2 - atm) ^ 2
  set αp := κp ^ K * Λp ^ K * (1 - rp ^ 2) / 4
  set αm := κm ^ K * Λm ^ K * (1 - rm ^ 2) / 4
  set αmax := max αp αm
  set N2 := 1 / (1 - rp ^ 2 * Real.exp (-θ)) + (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ)
  set N0 := (1 + rp ^ 2) / (1 - rp ^ 2)
  have hrm : ρ * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have ⟨hap0, hap1, hρtp0, hρtp1, hatp0, hatp1⟩ := tilted_param_bounds ha0 ha1 hrp
  have ⟨ham0, ham1, hρtm0, hρtm1, hatm0, hatm1⟩ := tilted_param_bounds ha0 ha1 hrm
  have hκp0 : 0 ≤ κp := by positivity
  have hκm0 : 0 ≤ κm := by positivity
  have ⟨_, hρtp_rp, hrp1⟩ := bin_eigRoot_bounds hatp0 hatp1
  have ⟨_, hρtm_rm, hrm1⟩ := bin_eigRoot_bounds hatm0 hatm1
  have hrp0 : 0 < rp := by
    have : 1 - atp = ρtp := by ring
    have hrp_eq : rp = 2 * (1 - atp) / (1 + (1 - atp) ^ 2) := by rw [this]
    rw [hrp_eq]; linarith [hρtp0, hρtp_rp]
  have hrm0 : 0 < rm := by
    have : 1 - atm = ρtm := by ring
    have hrm_eq : rm = 2 * (1 - atm) / (1 + (1 - atm) ^ 2) := by rw [this]
    rw [hrm_eq]; linarith [hρtm0, hρtm_rm]
  have hrp1' : rp < 1 := by
    have : 1 - atp = ρtp := by ring
    have hrp_eq : rp = 2 * (1 - atp) / (1 + (1 - atp) ^ 2) := by rw [this]
    rwa [hrp_eq]
  have hrm_le_rp : rm ≤ rp := by
    have hle : ρtm ≤ ρtp := by
      have : Real.exp (-θ / 2) ≤ Real.exp (θ / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    exact bin_eigRoot_mono hρtm0 hle hρtp1
  have hrp2_lt1 : rp ^ 2 < 1 := by
    calc rp ^ 2 = rp * rp := sq rp
      _ < 1 * 1 := mul_lt_mul'' hrp1' hrp1' hrp0.le hrp0.le
      _ = 1 := one_mul 1
  have hrm1' : rm < 1 := hrm_le_rp.trans_lt hrp1'
  have hrm2_lt1 : rm ^ 2 < 1 := by
    calc rm ^ 2 = rm * rm := sq rm
      _ < 1 * 1 := mul_lt_mul'' hrm1' hrm1' hrm0.le hrm0.le
      _ = 1 := one_mul 1
  have hαp0 : 0 ≤ αp := by
    have h1r : 0 ≤ 1 - rp ^ 2 := sub_nonneg.mpr hrp2_lt1.le
    have hΛ0 : 0 ≤ Λp := by positivity
    positivity
  have hαm0 : 0 ≤ αm := by
    have h1r : 0 ≤ 1 - rm ^ 2 := sub_nonneg.mpr hrm2_lt1.le
    have hΛ0 : 0 ≤ Λm := by positivity
    positivity
  have hαmax0 : 0 ≤ αmax := le_trans hαp0 (le_max_left _ _)
  -- Exponential-weighted basis vectors wp, wm ∈ ℓ²(ℤ)
  have hrp2_ep : rp ^ 2 * Real.exp θ < 1 := by
    have hsq : (rp * Real.exp (θ / 2)) ^ 2 = rp ^ 2 * Real.exp θ := by
      have he : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
        rw [← Real.exp_add]; congr 1; ring
      calc (rp * Real.exp (θ / 2)) ^ 2
          = rp ^ 2 * (Real.exp (θ / 2) * Real.exp (θ / 2)) := by ring
        _ = rp ^ 2 * Real.exp θ := by rw [he]
    have hpos : 0 < rp * Real.exp (θ / 2) := mul_pos hrp0 (Real.exp_pos _)
    have hlt1 : (rp * Real.exp (θ / 2)) ^ 2 < 1 := by
      calc (rp * Real.exp (θ / 2)) ^ 2
          = (rp * Real.exp (θ / 2)) * (rp * Real.exp (θ / 2)) := sq _
        _ < 1 * 1 := mul_lt_mul'' hrp_e hrp_e hpos.le hpos.le
        _ = 1 := one_mul 1
    rwa [hsq] at hlt1
  have hrp2_em : rp ^ 2 * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc rp ^ 2 * Real.exp (-θ)
        < 1 * 1 := mul_lt_mul'' hrp2_lt1 h1 (sq_nonneg rp) (Real.exp_pos _).le
      _ = 1 := one_mul 1
  let wp : ℤ → ℝ := fun d => rp ^ d.natAbs * Real.exp (-(θ * (d : ℝ) / 2))
  let wm : ℤ → ℝ := fun d => rp ^ d.natAbs * Real.exp (θ * (d : ℝ) / 2)
  have hwp_nn : ∀ d, 0 ≤ wp d := fun d => by dsimp only [wp]; positivity
  have hwm_nn : ∀ d, 0 ≤ wm d := fun d => by dsimp only [wm]; positivity
  have hwp_sq_eq : (fun d : ℤ => (wp d) ^ 2) =
      fun d : ℤ => rp ^ (2 * d.natAbs) * Real.exp (-(θ * (d : ℝ))) := by
    ext d; dsimp only [wp]
    rw [mul_pow, ← pow_mul, mul_comm d.natAbs 2, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  have hwm_sq_eq : (fun d : ℤ => (wm d) ^ 2) =
      fun d : ℤ => rp ^ (2 * (-d).natAbs) * Real.exp (-(θ * ((-d : ℤ) : ℝ))) := by
    ext d; dsimp only [wm]
    rw [Int.natAbs_neg, mul_pow, ← pow_mul, mul_comm d.natAbs 2, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  have hwp2 : Summable (fun d : ℤ => (wp d) ^ 2) := by
    rw [hwp_sq_eq]
    exact summable_weighted_geom_int hrp2_em hrp2_ep
  have hwm2 : Summable (fun d : ℤ => (wm d) ^ 2) := by
    rw [hwm_sq_eq]
    exact (summable_int_neg_iff (fun k : ℤ =>
      rp ^ (2 * k.natAbs) * Real.exp (-(θ * (k : ℝ))))).mpr
      (summable_weighted_geom_int hrp2_em hrp2_ep)
  have hwp_norm : ∑' d : ℤ, (wp d) ^ 2 = N2 := by
    rw [hwp_sq_eq]
    exact tsum_weighted_geom_int hrp2_em hrp2_ep
  have hwm_norm : ∑' d : ℤ, (wm d) ^ 2 = N2 := by
    rw [hwm_sq_eq, tsum_int_neg (fun k : ℤ => rp ^ (2 * k.natAbs) * Real.exp (-(θ * (k : ℝ))))]
    exact tsum_weighted_geom_int hrp2_em hrp2_ep
  have hcross_eq : (fun d : ℤ => wp d * wm d) = fun d : ℤ => (rp ^ 2) ^ d.natAbs := by
    ext d; dsimp only [wp, wm]
    have hexp : Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (d : ℝ) / 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc rp ^ d.natAbs * Real.exp (-(θ * (d : ℝ) / 2)) * (rp ^ d.natAbs * Real.exp (θ * (d : ℝ) / 2))
        = (rp ^ d.natAbs * rp ^ d.natAbs) *
            (Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (d : ℝ) / 2)) := by ring
      _ = (rp ^ 2) ^ d.natAbs := by rw [hexp, mul_one, ← mul_pow, sq]
  have hcross_sum : ∑' d : ℤ, wp d * wm d = N0 := by
    rw [hcross_eq]
    exact tsum_geom_int (sq_nonneg rp) hrp2_lt1
  have hN0_pos : 0 < N0 := by
    have : 0 < 1 - rp ^ 2 := sub_pos.mpr hrp2_lt1
    positivity
  have hN2_pos : 0 < N2 := by
    have h1 : 0 < 1 - rp ^ 2 * Real.exp (-θ) := by linarith
    have h2 : 0 < 1 - rp ^ 2 * Real.exp θ := by linarith
    positivity
  -- Pointwise domination of blockMixKernel by walk + spike + rank2 + rank1_delta
  let walkK : ℤ → ℤ → ℝ := fun d k => (1 / 2 : ℝ) * (walkPow a ap K d k + walkPow a am K d k)
  let spikeK : ℤ → ℤ → ℝ := fun d k =>
    (if d = 0 then (1 : ℝ) else 0) * ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k))
  let r2K : ℤ → ℤ → ℝ := fun d k => αmax * (wp d * wm k + wm d * wp k)
  let d0K : ℤ → ℤ → ℝ := fun d k => (if d = 0 then (1 : ℝ) else 0) * (αmax * (wm k + wp k))
  have hpointwise : ∀ d k : ℤ, blockMixKernel a θ K d k ≤ walkK d k + spikeK d k + r2K d k + d0K d k := by
    intro d k
    unfold blockMixKernel; dsimp only
    have hsplit_p := transferPowBin_three_way_split ha0 ha1 hrp hK d k
    have hsplit_m := transferPowBin_three_way_split ha0 ha1 hrm hK d k
    dsimp only at hsplit_p hsplit_m
    have hDm_p := (discrete_collision_remainder_le_binary atp hatp0 hatp1 K hK d k).2
    have hDm_m := (discrete_collision_remainder_le_binary atm hatm0 hatm1 K hK d k).2
    have h1atp : 1 - atp = ρtp := by ring
    have h1atm : 1 - atm = ρtm := by ring
    rw [h1atp] at hDm_p
    rw [h1atm] at hDm_m
    have hcol_p : (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) *
          collRemBin atp K d k * Real.exp (θ * (k : ℝ) / 2)) ≤ αmax * (wp d * wm k) := by
      have hle1 : collRemBin atp K d k ≤ ((1 - rp ^ 2) / 2) * Λp ^ K * rp ^ d.natAbs * rp ^ k.natAbs := hDm_p
      have hcoef : 0 ≤ (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) := by
        positivity
      have h1 : (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) *
            collRemBin atp K d k * Real.exp (θ * (k : ℝ) / 2)) ≤
          αp * (wp d * wm k) := by
        have hmul := mul_le_mul_of_nonneg_left hle1 hcoef
        have hl : (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
            collRemBin atp K d k =
            (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) *
              collRemBin atp K d k * Real.exp (θ * (k : ℝ) / 2)) := by ring
        have hr : (1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
            (((1 - rp ^ 2) / 2) * Λp ^ K * rp ^ d.natAbs * rp ^ k.natAbs) =
            αp * (wp d * wm k) := by dsimp only [αp, wp, wm]; ring
        linarith
      have h2 : αp * (wp d * wm k) ≤ αmax * (wp d * wm k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hwp_nn d) (hwm_nn k))
      exact h1.trans h2
    have hcol_m : (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
          collRemBin atm K d k * Real.exp ((-θ) * (k : ℝ) / 2)) ≤ αmax * (wm d * wp k) := by
      have hpow_d : rm ^ d.natAbs ≤ rp ^ d.natAbs := pow_le_pow_left₀ hrm0.le hrm_le_rp d.natAbs
      have hpow_k : rm ^ k.natAbs ≤ rp ^ k.natAbs := pow_le_pow_left₀ hrm0.le hrm_le_rp k.natAbs
      have hle_m : collRemBin atm K d k ≤ ((1 - rm ^ 2) / 2) * Λm ^ K * rp ^ d.natAbs * rp ^ k.natAbs := by
        have h1r : 0 ≤ (1 - rm ^ 2) / 2 := div_nonneg (sub_nonneg.mpr hrm2_lt1.le) (by norm_num)
        have hΛ0 : 0 ≤ Λm ^ K := by positivity
        calc collRemBin atm K d k
            ≤ ((1 - rm ^ 2) / 2) * Λm ^ K * rm ^ d.natAbs * rm ^ k.natAbs := hDm_m
          _ ≤ ((1 - rm ^ 2) / 2) * Λm ^ K * rp ^ d.natAbs * rp ^ k.natAbs := by gcongr
      have hcoef : 0 ≤ (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
            Real.exp ((-θ) * (k : ℝ) / 2)) := by positivity
      have h1 : (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
            collRemBin atm K d k * Real.exp ((-θ) * (k : ℝ) / 2)) ≤
          αm * (wm d * wp k) := by
        have hmul := mul_le_mul_of_nonneg_left hle_m hcoef
        have he1 : -((-θ) * (d : ℝ) / 2) = θ * (d : ℝ) / 2 := by ring
        have he2 : (-θ) * (k : ℝ) / 2 = -(θ * (k : ℝ) / 2) := by ring
        have hl : (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
            Real.exp ((-θ) * (k : ℝ) / 2)) * collRemBin atm K d k =
            (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
              collRemBin atm K d k * Real.exp ((-θ) * (k : ℝ) / 2)) := by ring
        have hr : (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
            Real.exp ((-θ) * (k : ℝ) / 2)) *
            (((1 - rm ^ 2) / 2) * Λm ^ K * rp ^ d.natAbs * rp ^ k.natAbs) =
            αm * (wm d * wp k) := by
          rw [he1, he2]; dsimp only [αm, wp, wm]; ring
        linarith
      have h2 : αm * (wm d * wp k) ≤ αmax * (wm d * wp k) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hwm_nn d) (hwp_nn k))
      exact h1.trans h2
    -- Combine + and - splits
    have hrew : (1 / 2 : ℝ) * (transferPowBin a ap K d k + transferPowBin a am K d k) =
        walkK d k + spikeK d k +
          (if d = 0 then (2 : ℝ) else 1) *
            ((1 / 2 : ℝ) * (κp ^ K * Real.exp (-(θ * (d : ℝ) / 2)) *
                collRemBin atp K d k * Real.exp (θ * (k : ℝ) / 2)) +
             (1 / 2 : ℝ) * (κm ^ K * Real.exp (-((-θ) * (d : ℝ) / 2)) *
                collRemBin atm K d k * Real.exp ((-θ) * (k : ℝ) / 2))) := by
      have hneg_half : (-θ) / 2 = -θ / 2 := by ring
      rw [hsplit_p, hsplit_m]
      dsimp only [walkK, spikeK, ap, am, atp, atm, ρtp, ρtm, κp, κm, ρ]
      rw [hneg_half]
      ring
    rw [hrew]
    by_cases hd : d = 0
    · subst hd
      have hwp0 : wp 0 = 1 := by simp [wp]
      have hwm0 : wm 0 = 1 := by simp [wm]
      rw [hwp0, one_mul] at hcol_p
      rw [hwm0, one_mul] at hcol_m
      simp only [↓reduceIte, r2K, d0K, hwp0, hwm0, one_mul]
      linarith only [hcol_p, hcol_m]
    · simp only [hd, ↓reduceIte, one_mul, zero_mul, add_zero, r2K, d0K]
      linarith only [hcol_p, hcol_m]
  -- Now establish product summability & bound each of the 4 nonnegative pieces for (|f|, |g|)
  set F := Real.sqrt (∑' d : ℤ, (f d) ^ 2)
  set G := Real.sqrt (∑' k : ℤ, (g k) ^ 2)
  have hf_abs : Summable (fun d : ℤ => (|f d|) ^ 2) := hf.congr fun d => (sq_abs (f d)).symm
  have hg_abs : Summable (fun k : ℤ => (|g k|) ^ 2) := hg.congr fun k => (sq_abs (g k)).symm
  have hF_eq : Real.sqrt (∑' d : ℤ, (|f d|) ^ 2) = F := by
    congr 1; congr 1; ext d; exact sq_abs (f d)
  have hG_eq : Real.sqrt (∑' k : ℤ, (|g k|) ^ 2) = G := by
    congr 1; congr 1; ext k; exact sq_abs (g k)
  -- Piece 1: walkK
  have hwalk_nn : ∀ d k, 0 ≤ walkK d k := fun d k =>
    mul_nonneg (by norm_num) (add_nonneg (walkPow_nonneg ha0 ha1 hap0 hap1 K d k)
      (walkPow_nonneg ha0 ha1 ham0 ham1 K d k))
  have hwalk_row_s : ∀ d, Summable (fun k => walkK d k) := fun d =>
    ((walkPow_summable_right ha0 ha1 hap0 hap1 K d).add
      (walkPow_summable_right ha0 ha1 ham0 ham1 K d)).mul_left (1 / 2 : ℝ)
  have hwalk_row : ∀ d, ∑' k, walkK d k ≤ 1 := fun d => by
    dsimp only [walkK]
    rw [tsum_mul_left,
      (walkPow_summable_right ha0 ha1 hap0 hap1 K d).tsum_add
        (walkPow_summable_right ha0 ha1 ham0 ham1 K d),
      walkPow_row_sum ha0 ha1 hap0 hap1 K d, walkPow_row_sum ha0 ha1 ham0 ham1 K d]
    norm_num
  have hwalk_col_s : ∀ k, Summable (fun d => walkK d k) := fun k =>
    ((walkPow_summable_left ha0 ha1 hap0 hap1 K k).add
      (walkPow_summable_left ha0 ha1 ham0 ham1 K k)).mul_left (1 / 2 : ℝ)
  have hwalk_col : ∀ k, ∑' d, walkK d k ≤ 1 := fun k => by
    dsimp only [walkK]
    rw [tsum_mul_left,
      (walkPow_summable_left ha0 ha1 hap0 hap1 K k).tsum_add
        (walkPow_summable_left ha0 ha1 ham0 ham1 K k),
      walkPow_col_sum ha0 ha1 hap0 hap1 K k, walkPow_col_sum ha0 ha1 ham0 ham1 K k]
    norm_num
  have hwalk_prod : Summable (fun p : ℤ × ℤ => |f p.1| * walkK p.1 p.2 * |g p.2|) :=
    (schur_test_abs_summable hwalk_nn hwalk_row_s hwalk_row hwalk_col_s hwalk_col hf hg).congr
      fun p => by rw [abs_mul, abs_mul, abs_of_nonneg (hwalk_nn p.1 p.2)]
  have hwalk_le : ∑' p : ℤ × ℤ, |f p.1| * walkK p.1 p.2 * |g p.2| ≤ 1 * F * G := by
    rw [hwalk_prod.tsum_prod]
    have h := schur_test_kernel hwalk_nn zero_le_one zero_le_one hwalk_row_s hwalk_row
      hwalk_col_s hwalk_col hf hg
    simpa only [mul_one, Real.sqrt_one] using h
  -- Piece 2: spikeK
  have hf0_le : |f 0| ≤ F := by
    have hle : (f 0) ^ 2 ≤ ∑' d : ℤ, (f d) ^ 2 := by
      simpa using hf.sum_le_tsum {0} (fun j _ => sq_nonneg (f j))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have hsp_row_p := walkPow_sq_summable_and_le_a ha0 ha1 hap0 hap1 hK 0
  have hsp_row_m := walkPow_sq_summable_and_le_a ha0 ha1 ham0 ham1 hK 0
  have hsp_k_s : Summable (fun k : ℤ =>
      ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k|) := by
    have h1 := l2_mul_summable hsp_row_p.1 hg_abs
    have h2 := l2_mul_summable hsp_row_m.1 hg_abs
    have heq : (fun k : ℤ => ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k|) =
        fun k : ℤ => (1 / 2 : ℝ) * (walkPow a ap K 0 k * |g k| + walkPow a am K 0 k * |g k|) := by
      ext k; ring
    rw [heq]
    exact (h1.add h2).mul_left (1 / 2 : ℝ)
  have hspike_prod : Summable (fun p : ℤ × ℤ => |f p.1| * spikeK p.1 p.2 * |g p.2|) := by
    rw [summable_prod_of_nonneg (fun p => by
      have h0 : 0 ≤ spikeK p.1 p.2 := by
        dsimp only [spikeK]
        have h1 := walkPow_nonneg ha0 ha1 hap0 hap1 K 0 p.2
        have h2 := walkPow_nonneg ha0 ha1 ham0 ham1 K 0 p.2
        split_ifs <;> linarith
      exact mul_nonneg (mul_nonneg (abs_nonneg _) h0) (abs_nonneg _))]
    constructor
    · intro d
      dsimp only [spikeK]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, one_mul]
        have heq : (fun y : ℤ => |f 0| * ((1 / 2 : ℝ) * (walkPow a ap K 0 y + walkPow a am K 0 y)) * |g y|) =
            fun y : ℤ => |f 0| * (((1 / 2 : ℝ) * (walkPow a ap K 0 y + walkPow a am K 0 y)) * |g y|) := by
          ext y; ring
        rw [heq]
        exact hsp_k_s.mul_left (|f 0|)
      · simp only [hd, ↓reduceIte, zero_mul, mul_zero]
        exact summable_zero
    · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hne : d ≠ 0 := by simpa using hd
      dsimp only [spikeK]
      simp [hne]
  have hspike_le : ∑' p : ℤ × ℤ, |f p.1| * spikeK p.1 p.2 * |g p.2| ≤ Real.sqrt a * F * G := by
    rw [hspike_prod.tsum_prod]
    have hsum0 : ∑' d : ℤ, ∑' k : ℤ, |f d| * spikeK d k * |g k| =
        |f 0| * ∑' k : ℤ, ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k| := by
      have heq : (fun d : ℤ => ∑' k : ℤ, |f d| * spikeK d k * |g k|) =
          fun d : ℤ => if d = 0 then
            |f 0| * ∑' k : ℤ, ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k|
          else 0 := by
        ext d; dsimp only [spikeK]
        by_cases hd : d = 0
        · subst hd
          simp only [↓reduceIte, one_mul, mul_assoc]
          exact tsum_mul_left
        · simp [hd]
      rw [heq, tsum_ite_eq]
    rw [hsum0]
    have hinner : ∑' k : ℤ, ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k| ≤
        Real.sqrt a * G := by
      have h1_s := l2_mul_summable hsp_row_p.1 hg_abs
      have h2_s := l2_mul_summable hsp_row_m.1 hg_abs
      have heq : (fun k : ℤ => ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k|) =
          fun k : ℤ => (1 / 2 : ℝ) * (walkPow a ap K 0 k * |g k| + walkPow a am K 0 k * |g k|) := by
        ext k; ring
      rw [heq, tsum_mul_left, h1_s.tsum_add h2_s]
      have hb1 : ∑' k : ℤ, walkPow a ap K 0 k * |g k| ≤ Real.sqrt a * G := by
        calc ∑' k : ℤ, walkPow a ap K 0 k * |g k|
            ≤ abs (∑' k : ℤ, walkPow a ap K 0 k * |g k|) := le_abs_self _
          _ ≤ Real.sqrt (∑' k : ℤ, (walkPow a ap K 0 k) ^ 2) * Real.sqrt (∑' k : ℤ, (|g k|) ^ 2) :=
              l2_inner_abs_le hsp_row_p.1 hg_abs
          _ = Real.sqrt (∑' k : ℤ, (walkPow a ap K 0 k) ^ 2) * G := by rw [hG_eq]
          _ ≤ Real.sqrt a * G := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsp_row_p.2) (Real.sqrt_nonneg _)
      have hb2 : ∑' k : ℤ, walkPow a am K 0 k * |g k| ≤ Real.sqrt a * G := by
        calc ∑' k : ℤ, walkPow a am K 0 k * |g k|
            ≤ abs (∑' k : ℤ, walkPow a am K 0 k * |g k|) := le_abs_self _
          _ ≤ Real.sqrt (∑' k : ℤ, (walkPow a am K 0 k) ^ 2) * Real.sqrt (∑' k : ℤ, (|g k|) ^ 2) :=
              l2_inner_abs_le hsp_row_m.1 hg_abs
          _ = Real.sqrt (∑' k : ℤ, (walkPow a am K 0 k) ^ 2) * G := by rw [hG_eq]
          _ ≤ Real.sqrt a * G := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsp_row_m.2) (Real.sqrt_nonneg _)
      linarith
    have hinner0 : 0 ≤ ∑' k : ℤ, ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k| :=
      tsum_nonneg fun k => mul_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (walkPow_nonneg ha0 ha1 hap0 hap1 K 0 k)
          (walkPow_nonneg ha0 ha1 ham0 ham1 K 0 k))) (abs_nonneg _)
    calc |f 0| * ∑' k : ℤ, ((1 / 2 : ℝ) * (walkPow a ap K 0 k + walkPow a am K 0 k)) * |g k|
        ≤ F * (Real.sqrt a * G) := mul_le_mul hf0_le hinner hinner0 (Real.sqrt_nonneg _)
      _ = Real.sqrt a * F * G := by ring
  -- Piece 3: r2K
  have hfp_s := l2_mul_summable hf_abs hwp2
  have hfm_s := l2_mul_summable hf_abs hwm2
  have hgp_s := l2_mul_summable hg_abs hwp2
  have hgm_s := l2_mul_summable hg_abs hwm2
  have hr2_prod : Summable (fun p : ℤ × ℤ => |f p.1| * r2K p.1 p.2 * |g p.2|) := by
    rw [summable_prod_of_nonneg (fun p => by
      dsimp only [r2K]
      exact mul_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg hαmax0 (add_nonneg (mul_nonneg (hwp_nn _) (hwm_nn _))
          (mul_nonneg (hwm_nn _) (hwp_nn _))))) (abs_nonneg _))]
    constructor
    · intro d
      dsimp only [r2K]
      have heq : (fun k : ℤ => |f d| * (αmax * (wp d * wm k + wm d * wp k)) * |g k|) =
          fun k : ℤ => (αmax * |f d| * wp d) * (|g k| * wm k) +
            (αmax * |f d| * wm d) * (|g k| * wp k) := by
        ext k; ring
      rw [heq]
      exact (hgm_s.mul_left (αmax * |f d| * wp d)).add (hgp_s.mul_left (αmax * |f d| * wm d))
    · have heq : (fun d : ℤ => ∑' k : ℤ, |f d| * r2K d k * |g k|) =
          fun d : ℤ => (αmax * ∑' k, |g k| * wm k) * (|f d| * wp d) +
            (αmax * ∑' k, |g k| * wp k) * (|f d| * wm d) := by
        ext d; dsimp only [r2K]
        have h1 : (fun k : ℤ => |f d| * (αmax * (wp d * wm k + wm d * wp k)) * |g k|) =
            fun k : ℤ => (αmax * |f d| * wp d) * (|g k| * wm k) +
              (αmax * |f d| * wm d) * (|g k| * wp k) := by ext k; ring
        rw [h1, (hgm_s.mul_left (αmax * |f d| * wp d)).tsum_add
          (hgp_s.mul_left (αmax * |f d| * wm d)), tsum_mul_left, tsum_mul_left]
        ring
      dsimp only
      rw [heq]
      exact (hfp_s.mul_left (αmax * ∑' k, |g k| * wm k)).add
        (hfm_s.mul_left (αmax * ∑' k, |g k| * wp k))
  have hr2_le : ∑' p : ℤ × ℤ, |f p.1| * r2K p.1 p.2 * |g p.2| ≤
      (αmax * (N2 + N0)) * F * G := by
    rw [hr2_prod.tsum_prod]
    have hfactor : ∑' d : ℤ, ∑' k : ℤ, |f d| * r2K d k * |g k| =
        αmax * ((∑' d, |f d| * wp d) * (∑' k, |g k| * wm k) +
          (∑' d, |f d| * wm d) * (∑' k, |g k| * wp k)) := by
      have heq : (fun d : ℤ => ∑' k : ℤ, |f d| * r2K d k * |g k|) =
          fun d : ℤ => (αmax * ∑' k, |g k| * wm k) * (|f d| * wp d) +
            (αmax * ∑' k, |g k| * wp k) * (|f d| * wm d) := by
        ext d; dsimp only [r2K]
        have h1 : (fun k : ℤ => |f d| * (αmax * (wp d * wm k + wm d * wp k)) * |g k|) =
            fun k : ℤ => (αmax * |f d| * wp d) * (|g k| * wm k) +
              (αmax * |f d| * wm d) * (|g k| * wp k) := by ext k; ring
        rw [h1, (hgm_s.mul_left (αmax * |f d| * wp d)).tsum_add
          (hgp_s.mul_left (αmax * |f d| * wm d)), tsum_mul_left, tsum_mul_left]
        ring
      rw [heq,
        (hfp_s.mul_left (αmax * ∑' k, |g k| * wm k)).tsum_add
          (hfm_s.mul_left (αmax * ∑' k, |g k| * wp k)),
        tsum_mul_left, tsum_mul_left]
      ring
    rw [hfactor]
    have hgram := rank2_symm_bilinear_le hwp2 hwm2 hwp_norm hwm_norm hcross_sum
      hN0_pos.le (by linarith) hf_abs hg_abs
    rw [hF_eq, hG_eq] at hgram
    have hle := (le_abs_self _).trans hgram
    have hmul := mul_le_mul_of_nonneg_left hle hαmax0
    linarith
  -- Piece 4: d0K
  have hsum_wm_wp_sq : Summable (fun k : ℤ => (wm k + wp k) ^ 2) ∧
      ∑' k : ℤ, (wm k + wp k) ^ 2 = 2 * (N2 + N0) := by
    have hcross_s := l2_mul_summable hwp2 hwm2
    have heq : (fun k : ℤ => (wm k + wp k) ^ 2) =
        fun k : ℤ => ((wm k) ^ 2 + 2 * (wp k * wm k)) + (wp k) ^ 2 := by
      ext k; ring
    have hs : Summable (fun k : ℤ => (wm k + wp k) ^ 2) := by
      rw [heq]; exact (hwm2.add (hcross_s.mul_left 2)).add hwp2
    refine ⟨hs, ?_⟩
    rw [heq, (hwm2.add (hcross_s.mul_left 2)).tsum_add hwp2,
      hwm2.tsum_add (hcross_s.mul_left 2), tsum_mul_left, hwm_norm, hwp_norm, hcross_sum]
    ring
  have hd0_prod : Summable (fun p : ℤ × ℤ => |f p.1| * d0K p.1 p.2 * |g p.2|) := by
    rw [summable_prod_of_nonneg (fun p => by
      dsimp only [d0K]
      have h0 : 0 ≤ (if p.1 = 0 then (1 : ℝ) else 0) * (αmax * (wm p.2 + wp p.2)) := by
        split_ifs
        · exact mul_nonneg (by norm_num) (mul_nonneg hαmax0 (add_nonneg (hwm_nn _) (hwp_nn _)))
        · simp
      exact mul_nonneg (mul_nonneg (abs_nonneg _) h0) (abs_nonneg _))]
    constructor
    · intro d
      dsimp only [d0K]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, one_mul]
        have heq : (fun k : ℤ => |f 0| * (αmax * (wm k + wp k)) * |g k|) =
            fun k : ℤ => (|f 0| * αmax) * ((wm k + wp k) * |g k|) := by ext k; ring
        rw [heq]
        exact (l2_mul_summable hsum_wm_wp_sq.1 hg_abs).mul_left (|f 0| * αmax)
      · simp only [hd, ↓reduceIte, zero_mul, mul_zero]
        exact summable_zero
    · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hne : d ≠ 0 := by simpa using hd
      dsimp only [d0K]; simp [hne]
  have hd0_le : ∑' p : ℤ × ℤ, |f p.1| * d0K p.1 p.2 * |g p.2| ≤
      (αmax * Real.sqrt (2 * (N2 + N0))) * F * G := by
    rw [hd0_prod.tsum_prod]
    have hsum0 : ∑' d : ℤ, ∑' k : ℤ, |f d| * d0K d k * |g k| =
        αmax * |f 0| * ∑' k : ℤ, (wm k + wp k) * |g k| := by
      have heq : (fun d : ℤ => ∑' k : ℤ, |f d| * d0K d k * |g k|) =
          fun d : ℤ => if d = 0 then αmax * |f 0| * ∑' k : ℤ, (wm k + wp k) * |g k| else 0 := by
        ext d; dsimp only [d0K]
        by_cases hd : d = 0
        · subst hd
          simp only [↓reduceIte, one_mul]
          have h1 : (fun k : ℤ => |f 0| * (αmax * (wm k + wp k)) * |g k|) =
              fun k : ℤ => (αmax * |f 0|) * ((wm k + wp k) * |g k|) := by ext k; ring
          rw [h1, tsum_mul_left]
        · simp [hd]
      rw [heq, tsum_ite_eq]
    rw [hsum0]
    have hinner : ∑' k : ℤ, (wm k + wp k) * |g k| ≤ Real.sqrt (2 * (N2 + N0)) * G := by
      calc ∑' k : ℤ, (wm k + wp k) * |g k|
          ≤ abs (∑' k : ℤ, (wm k + wp k) * |g k|) := le_abs_self _
        _ ≤ Real.sqrt (∑' k : ℤ, (wm k + wp k) ^ 2) * Real.sqrt (∑' k : ℤ, (|g k|) ^ 2) :=
            l2_inner_abs_le hsum_wm_wp_sq.1 hg_abs
        _ = Real.sqrt (2 * (N2 + N0)) * G := by rw [hsum_wm_wp_sq.2, hG_eq]
    have hinner0 : 0 ≤ ∑' k : ℤ, (wm k + wp k) * |g k| :=
      tsum_nonneg fun k => mul_nonneg (add_nonneg (hwm_nn k) (hwp_nn k)) (abs_nonneg _)
    calc αmax * |f 0| * ∑' k : ℤ, (wm k + wp k) * |g k|
        ≤ (αmax * F) * (Real.sqrt (2 * (N2 + N0)) * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf0_le hαmax0) hinner hinner0 (by positivity)
      _ = (αmax * Real.sqrt (2 * (N2 + N0))) * F * G := by ring
  -- Combine all 4 pieces!
  have hmaj_prod : Summable (fun p : ℤ × ℤ =>
      |f p.1| * (walkK p.1 p.2 + spikeK p.1 p.2 + r2K p.1 p.2 + d0K p.1 p.2) * |g p.2|) := by
    have heq : (fun p : ℤ × ℤ =>
        |f p.1| * (walkK p.1 p.2 + spikeK p.1 p.2 + r2K p.1 p.2 + d0K p.1 p.2) * |g p.2|) =
        fun p : ℤ × ℤ =>
          ((|f p.1| * walkK p.1 p.2 * |g p.2| + |f p.1| * spikeK p.1 p.2 * |g p.2|) +
            |f p.1| * r2K p.1 p.2 * |g p.2|) + |f p.1| * d0K p.1 p.2 * |g p.2| := by
      ext p; ring
    rw [heq]
    exact ((hwalk_prod.add hspike_prod).add hr2_prod).add hd0_prod
  have hM_prod : Summable (fun p : ℤ × ℤ => |f p.1| * blockMixKernel a θ K p.1 p.2 * |g p.2|) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (abs_nonneg _)
        (blockMixKernel_nonneg ha0 ha1 hθ hrp K p.1 p.2)) (abs_nonneg _))
      (fun p => by
        have hpt := hpointwise p.1 p.2
        have hmul := mul_le_mul_of_nonneg_left hpt (abs_nonneg (f p.1))
        exact mul_le_mul_of_nonneg_right hmul (abs_nonneg (g p.2)))
      hmaj_prod
  have hM_split := (summable_prod_of_nonneg (fun p : ℤ × ℤ =>
    mul_nonneg (mul_nonneg (abs_nonneg (f p.1))
      (blockMixKernel_nonneg ha0 ha1 hθ hrp K p.1 p.2)) (abs_nonneg (g p.2)))).mp hM_prod
  have hrow_abs : ∀ d : ℤ, Summable (fun k : ℤ => |f d * blockMixKernel a θ K d k * g k|) :=
    fun d => (hM_split.1 d).congr fun k => by
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (blockMixKernel_nonneg ha0 ha1 hθ hrp K d k)]
  have houter_abs : Summable (fun d : ℤ => |∑' k : ℤ, f d * blockMixKernel a θ K d k * g k|) := by
    refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => ?_) hM_split.2
    calc |∑' k : ℤ, f d * blockMixKernel a θ K d k * g k|
        ≤ ∑' k : ℤ, |f d * blockMixKernel a θ K d k * g k| := abs_tsum_le_tsum_abs (hrow_abs d)
      _ = ∑' k : ℤ, |f d| * blockMixKernel a θ K d k * |g k| := by
          congr 1; ext k
          rw [abs_mul, abs_mul, abs_of_nonneg (blockMixKernel_nonneg ha0 ha1 hθ hrp K d k)]
  have htot : ∑' p : ℤ × ℤ, |f p.1| * blockMixKernel a θ K p.1 p.2 * |g p.2| ≤
      pureDiscreteOpBound a θ K * F * G := by
    have hsum_maj : ∑' p : ℤ × ℤ,
        |f p.1| * (walkK p.1 p.2 + spikeK p.1 p.2 + r2K p.1 p.2 + d0K p.1 p.2) * |g p.2| =
        (∑' p : ℤ × ℤ, |f p.1| * walkK p.1 p.2 * |g p.2|) +
        (∑' p : ℤ × ℤ, |f p.1| * spikeK p.1 p.2 * |g p.2|) +
        (∑' p : ℤ × ℤ, |f p.1| * r2K p.1 p.2 * |g p.2|) +
        (∑' p : ℤ × ℤ, |f p.1| * d0K p.1 p.2 * |g p.2|) := by
      have heq : (fun p : ℤ × ℤ =>
          |f p.1| * (walkK p.1 p.2 + spikeK p.1 p.2 + r2K p.1 p.2 + d0K p.1 p.2) * |g p.2|) =
          fun p : ℤ × ℤ =>
            ((|f p.1| * walkK p.1 p.2 * |g p.2| + |f p.1| * spikeK p.1 p.2 * |g p.2|) +
              |f p.1| * r2K p.1 p.2 * |g p.2|) + |f p.1| * d0K p.1 p.2 * |g p.2| := by
        ext p; ring
      rw [heq, ((hwalk_prod.add hspike_prod).add hr2_prod).tsum_add hd0_prod,
        (hwalk_prod.add hspike_prod).tsum_add hr2_prod, hwalk_prod.tsum_add hspike_prod]
    have hle_p := hM_prod.tsum_le_tsum (fun p => by
      have hpt := hpointwise p.1 p.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt (abs_nonneg _)) (abs_nonneg _))
      hmaj_prod
    rw [hsum_maj] at hle_p
    have hop_eq : pureDiscreteOpBound a θ K =
        1 + Real.sqrt a + αmax * (N2 + N0) + αmax * Real.sqrt (2 * (N2 + N0)) := by
      unfold pureDiscreteOpBound
      dsimp only [αmax, αp, αm, N2, N0, κp, κm, rp, rm, Λp, Λm,
        atp, atm, ρtp, ρtm, ap, am, ρ]
    rw [hop_eq]
    linarith
  calc |∑' d : ℤ, ∑' k : ℤ, f d * blockMixKernel a θ K d k * g k|
      ≤ ∑' d : ℤ, |∑' k : ℤ, f d * blockMixKernel a θ K d k * g k| :=
        abs_tsum_le_tsum_abs houter_abs
    _ ≤ ∑' d : ℤ, ∑' k : ℤ, |f d| * blockMixKernel a θ K d k * |g k| := by
        refine houter_abs.tsum_le_tsum (fun d => ?_) hM_split.2
        calc |∑' k : ℤ, f d * blockMixKernel a θ K d k * g k|
            ≤ ∑' k : ℤ, |f d * blockMixKernel a θ K d k * g k| := abs_tsum_le_tsum_abs (hrow_abs d)
          _ = ∑' k : ℤ, |f d| * blockMixKernel a θ K d k * |g k| := by
              congr 1; ext k
              rw [abs_mul, abs_mul, abs_of_nonneg (blockMixKernel_nonneg ha0 ha1 hθ hrp K d k)]
    _ = ∑' p : ℤ × ℤ, |f p.1| * blockMixKernel a θ K p.1 p.2 * |g p.2| := hM_prod.tsum_prod.symm
    _ ≤ pureDiscreteOpBound a θ K * F * G := htot

/-! ### Part 2: `δ₀` Telescoping Bound on `ℓ²(ℤ)` (`Lemma 1.1`) -/

/-- One-step `ℓ¹` and `ℓ²` bounds for `v ↦ (d ↦ ∑' k, walkKernel a aStar d k * v k)`. -/
lemma applyWalk_l1_l2 {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1)
    {v : ℤ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : Summable v) (hv2 : Summable (fun k => (v k) ^ 2)) :
    let w : ℤ → ℝ := fun d => ∑' k : ℤ, walkKernel a aStar d k * v k
    (∀ d, 0 ≤ w d) ∧
    (∀ d, Summable (fun k : ℤ => walkKernel a aStar d k * v k)) ∧
    Summable w ∧
    ∑' d : ℤ, w d = ∑' k : ℤ, v k ∧
    Summable (fun d : ℤ => (w d) ^ 2) ∧
    ∑' d : ℤ, (w d) ^ 2 ≤ ∑' k : ℤ, (v k) ^ 2 := by
  intro w
  have hw0 : ∀ d, 0 ≤ w d := fun d =>
    tsum_nonneg fun k => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d k) (hv0 k)
  have hprod1_swap : Summable (fun p : ℤ × ℤ => walkKernel a aStar p.2 p.1 * v p.1) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 p.2 p.1) (hv0 p.1))]
    refine ⟨fun k => (walkKernel_summable_left ha0 ha1 hs0 hs1 k).mul_right (v k), ?_⟩
    have heq : (fun k : ℤ => ∑' d : ℤ, walkKernel a aStar d k * v k) = v := by
      ext k; rw [tsum_mul_right, walkKernel_col_sum ha0 ha1 hs0 hs1 k, one_mul]
    dsimp only; rw [heq]; exact hv1
  have hprod1 : Summable (fun p : ℤ × ℤ => walkKernel a aStar p.1 p.2 * v p.2) :=
    summable_prod_swap (f := fun k d => walkKernel a aStar d k * v k) hprod1_swap
  have hsplit1 := (summable_prod_of_nonneg (fun p : ℤ × ℤ =>
    mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 p.1 p.2) (hv0 p.2))).mp hprod1
  have hsum_w : ∑' d : ℤ, w d = ∑' k : ℤ, v k := by
    calc ∑' d : ℤ, ∑' k : ℤ, walkKernel a aStar d k * v k
        = ∑' p : ℤ × ℤ, walkKernel a aStar p.1 p.2 * v p.2 := hprod1.tsum_prod.symm
      _ = ∑' p : ℤ × ℤ, walkKernel a aStar p.2 p.1 * v p.1 :=
          (tsum_prod_swap (f := fun k d => walkKernel a aStar d k * v k))
      _ = ∑' k : ℤ, ∑' d : ℤ, walkKernel a aStar d k * v k := hprod1_swap.tsum_prod
      _ = ∑' k : ℤ, v k := by
          congr 1; ext k; rw [tsum_mul_right, walkKernel_col_sum ha0 ha1 hs0 hs1 k, one_mul]
  -- Pointwise Jensen / Cauchy-Schwarz: (w d)^2 ≤ ∑' k, P(d, k) * (v k)^2
  have hprod2_swap : Summable (fun p : ℤ × ℤ => walkKernel a aStar p.2 p.1 * (v p.1) ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 p.2 p.1) (sq_nonneg _))]
    refine ⟨fun k => (walkKernel_summable_left ha0 ha1 hs0 hs1 k).mul_right ((v k) ^ 2), ?_⟩
    have heq : (fun k : ℤ => ∑' d : ℤ, walkKernel a aStar d k * (v k) ^ 2) = fun k => (v k) ^ 2 := by
      ext k; rw [tsum_mul_right, walkKernel_col_sum ha0 ha1 hs0 hs1 k, one_mul]
    dsimp only; rw [heq]; exact hv2
  have hprod2 : Summable (fun p : ℤ × ℤ => walkKernel a aStar p.1 p.2 * (v p.2) ^ 2) :=
    summable_prod_swap (f := fun k d => walkKernel a aStar d k * (v k) ^ 2) hprod2_swap
  have hsplit2 := (summable_prod_of_nonneg (fun p : ℤ × ℤ =>
    mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 p.1 p.2) (sq_nonneg (v p.2)))).mp hprod2
  have hjensen : ∀ d : ℤ, (w d) ^ 2 ≤ ∑' k : ℤ, walkKernel a aStar d k * (v k) ^ 2 := by
    intro d
    set c := w d
    have hnn : 0 ≤ ∑' k : ℤ, walkKernel a aStar d k * (v k - c) ^ 2 :=
      tsum_nonneg fun k => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d k) (sq_nonneg _)
    have hexp : ∀ k : ℤ, walkKernel a aStar d k * (v k - c) ^ 2 =
        (walkKernel a aStar d k * (v k) ^ 2 - (2 * c) * (walkKernel a aStar d k * v k)) +
          c ^ 2 * walkKernel a aStar d k := by intro k; ring
    simp_rw [hexp] at hnn
    have hsA : Summable (fun k : ℤ => walkKernel a aStar d k * (v k) ^ 2) := hsplit2.1 d
    have hsB : Summable (fun k : ℤ => (2 * c) * (walkKernel a aStar d k * v k)) :=
      (hsplit1.1 d).mul_left (2 * c)
    have hsC : Summable (fun k : ℤ => c ^ 2 * walkKernel a aStar d k) :=
      (walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_left (c ^ 2)
    rw [(hsA.sub hsB).tsum_add hsC, hsA.tsum_sub hsB, tsum_mul_left, tsum_mul_left,
      walkKernel_row_sum ha0 ha1 hs0 hs1 d, mul_one] at hnn
    have hcw : (∑' k : ℤ, walkKernel a aStar d k * v k) = c := rfl
    rw [hcw] at hnn
    linarith
  have hw2_s : Summable (fun d : ℤ => (w d) ^ 2) :=
    Summable.of_nonneg_of_le (fun d => sq_nonneg _) hjensen hsplit2.2
  have hw2_le : ∑' d : ℤ, (w d) ^ 2 ≤ ∑' k : ℤ, (v k) ^ 2 := by
    calc ∑' d : ℤ, (w d) ^ 2
        ≤ ∑' d : ℤ, ∑' k : ℤ, walkKernel a aStar d k * (v k) ^ 2 :=
          hw2_s.tsum_le_tsum hjensen hsplit2.2
      _ = ∑' p : ℤ × ℤ, walkKernel a aStar p.1 p.2 * (v p.2) ^ 2 := hprod2.tsum_prod.symm
      _ = ∑' p : ℤ × ℤ, walkKernel a aStar p.2 p.1 * (v p.1) ^ 2 :=
          tsum_prod_swap (f := fun k d => walkKernel a aStar d k * (v k) ^ 2)
      _ = ∑' k : ℤ, ∑' d : ℤ, walkKernel a aStar d k * (v k) ^ 2 := hprod2_swap.tsum_prod
      _ = ∑' k : ℤ, (v k) ^ 2 := by
          congr 1; ext k; rw [tsum_mul_right, walkKernel_col_sum ha0 ha1 hs0 hs1 k, one_mul]
  exact ⟨hw0, hsplit1.1, hsplit1.2, hsum_w, hw2_s, hw2_le⟩

/-- `r`-step forward transfer operator action on `v ≥ 0` in `ℓ¹(ℤ) ∩ ℓ²(ℤ)`:
preserves `ℓ¹ ∩ ℓ²`, obeys `‖T^r v‖₂ ≤ 2^r ‖v‖₂`, and telescopes `∑_d (T^r v) d`. -/
lemma applyTransferPow_props {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (r : ℕ) {v : ℤ → ℝ}, (∀ k, 0 ≤ v k) → Summable v → Summable (fun k => (v k) ^ 2) →
      let tv : ℤ → ℝ := fun d => ∑' k : ℤ, transferPowBin a aStar r d k * v k
      (∀ d, 0 ≤ tv d) ∧
      (∀ d, Summable (fun k : ℤ => transferPowBin a aStar r d k * v k)) ∧
      Summable tv ∧
      Summable (fun d : ℤ => (tv d) ^ 2) ∧
      ∑' d : ℤ, (tv d) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 * ∑' k : ℤ, (v k) ^ 2 ∧
      ∑' d : ℤ, tv d ≤ (∑' k : ℤ, v k) + ((2 : ℝ) ^ r - 1) * Real.sqrt (∑' k : ℤ, (v k) ^ 2)
  | 0, v, hv0, hv1, hv2 => by
    intro tv
    have htv : tv = v := by
      ext d; dsimp only [tv, transferPowBin]
      have heq : (fun k : ℤ => (if d = k then (1 : ℝ) else 0) * v k) =
          fun k => if k = d then v k else 0 := by
        ext k; by_cases h : k = d
        · subst h; simp
        · have h' : d ≠ k := Ne.symm h; simp [h, h']
      rw [heq, tsum_ite_eq]
    rw [htv]
    refine ⟨hv0, fun d => ?_, hv1, hv2, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {d}) fun k hk => ?_
      have hne : d ≠ k := by intro heq; exact hk (by simp [heq])
      simp [transferPowBin, hne]
    · simp
    · simp
  | r + 1, v, hv0, hv1, hv2 => by
    intro tv
    have hih := applyTransferPow_props ha0 ha1 hs0 hs1 r hv0 hv1 hv2
    set u : ℤ → ℝ := fun d => ∑' k : ℤ, transferPowBin a aStar r d k * v k
    have ⟨hu0, hu_k, hu1, hu2, hu2_le, hu1_le⟩ := hih
    have hwalk := applyWalk_l1_l2 ha0 ha1 hs0 hs1 hu0 hu1 hu2
    set w : ℤ → ℝ := fun d => ∑' x : ℤ, walkKernel a aStar d x * u x
    have ⟨hw0, hw_x, hw1, hw_sum, hw2, hw2_le⟩ := hwalk
    -- First show tv d = (if d = 0 then 2 else 1) * w d via nonneg Tonelli
    have htv_eq : ∀ d : ℤ,
        Summable (fun k : ℤ => transferPowBin a aStar (r + 1) d k * v k) ∧
        tv d = (if d = 0 then (2 : ℝ) else 1) * w d := by
      intro d
      have hB0 : 0 ≤ (if d = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
      have hprod : Summable (fun p : ℤ × ℤ =>
          walkKernel a aStar d p.1 * (transferPowBin a aStar r p.1 p.2 * v p.2)) := by
        rw [summable_prod_of_nonneg (fun p =>
          mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d p.1)
            (mul_nonneg (transferPowBin_nonneg ha0 ha1 hs0 hs1 r p.1 p.2) (hv0 p.2)))]
        refine ⟨fun x => (hu_k x).mul_left (walkKernel a aStar d x), ?_⟩
        have heq : (fun x : ℤ => ∑' k : ℤ, walkKernel a aStar d x *
              (transferPowBin a aStar r x k * v k)) =
            fun x : ℤ => walkKernel a aStar d x * u x := by
          ext x; exact tsum_mul_left
        dsimp only; rw [heq]; exact hw_x d
      have hprod_swap := summable_prod_swap
        (f := fun x k => walkKernel a aStar d x * (transferPowBin a aStar r x k * v k)) hprod
      have hsplit_sw := (summable_prod_of_nonneg (fun p : ℤ × ℤ =>
        mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d p.2)
          (mul_nonneg (transferPowBin_nonneg ha0 ha1 hs0 hs1 r p.2 p.1) (hv0 p.1)))).mp hprod_swap
      have hsumm_k : Summable (fun k : ℤ => transferPowBin a aStar (r + 1) d k * v k) := by
        have heq : (fun k : ℤ => transferPowBin a aStar (r + 1) d k * v k) =
            fun k : ℤ => (if d = 0 then (2 : ℝ) else 1) *
              ∑' x : ℤ, walkKernel a aStar d x * (transferPowBin a aStar r x k * v k) := by
          ext k; simp only [transferPowBin]
          rw [mul_assoc, ← tsum_mul_right]
          congr 1; congr 1; ext x; ring
        rw [heq]
        exact hsplit_sw.2.mul_left (if d = 0 then (2 : ℝ) else 1)
      refine ⟨hsumm_k, ?_⟩
      dsimp only [tv]
      have heq : (fun k : ℤ => transferPowBin a aStar (r + 1) d k * v k) =
          fun k : ℤ => (if d = 0 then (2 : ℝ) else 1) *
            ∑' x : ℤ, walkKernel a aStar d x * (transferPowBin a aStar r x k * v k) := by
        ext k; simp only [transferPowBin]
        rw [mul_assoc, ← tsum_mul_right]
        congr 1; congr 1; ext x; ring
      rw [heq, tsum_mul_left]
      congr 1
      calc ∑' k : ℤ, ∑' x : ℤ, walkKernel a aStar d x * (transferPowBin a aStar r x k * v k)
          = ∑' p : ℤ × ℤ, walkKernel a aStar d p.2 * (transferPowBin a aStar r p.2 p.1 * v p.1) :=
            hprod_swap.tsum_prod.symm
        _ = ∑' p : ℤ × ℤ, walkKernel a aStar d p.1 * (transferPowBin a aStar r p.1 p.2 * v p.2) :=
            tsum_prod_swap (f := fun x k => walkKernel a aStar d x *
              (transferPowBin a aStar r x k * v k))
        _ = ∑' x : ℤ, ∑' k : ℤ, walkKernel a aStar d x * (transferPowBin a aStar r x k * v k) :=
            hprod.tsum_prod
        _ = ∑' x : ℤ, walkKernel a aStar d x * u x := by
            congr 1; ext x; exact tsum_mul_left
    have htv_fun : tv = fun d : ℤ => (if d = 0 then (2 : ℝ) else 1) * w d :=
      funext fun d => (htv_eq d).2
    have htv0 : ∀ d, 0 ≤ tv d := fun d => by
      rw [(htv_eq d).2]
      exact mul_nonneg (by split_ifs <;> norm_num) (hw0 d)
    have htv1 : Summable tv := by
      rw [htv_fun]
      exact Summable.of_nonneg_of_le
        (fun d => mul_nonneg (by split_ifs <;> norm_num) (hw0 d))
        (fun d => mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (hw0 d))
        (hw1.mul_left 2)
    have htv2 : Summable (fun d : ℤ => (tv d) ^ 2) := by
      rw [htv_fun]
      exact Summable.of_nonneg_of_le
        (fun d => sq_nonneg _)
        (fun d => by
          have hB2 : (if d = 0 then (2 : ℝ) else 1) ^ 2 ≤ 4 := by split_ifs <;> norm_num
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hB2 (sq_nonneg (w d)))
        (hw2.mul_left 4)
    have htv2_le : ∑' d : ℤ, (tv d) ^ 2 ≤ ((2 : ℝ) ^ (r + 1)) ^ 2 * ∑' k : ℤ, (v k) ^ 2 := by
      have hstep : ∑' d : ℤ, (tv d) ^ 2 ≤ 4 * ∑' d : ℤ, (w d) ^ 2 := by
        calc ∑' d : ℤ, (tv d) ^ 2
            ≤ ∑' d : ℤ, 4 * (w d) ^ 2 := htv2.tsum_le_tsum (fun d => by
              rw [(htv_eq d).2, mul_pow]
              have hB2 : (if d = 0 then (2 : ℝ) else 1) ^ 2 ≤ 4 := by split_ifs <;> norm_num
              exact mul_le_mul_of_nonneg_right hB2 (sq_nonneg (w d))) (hw2.mul_left 4)
          _ = 4 * ∑' d : ℤ, (w d) ^ 2 := tsum_mul_left
      calc ∑' d : ℤ, (tv d) ^ 2
          ≤ 4 * ∑' d : ℤ, (w d) ^ 2 := hstep
        _ ≤ 4 * ∑' k : ℤ, (u k) ^ 2 := mul_le_mul_of_nonneg_left hw2_le (by norm_num)
        _ ≤ 4 * (((2 : ℝ) ^ r) ^ 2 * ∑' k : ℤ, (v k) ^ 2) :=
            mul_le_mul_of_nonneg_left hu2_le (by norm_num)
        _ = ((2 : ℝ) ^ (r + 1)) ^ 2 * ∑' k : ℤ, (v k) ^ 2 := by rw [pow_succ]; ring
    have htv_sum_eq : ∑' d : ℤ, tv d = (∑' d : ℤ, w d) + w 0 := by
      rw [htv_fun]
      have heq : (fun d : ℤ => (if d = 0 then (2 : ℝ) else 1) * w d) =
          fun d : ℤ => w d + (if d = 0 then w 0 else 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp; ring
        · simp [hd]
      have h0s : Summable (fun d : ℤ => if d = 0 then w 0 else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun d hd => by simp_all)
      rw [heq, hw1.tsum_add h0s, tsum_ite_eq]
    have hw0_le : w 0 ≤ (2 : ℝ) ^ r * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
      have hsq : (w 0) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 * ∑' k : ℤ, (v k) ^ 2 := by
        have h1 : (w 0) ^ 2 ≤ ∑' d : ℤ, (w d) ^ 2 := by
          simpa using hw2.sum_le_tsum {0} (fun j _ => sq_nonneg (w j))
        exact h1.trans (hw2_le.trans hu2_le)
      have hroot : w 0 = Real.sqrt ((w 0) ^ 2) := (Real.sqrt_sq (hw0 0)).symm
      rw [hroot]
      calc Real.sqrt ((w 0) ^ 2)
          ≤ Real.sqrt (((2 : ℝ) ^ r) ^ 2 * ∑' k : ℤ, (v k) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (((2 : ℝ) ^ r) ^ 2) * Real.sqrt (∑' k : ℤ, (v k) ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = (2 : ℝ) ^ r * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
    have htv1_le : ∑' d : ℤ, tv d ≤
        (∑' k : ℤ, v k) + ((2 : ℝ) ^ (r + 1) - 1) * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
      rw [htv_sum_eq, hw_sum]
      have hpow : (2 : ℝ) ^ (r + 1) - 1 = ((2 : ℝ) ^ r - 1) + (2 : ℝ) ^ r := by rw [pow_succ]; ring
      rw [hpow, add_mul]
      linarith
    exact ⟨htv0, fun d => (htv_eq d).1, htv1, htv2, htv2_le, htv1_le⟩

/-- One-step `blockMixKernel` iteration properties: preserves `v ≥ 0`, `ℓ¹`, `ℓ²`,
contracts `‖M_K v‖₂ ≤ U_K ‖v‖₂`, and telescopes `∑ (M_K v) ≤ ∑ v + (2^K - 1) ‖v‖₂`. -/
lemma applyBlockMix_props {a θ : ℝ} {K : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1)
    (hK : 1 ≤ K)
    {v : ℤ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : Summable v) (hv2 : Summable (fun k => (v k) ^ 2)) :
    let mv : ℤ → ℝ := fun d => ∑' k : ℤ, blockMixKernel a θ K d k * v k
    (∀ d, 0 ≤ mv d) ∧
    (∀ d, Summable (fun k : ℤ => blockMixKernel a θ K d k * v k)) ∧
    Summable mv ∧
    Summable (fun d : ℤ => (mv d) ^ 2) ∧
    Real.sqrt (∑' d : ℤ, (mv d) ^ 2) ≤ pureDiscreteOpBound a θ K * Real.sqrt (∑' k : ℤ, (v k) ^ 2) ∧
    ∑' d : ℤ, mv d ≤ (∑' k : ℤ, v k) + ((2 : ℝ) ^ K - 1) * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
  intro mv
  have hrm : (1 - a) * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have ⟨hap0, hap1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrp
  have ⟨ham0, ham1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrm
  set ap := 1 - (1 - a) * Real.exp θ
  set am := 1 - (1 - a) * Real.exp (-θ)
  have hp := applyTransferPow_props ha0 ha1 hap0 hap1 K hv0 hv1 hv2
  have hm := applyTransferPow_props ha0 ha1 ham0 ham1 K hv0 hv1 hv2
  set vp : ℤ → ℝ := fun d => ∑' k : ℤ, transferPowBin a ap K d k * v k
  set vm : ℤ → ℝ := fun d => ∑' k : ℤ, transferPowBin a am K d k * v k
  have ⟨hvp0, hvp_k, hvp1, hvp2, _, hvp1_le⟩ := hp
  have ⟨hvm0, hvm_k, hvm1, hvm2, _, hvm1_le⟩ := hm
  have hmv_k : ∀ d, Summable (fun k : ℤ => blockMixKernel a θ K d k * v k) := by
    intro d
    have heq : (fun k : ℤ => blockMixKernel a θ K d k * v k) =
        fun k : ℤ => (1 / 2 : ℝ) * (transferPowBin a ap K d k * v k + transferPowBin a am K d k * v k) := by
      ext k; unfold blockMixKernel; dsimp only [ap, am]; ring
    rw [heq]
    exact ((hvp_k d).add (hvm_k d)).mul_left (1 / 2 : ℝ)
  have hmv_eq : ∀ d, mv d = (1 / 2 : ℝ) * (vp d + vm d) := by
    intro d; dsimp only [mv, vp, vm]
    have heq : (fun k : ℤ => blockMixKernel a θ K d k * v k) =
        fun k : ℤ => (1 / 2 : ℝ) * (transferPowBin a ap K d k * v k + transferPowBin a am K d k * v k) := by
      ext k; unfold blockMixKernel; dsimp only [ap, am]; ring
    rw [heq, tsum_mul_left, (hvp_k d).tsum_add (hvm_k d)]
  have hmv_fun : mv = fun d => (1 / 2 : ℝ) * (vp d + vm d) := funext hmv_eq
  have hmv0 : ∀ d, 0 ≤ mv d := fun d => by rw [hmv_eq d]; linarith [hvp0 d, hvm0 d]
  have hmv1 : Summable mv := by
    rw [hmv_fun]; exact (hvp1.add hvm1).mul_left (1 / 2 : ℝ)
  have hmv2 : Summable (fun d : ℤ => (mv d) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun d => sq_nonneg _) (fun d => ?_)
      ((hvp2.add hvm2).mul_left (1 / 2 : ℝ))
    rw [hmv_eq d]
    have hsq : 0 ≤ (vp d - vm d) ^ 2 := sq_nonneg _
    nlinarith
  -- Apply blockMix_l2_norm_le_pureDiscrete with f = mv, g = v
  have hmv_norm : Real.sqrt (∑' d : ℤ, (mv d) ^ 2) ≤
      pureDiscreteOpBound a θ K * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
    have hbil := blockMix_l2_norm_le_pureDiscrete a θ K ha0 ha1 hθ hrp hrp_e hK mv v hmv2 hv2
    have hlhs : ∑' d : ℤ, ∑' k : ℤ, mv d * blockMixKernel a θ K d k * v k =
        ∑' d : ℤ, (mv d) ^ 2 := by
      congr 1; ext d
      have heq : (fun k : ℤ => mv d * blockMixKernel a θ K d k * v k) =
          fun k : ℤ => mv d * (blockMixKernel a θ K d k * v k) := by ext k; ring
      rw [heq, tsum_mul_left]
      change mv d * mv d = (mv d) ^ 2
      ring
    rw [hlhs, abs_of_nonneg (tsum_nonneg fun d => sq_nonneg (mv d))] at hbil
    set N := Real.sqrt (∑' d : ℤ, (mv d) ^ 2)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hNsq : N * N = ∑' d : ℤ, (mv d) ^ 2 := Real.mul_self_sqrt (tsum_nonneg fun d => sq_nonneg _)
    by_cases hNzero : N = 0
    · rw [hNzero]
      have hU0 : 0 ≤ pureDiscreteOpBound a θ K := by
        have hbil0 := blockMix_l2_norm_le_pureDiscrete a θ K ha0 ha1 hθ hrp hrp_e hK
          (fun d => if d = 0 then (1 : ℝ) else 0) (fun k => if k = 0 then (1 : ℝ) else 0)
          (summable_of_ne_finset_zero (s := {0}) (fun d hd => by
            have hne : d ≠ 0 := by simpa using hd
            simp [hne]))
          (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
            have hne : k ≠ 0 := by simpa using hk
            simp [hne]))
        have hs1 : ∑' d : ℤ, (if d = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
          have : (fun d : ℤ => (if d = 0 then (1 : ℝ) else 0) ^ 2) =
              fun d => if d = 0 then (1 : ℝ) else 0 := by ext d; split_ifs <;> norm_num
          rw [this, tsum_ite_eq]
        rw [hs1, Real.sqrt_one, mul_one, mul_one] at hbil0
        exact (abs_nonneg _).trans hbil0
      exact mul_nonneg hU0 (Real.sqrt_nonneg _)
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNzero)
      rw [← hNsq] at hbil
      nlinarith
  have hmv1_le : ∑' d : ℤ, mv d ≤
      (∑' k : ℤ, v k) + ((2 : ℝ) ^ K - 1) * Real.sqrt (∑' k : ℤ, (v k) ^ 2) := by
    rw [hmv_fun, tsum_mul_left, hvp1.tsum_add hvm1]
    linarith
  exact ⟨hmv0, hmv_k, hmv1, hmv2, hmv_norm, hmv1_le⟩

lemma pureDiscreteOpBound_ge_one {a θ : ℝ} {K : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1) :
    1 ≤ pureDiscreteOpBound a θ K := by
  unfold pureDiscreteOpBound; dsimp only
  have hrm : (1 - a) * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have ⟨hap0, _, hρtp0, hρtp1, hatp0, hatp1⟩ := tilted_param_bounds ha0 ha1 hrp
  have ⟨ham0, _, hρtm0, hρtm1, hatm0, hatm1⟩ := tilted_param_bounds ha0 ha1 hrm
  set ρtp := (1 - a) * Real.exp (θ / 2)
  set rp := 2 * ρtp / (1 + ρtp ^ 2)
  have ⟨_, hρtp_rp, hrp1⟩ := bin_eigRoot_bounds hatp0 hatp1
  have hrp1' : rp < 1 := by
    have : 1 - (1 - ρtp) = ρtp := by ring
    rwa [this] at hrp1
  have hrp0 : 0 < rp := by positivity
  have hrp2_ep : rp ^ 2 * Real.exp θ < 1 := by
    have he : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : (rp * Real.exp (θ / 2)) ^ 2 = rp ^ 2 * Real.exp θ := by
      calc (rp * Real.exp (θ / 2)) ^ 2 = rp ^ 2 * (Real.exp (θ / 2) * Real.exp (θ / 2)) := by ring
        _ = rp ^ 2 * Real.exp θ := by rw [he]
    have hpos : 0 < rp * Real.exp (θ / 2) := by positivity
    nlinarith
  have hrp2_em : rp ^ 2 * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrp2_lt1 : rp ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg rp]
  have hN2_nn : 0 ≤ 1 / (1 - rp ^ 2 * Real.exp (-θ)) +
      (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ) := by
    have h1 : 0 < 1 - rp ^ 2 * Real.exp (-θ) := by linarith
    have h2 : 0 < 1 - rp ^ 2 * Real.exp θ := by linarith
    positivity
  have hN0_nn : 0 ≤ (1 + rp ^ 2) / (1 - rp ^ 2) := by
    have : 0 < 1 - rp ^ 2 := by nlinarith
    positivity
  have hαp_nn : 0 ≤ (a * (1 - (1 - a) * Real.exp θ) / (1 - ρtp) ^ 2) ^ K *
      (2 * (1 + ρtp ^ 2) / (2 - (1 - ρtp)) ^ 2) ^ K * (1 - rp ^ 2) / 4 := by
    have h1r : 0 ≤ 1 - rp ^ 2 := by nlinarith
    have h2a : 0 < 2 - (1 - ρtp) := by linarith
    positivity
  have hαmax_nn : 0 ≤ max
      ((a * (1 - (1 - a) * Real.exp θ) / (1 - ρtp) ^ 2) ^ K *
        (2 * (1 + ρtp ^ 2) / (2 - (1 - ρtp)) ^ 2) ^ K * (1 - rp ^ 2) / 4)
      ((a * (1 - (1 - a) * Real.exp (-θ)) / (1 - (1 - a) * Real.exp (-θ / 2)) ^ 2) ^ K *
        (2 * (1 + ((1 - a) * Real.exp (-θ / 2)) ^ 2) /
          (2 - (1 - (1 - a) * Real.exp (-θ / 2))) ^ 2) ^ K *
        (1 - (2 * ((1 - a) * Real.exp (-θ / 2)) /
          (1 + ((1 - a) * Real.exp (-θ / 2)) ^ 2)) ^ 2) / 4) :=
    le_trans hαp_nn (le_max_left _ _)
  have ht1 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have ht2 : 0 ≤ max _ _ * ((1 / (1 - rp ^ 2 * Real.exp (-θ)) +
      (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ)) + (1 + rp ^ 2) / (1 - rp ^ 2)) :=
    mul_nonneg hαmax_nn (add_nonneg hN2_nn hN0_nn)
  have ht3 : 0 ≤ max _ _ * Real.sqrt (2 * ((1 / (1 - rp ^ 2 * Real.exp (-θ)) +
      (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ)) + (1 + rp ^ 2) / (1 - rp ^ 2))) :=
    mul_nonneg hαmax_nn (Real.sqrt_nonneg _)
  linarith

/-- Iterated `blockMixKernel` invariants on `δ₀` for all `b : ℕ`. -/
lemma blockMix_iter_invariants {a θ : ℝ} {K : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1)
    (hK : 1 ≤ K) :
    ∀ b : ℕ,
      let v : ℤ → ℝ := Nat.iterate (fun u d' => ∑' k : ℤ, blockMixKernel a θ K d' k * u k) b
        (fun d' => if d' = 0 then (1 : ℝ) else 0)
      (∀ d, 0 ≤ v d) ∧
      Summable v ∧
      Summable (fun d : ℤ => (v d) ^ 2) ∧
      Real.sqrt (∑' d : ℤ, (v d) ^ 2) ≤ (pureDiscreteOpBound a θ K) ^ b ∧
      ∑' d : ℤ, v d ≤ 1 + ((2 : ℝ) ^ K - 1) * ∑ s ∈ Finset.range b, (pureDiscreteOpBound a θ K) ^ s
  | 0 => by
    intro v
    have hv : v = fun d' => if d' = 0 then (1 : ℝ) else 0 := rfl
    rw [hv]
    have hs1 : Summable (fun d' : ℤ => if d' = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun d hd => by simp_all)
    have hsq : (fun d' : ℤ => (if d' = 0 then (1 : ℝ) else 0) ^ 2) =
        fun d' => if d' = 0 then (1 : ℝ) else 0 := by ext d'; split_ifs <;> norm_num
    refine ⟨fun d => by dsimp only; split_ifs <;> norm_num, hs1, by rw [hsq]; exact hs1, ?_, ?_⟩
    · rw [hsq, tsum_ite_eq, Real.sqrt_one, pow_zero]
    · rw [tsum_ite_eq]; simp
  | b + 1 => by
    intro v
    have hih := blockMix_iter_invariants ha0 ha1 hθ hrp hrp_e hK b
    set u : ℤ → ℝ := Nat.iterate (fun w d' => ∑' k : ℤ, blockMixKernel a θ K d' k * w k) b
      (fun d' => if d' = 0 then (1 : ℝ) else 0)
    have ⟨hu0, hu1, hu2, hunorm, husum⟩ := hih
    have hv_step : v = fun d' => ∑' k : ℤ, blockMixKernel a θ K d' k * u k :=
      Function.iterate_succ_apply' (fun w d' => ∑' k : ℤ, blockMixKernel a θ K d' k * w k) b _
    rw [hv_step]
    have ⟨hv0, _, hv1, hv2, hvnorm, hvsum⟩ :=
      applyBlockMix_props ha0 ha1 hθ hrp hrp_e hK hu0 hu1 hu2
    have hU1 : 1 ≤ pureDiscreteOpBound a θ K :=
      pureDiscreteOpBound_ge_one ha0 ha1 hθ hrp hrp_e
    have h2K : (0 : ℝ) ≤ (2 : ℝ) ^ K - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      linarith
    refine ⟨hv0, hv1, hv2, ?_, ?_⟩
    · calc Real.sqrt (∑' d : ℤ, (∑' k : ℤ, blockMixKernel a θ K d k * u k) ^ 2)
          ≤ pureDiscreteOpBound a θ K * Real.sqrt (∑' k : ℤ, (u k) ^ 2) := hvnorm
        _ ≤ pureDiscreteOpBound a θ K * (pureDiscreteOpBound a θ K) ^ b :=
            mul_le_mul_of_nonneg_left hunorm (by linarith)
        _ = (pureDiscreteOpBound a θ K) ^ (b + 1) := by rw [pow_succ']
    · rw [Finset.sum_range_succ, mul_add]
      calc ∑' d : ℤ, ∑' k : ℤ, blockMixKernel a θ K d k * u k
          ≤ (∑' k : ℤ, u k) + ((2 : ℝ) ^ K - 1) * Real.sqrt (∑' k : ℤ, (u k) ^ 2) := hvsum
        _ ≤ (1 + ((2 : ℝ) ^ K - 1) * ∑ s ∈ Finset.range b, (pureDiscreteOpBound a θ K) ^ s) +
              ((2 : ℝ) ^ K - 1) * (pureDiscreteOpBound a θ K) ^ b := by
            gcongr
        _ = 1 + (((2 : ℝ) ^ K - 1) * ∑ s ∈ Finset.range b, (pureDiscreteOpBound a θ K) ^ s +
              ((2 : ℝ) ^ K - 1) * (pureDiscreteOpBound a θ K) ^ b) := by ring

/-- **Lemma 1.1:** Exact `δ₀` telescoping bound on `ℓ²(ℤ)`. -/
theorem blockMix_telescoping_bound
    (a θ : ℝ) (K : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1)
    (hK : 1 ≤ K) (b : ℕ) (hb : 1 ≤ b) :
    ∑' d : ℤ,
      (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
        (fun d' => if d' = 0 then (1 : ℝ) else 0)) d ≤
      (b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b := by
  have hinv := (blockMix_iter_invariants ha0 ha1 hθ hrp hrp_e hK b).2.2.2.2
  set U := pureDiscreteOpBound a θ K
  have hU1 : 1 ≤ U := pureDiscreteOpBound_ge_one ha0 ha1 hθ hrp hrp_e
  have hUb : 1 ≤ U ^ b := one_le_pow₀ hU1
  have hsum_le : ∑ s ∈ Finset.range b, U ^ s ≤ (b : ℝ) * U ^ b := by
    calc ∑ s ∈ Finset.range b, U ^ s
        ≤ ∑ _s ∈ Finset.range b, U ^ b := Finset.sum_le_sum fun s hs =>
          pow_le_pow_right₀ hU1 (Finset.mem_range.mp hs).le
      _ = (b : ℝ) * U ^ b := by simp
  have h2K : (0 : ℝ) ≤ (2 : ℝ) ^ K - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  calc ∑' d : ℤ,
        (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
          (fun d' => if d' = 0 then (1 : ℝ) else 0)) d
      ≤ 1 + ((2 : ℝ) ^ K - 1) * ∑ s ∈ Finset.range b, U ^ s := hinv
    _ ≤ U ^ b + ((2 : ℝ) ^ K - 1) * ((b : ℝ) * U ^ b) := by
        linarith [mul_le_mul_of_nonneg_left hsum_le h2K]
    _ ≤ (b : ℝ) * (2 : ℝ) ^ K * U ^ b := by
        have hdiff : (b : ℝ) * (2 : ℝ) ^ K * U ^ b -
            (U ^ b + ((2 : ℝ) ^ K - 1) * ((b : ℝ) * U ^ b)) = ((b : ℝ) - 1) * U ^ b := by ring
        have hnn : 0 ≤ ((b : ℝ) - 1) * U ^ b := mul_nonneg (by linarith) (by linarith)
        linarith

/-! ### Part 3: Elementary Calculus Helpers & Theorem E (`SI-07b` Analytic Bounds) -/

lemma exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  let f' : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (2 - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ) using 1; ring
    exact h1.sub (Real.hasDerivAt_exp t)
  have hf'_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f' t := by
    intro t ht
    have hmono : MonotoneOn f' (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s _ => (hf'_deriv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hf'_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hf'_deriv s).deriv]
        have hs1 : s ≤ 1 / 2 := (interior_subset hs).2.trans ht.2
        linarith [Real.exp_le_exp.mpr hs1]
    have hle := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [f', mul_zero, add_zero, Real.exp_zero, sub_self] at hle
    exact hle
  let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (h1.add h2).sub (Real.hasDerivAt_exp t)
  have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun s _ => (hf_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hf_deriv s).deriv]
      exact hf'_nn s ⟨(interior_subset hs).1, (interior_subset hs).2.trans hu1⟩
  have hle := hf_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, sub_self] at hle
  linarith

lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hc : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert hc using 1; ring
    convert (h1.add h2).sub h3 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun s _ => (hf_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hf_deriv s).deriv]
      linarith [Real.add_one_le_exp (-s)]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero,
    Real.exp_zero, sub_self] at hle
  linarith

lemma sinh_ge_self {u : ℝ} (hu0 : 0 ≤ u) : u ≤ Real.sinh u := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t :=
    fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun s _ => (hf_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hf_deriv s).deriv]
      have hcs := Real.cosh_sq_sub_sinh_sq s
      have hc0 := Real.cosh_pos s
      nlinarith [sq_nonneg (Real.sinh s)]
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, Real.sinh_zero, sub_self] at hle
  linarith

lemma cosh_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 / 2 + u ^ 4 / 12 := by
  have hcosh_le2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.cosh s ≤ 2 := by
    intro s hs
    rw [Real.cosh_eq]
    have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs.2
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    linarith [Real.exp_one_lt_d9]
  -- First show cosh t ≤ 1 + t^2 on [0, 1]
  have hcosh_quad : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ 1 + t ^ 2 := by
    intro t ht
    let g' : ℝ → ℝ := fun s => 2 * s - Real.sinh s
    have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (2 - Real.cosh s) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
      exact h1.sub (Real.hasDerivAt_sinh s)
    have hg'_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' s := by
      intro s hs
      have hmono : MonotoneOn g' (Set.Icc 0 s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
        · exact fun r _ => (hg'_deriv r).continuousAt.continuousWithinAt
        · exact fun r _ => (hg'_deriv r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [(hg'_deriv r).deriv]
          linarith [hcosh_le2 r ⟨(interior_subset hr).1, (interior_subset hr).2.trans hs.2⟩]
      have hle := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      simp only [g', mul_zero, Real.sinh_zero, sub_self] at hle
      exact hle
    let g : ℝ → ℝ := fun s => 1 + s ^ 2 - Real.cosh s
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
      exact h1.sub (Real.hasDerivAt_cosh s)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun r _ => (hg_deriv r).continuousAt.continuousWithinAt
      · exact fun r _ => (hg_deriv r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hg_deriv r).deriv]
        exact hg'_nn r ⟨(interior_subset hr).1, (interior_subset hr).2.trans ht.2⟩
    have hle := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [g, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.cosh_zero, sub_self] at hle
    linarith
  -- Now show f(t) = t^2 / 2 + t^4 / 12 - (cosh t - 1) ≥ 0 on [0, 1]
  let f' : ℝ → ℝ := fun s => s + s ^ 3 / 3 - Real.sinh s
  have hf'_deriv : ∀ s : ℝ, HasDerivAt f' (1 + s ^ 2 - Real.cosh s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => r ^ 3 / 3) (s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
    exact ((hasDerivAt_id' s).add h1).sub (Real.hasDerivAt_sinh s)
  have hf'_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' s := by
    intro s hs
    have hmono : MonotoneOn f' (Set.Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
      · exact fun r _ => (hf'_deriv r).continuousAt.continuousWithinAt
      · exact fun r _ => (hf'_deriv r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hf'_deriv r).deriv]
        linarith [hcosh_quad r ⟨(interior_subset hr).1, (interior_subset hr).2.trans hs.2⟩]
    have hle := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [f', zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, Real.sinh_zero, sub_self] at hle
    exact hle
  let f : ℝ → ℝ := fun s => s ^ 2 / 2 + s ^ 4 / 12 - (Real.cosh s - 1)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun r : ℝ => r ^ 4 / 12) (s ^ 3 / 3) s := by
      convert (hasDerivAt_pow 4 s).div_const (12 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun r : ℝ => Real.cosh r - 1) (Real.sinh s) s :=
      (Real.hasDerivAt_cosh s).sub_const 1
    exact (h1.add h2).sub h3
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun r _ => (hf_deriv r).continuousAt.continuousWithinAt
    · exact fun r _ => (hf_deriv r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hf_deriv r).deriv]
      exact hf'_nn r ⟨(interior_subset hr).1, (interior_subset hr).2.trans hu1⟩
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div,
    add_zero, Real.cosh_zero, sub_self] at hle
  linarith

lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  let f : ℝ → ℝ := fun t => t + t ^ 2 + Real.log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (1 + 2 * t - 1 / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (hasDerivAt_id' t).add hp
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hc : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t.ne').comp t (by simpa using (hasDerivAt_id' t).const_sub (1 : ℝ))
      convert hc using 1; field_simp [h1t.ne']
    convert h1.add h2 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ⟨ht.1, ht.2.trans hu1⟩).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hf_deriv t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hu1⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(interior_subset ht).1, (interior_subset ht).2.trans hu1⟩
      rw [(hf_deriv t ht').deriv]
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      have hrew : 1 + 2 * t - 1 / (1 - t) = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [hrew]
      exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) h1t.le
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero, Real.log_one] at hle
  linarith

/-- Bounds on the KL drift shift `g(θ) = ψ_G(θ) - ψ_G(-θ) - 2 θ ρ / a` for `0 ≤ θ ≤ a / 4`. -/
lemma kl_drift_bounds {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ0 : 0 ≤ θ) (hθa : θ ≤ a / 4) :
    let ρ := 1 - a
    let g := Real.log (a / (1 - ρ * Real.exp θ)) -
      Real.log (a / (1 - ρ * Real.exp (-θ))) - 2 * θ * (ρ / a)
    0 ≤ g ∧ g ≤ (8 / (3 * a ^ 3)) * θ ^ 3 := by
  dsimp only
  set ρ := 1 - a
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      0 < 1 - ρ * Real.exp t ∧ 0 < 1 - ρ * Real.exp (-t) ∧
      a ^ 2 / 2 ≤ a ^ 2 - 2 * ρ * (Real.cosh t - 1) := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.trans hθ1
    have hcm1 : Real.cosh t - 1 ≤ t ^ 2 := by
      have hc := cosh_sub_one_le ht.1 ht1
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht1]
      have h4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t, ht2_le1]
      linarith [sq_nonneg t]
    have hlow : a ^ 2 / 2 ≤ a ^ 2 - 2 * ρ * (Real.cosh t - 1) := by
      have ht_a : t ≤ a / 4 := ht.2.trans hθa
      have ht2_a : t ^ 2 ≤ a ^ 2 / 16 := by nlinarith [ht.1, ht_a]
      have h2t : 2 * ρ * (Real.cosh t - 1) ≤ 2 * t ^ 2 := by
        have hcm0 : 0 ≤ Real.cosh t - 1 := by
          have hcs := Real.cosh_sq_sub_sinh_sq t
          have hc0 := Real.cosh_pos t
          nlinarith [sq_nonneg (Real.sinh t)]
        nlinarith
      nlinarith
    have hprod : (1 - ρ * Real.exp t) * (1 - ρ * Real.exp (-t)) =
        a ^ 2 - 2 * ρ * (Real.cosh t - 1) := by
      rw [Real.cosh_eq]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hρeq : ρ = 1 - a := rfl
      nlinarith [hexp]
    have h2pos : 0 < 1 - ρ * Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      nlinarith
    have h1pos : 0 < 1 - ρ * Real.exp t := by
      have hpos : 0 < a ^ 2 - 2 * ρ * (Real.cosh t - 1) := by linarith [sq_pos_of_pos ha0]
      nlinarith
    exact ⟨h1pos, h2pos, hlow⟩
  let gfun : ℝ → ℝ := fun t =>
    Real.log (a / (1 - ρ * Real.exp t)) - Real.log (a / (1 - ρ * Real.exp (-t))) -
      2 * t * (ρ / a)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      HasDerivAt gfun
        (2 * ρ * (2 - a) * (Real.cosh t - 1) / (a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1)))) t := by
    intro t ht
    have ⟨h1pos, h2pos, hlow⟩ := hden_pos t ht
    have h1_d : HasDerivAt (fun s => Real.log (a / (1 - ρ * Real.exp s)))
        (ρ * Real.exp t / (1 - ρ * Real.exp t)) t := by
      have hsub : HasDerivAt (fun s => 1 - ρ * Real.exp s) (-(ρ * Real.exp t)) t := by
        simpa using ((Real.hasDerivAt_exp t).const_mul ρ).const_sub (1 : ℝ)
      have hinv : HasDerivAt (fun s => (1 - ρ * Real.exp s)⁻¹)
          (-(-(ρ * Real.exp t)) / (1 - ρ * Real.exp t) ^ 2) t :=
        hsub.inv h1pos.ne'
      have hdiv : HasDerivAt (fun s => a / (1 - ρ * Real.exp s))
          (a * (ρ * Real.exp t / (1 - ρ * Real.exp t) ^ 2)) t := by
        have hmul := hinv.const_mul a
        have hfun : (fun s => a * (1 - ρ * Real.exp s)⁻¹) = fun s => a / (1 - ρ * Real.exp s) := by
          ext s; rw [div_eq_mul_inv]
        rw [hfun] at hmul
        convert hmul using 1; ring
      have hlog := hdiv.log (div_pos ha0 h1pos).ne'
      convert hlog using 1
      field_simp [ha0.ne', h1pos.ne']
    have h2_d : HasDerivAt (fun s => Real.log (a / (1 - ρ * Real.exp (-s))))
        (-(ρ * Real.exp (-t) / (1 - ρ * Real.exp (-t)))) t := by
      have heneg : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hc : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        convert hc using 1; ring
      have hsub : HasDerivAt (fun s => 1 - ρ * Real.exp (-s)) (ρ * Real.exp (-t)) t := by
        have hc := (heneg.const_mul ρ).const_sub (1 : ℝ)
        convert hc using 1; ring
      have hinv : HasDerivAt (fun s => (1 - ρ * Real.exp (-s))⁻¹)
          (-(ρ * Real.exp (-t)) / (1 - ρ * Real.exp (-t)) ^ 2) t :=
        hsub.inv h2pos.ne'
      have hdiv : HasDerivAt (fun s => a / (1 - ρ * Real.exp (-s)))
          (a * (-(ρ * Real.exp (-t)) / (1 - ρ * Real.exp (-t)) ^ 2)) t := by
        have hmul := hinv.const_mul a
        have hfun : (fun s => a * (1 - ρ * Real.exp (-s))⁻¹) =
            fun s => a / (1 - ρ * Real.exp (-s)) := by
          ext s; rw [div_eq_mul_inv]
        rw [hfun] at hmul
        convert hmul using 1
      have hlog := hdiv.log (div_pos ha0 h2pos).ne'
      convert hlog using 1
      field_simp [ha0.ne', h2pos.ne']
    have h3_d : HasDerivAt (fun s => 2 * s * (ρ / a)) (2 * (ρ / a)) t := by
      have hc : HasDerivAt (fun s => (2 * (ρ / a)) * s) (2 * (ρ / a)) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * (ρ / a))
      have heq : (fun s => 2 * s * (ρ / a)) = fun s => (2 * (ρ / a)) * s := by ext s; ring
      rwa [heq]
    have htot := (h1_d.sub h2_d).sub h3_d
    convert htot using 1
    have hden_ne : (a ^ 2 - 2 * ρ * (Real.cosh t - 1) : ℝ) ≠ 0 := by
      have : 0 < a ^ 2 / 2 := by positivity
      linarith
    have hcm : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
    have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hprod_id : (1 - ρ * Real.exp t) * (1 - ρ * Real.exp (-t)) =
        a ^ 2 - 2 * ρ * (Real.cosh t - 1) := by
      rw [hcm]
      have h1 : (1 - ρ * Real.exp t) * (1 - ρ * Real.exp (-t)) =
          1 - ρ * (Real.exp t + Real.exp (-t)) + ρ ^ 2 * (Real.exp t * Real.exp (-t)) := by ring
      rw [h1, hexp, mul_one]
      dsimp only [ρ]; ring
    field_simp [ha0.ne', h1pos.ne', h2pos.ne', hden_ne]
    rw [hcm]
    have hLHS : 2 * ρ * (2 - a) * ((Real.exp t + Real.exp (-t)) / 2 - 1) *
        ((1 - ρ * Real.exp t) * (1 - ρ * Real.exp (-t))) =
        2 * ρ * (2 - a) * ((Real.exp t + Real.exp (-t)) / 2 - 1) *
        (a ^ 2 - 2 * ρ * ((Real.exp t + Real.exp (-t)) / 2 - 1)) := by
      rw [hprod_id, hcm]
    have hRHS_eq : ((ρ * Real.exp t * (1 - ρ * Real.exp (-t)) +
          ρ * Real.exp (-t) * (1 - ρ * Real.exp t)) * a -
          2 * ρ * ((1 - ρ * Real.exp t) * (1 - ρ * Real.exp (-t)))) =
        2 * ρ * (2 - a) * ((Real.exp t + Real.exp (-t)) / 2 - 1) := by
      have h1 : ρ * Real.exp t * (1 - ρ * Real.exp (-t)) +
          ρ * Real.exp (-t) * (1 - ρ * Real.exp t) =
          ρ * (Real.exp t + Real.exp (-t)) - 2 * ρ ^ 2 * (Real.exp t * Real.exp (-t)) := by ring
      rw [h1, hexp, mul_one, hprod_id, hcm]
      dsimp only [ρ]; ring
    nlinarith [hLHS, hRHS_eq]
  have hcm0 : ∀ t : ℝ, 0 ≤ Real.cosh t - 1 := fun t => by
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hc0 := Real.cosh_pos t
    nlinarith [sq_nonneg (Real.sinh t)]
  constructor
  · have hmono : MonotoneOn gfun (Set.Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ) ?_ ?_ ?_
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have ⟨_, _, hlow⟩ := hden_pos t ht'
        have hden0 : 0 < a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1)) := by
          have : 0 < a ^ 2 / 2 := by positivity
          exact mul_pos ha0 (by linarith)
        have hnum0 : 0 ≤ 2 * ρ * (2 - a) * (Real.cosh t - 1) := by
          have h2a : 0 ≤ 2 - a := by linarith
          exact mul_nonneg (mul_nonneg (by linarith) h2a) (hcm0 t)
        exact div_nonneg hnum0 hden0.le
    have hle := hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
    simp only [gfun, Real.exp_zero, neg_zero, mul_one, sub_self, mul_zero, zero_mul] at hle
    exact hle
  · let upper : ℝ → ℝ := fun t => (8 / (3 * a ^ 3)) * t ^ 3 - gfun t
    have hup_deriv : ∀ t ∈ Set.Icc (0 : ℝ) θ,
        HasDerivAt upper ((8 / a ^ 3) * t ^ 2 -
          2 * ρ * (2 - a) * (Real.cosh t - 1) / (a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1)))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (8 / (3 * a ^ 3)) * s ^ 3) ((8 / a ^ 3) * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (8 / (3 * a ^ 3)) using 1
        field_simp [ha0.ne']; ring
      exact h1.sub (hg_deriv t ht)
    have hmono : MonotoneOn upper (Set.Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ) ?_ ?_ ?_
      · exact fun t ht => (hup_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hup_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hup_deriv t ht').deriv]
        have ⟨_, _, hlow⟩ := hden_pos t ht'
        have ht1 : t ≤ 1 := ht'.2.trans hθ1
        have hcm_le : Real.cosh t - 1 ≤ t ^ 2 := by
          have hc := cosh_sub_one_le ht'.1 ht1
          have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht1]
          have h4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t, ht2_le1]
          linarith [sq_nonneg t]
        have hden_ge : a ^ 3 / 2 ≤ a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1)) := by
          have := mul_le_mul_of_nonneg_left hlow ha0.le
          linarith
        have hden_pos' : 0 < a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1)) := by
          have : 0 < a ^ 3 / 2 := by positivity
          linarith
        have hnum_le : 2 * ρ * (2 - a) * (Real.cosh t - 1) ≤ 4 * t ^ 2 := by
          have hcoef : 2 * ρ * (2 - a) ≤ 4 := by nlinarith
          have h1 : 2 * ρ * (2 - a) * (Real.cosh t - 1) ≤ 4 * (Real.cosh t - 1) :=
            mul_le_mul_of_nonneg_right hcoef (hcm0 t)
          linarith
        have hfrac : 2 * ρ * (2 - a) * (Real.cosh t - 1) /
            (a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1))) ≤ (8 / a ^ 3) * t ^ 2 := by
          rw [div_le_iff₀ hden_pos']
          have h1 : (8 / a ^ 3) * t ^ 2 * (a ^ 3 / 2) = 4 * t ^ 2 := by
            field_simp [ha0.ne']; ring
          have h2 : (8 / a ^ 3) * t ^ 2 * (a ^ 3 / 2) ≤
              (8 / a ^ 3) * t ^ 2 * (a * (a ^ 2 - 2 * ρ * (Real.cosh t - 1))) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
          linarith
        linarith
    have hle := hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
    simp only [upper, gfun, zero_pow (by norm_num : 3 ≠ 0), mul_zero, Real.exp_zero, neg_zero,
      mul_one, sub_self, zero_mul] at hle
    linarith

/-- Valid-parameter pack for `a ∈ (0, 1/500]`, `K = ⌊(41/2)/a²⌋`, `θ = (3/20) a²`. -/
lemma small_a_params_valid {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    a < 1 ∧ 0 < θ ∧ (1 - a) * Real.exp θ < 1 ∧
    (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1 ∧
    1 ≤ K ∧ (41 / 2 : ℝ) - (1 / 500 : ℝ) ^ 2 ≤ (K : ℝ) * a ^ 2 ∧
    (K : ℝ) * a ^ 2 ≤ 41 / 2 := by
  dsimp only
  set K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
  set θ : ℝ := (3 / 20 : ℝ) * a ^ 2
  have ha_lt1 : a < 1 := by linarith
  have hθ0 : 0 < θ := by positivity
  have ha2_le : a ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by nlinarith
  have hθ_le : θ ≤ 1 / 2 := by dsimp only [θ]; nlinarith
  have hexp_θ : Real.exp θ ≤ 1 + θ + θ ^ 2 := exp_le_one_add_add_sq hθ0.le hθ_le
  have hrp : (1 - a) * Real.exp θ < 1 := by
    have h1 : (1 - a) * (1 + θ + θ ^ 2) < 1 := by dsimp only [θ]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hexp_θ (by linarith : 0 ≤ 1 - a)]
  have hK_le : (K : ℝ) * a ^ 2 ≤ 41 / 2 := by
    have hfl : (K : ℝ) ≤ (41 / 2 : ℝ) / a ^ 2 := Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_right hfl (sq_nonneg a)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne'] at this
  have hK_ge : (41 / 2 : ℝ) - (1 / 500 : ℝ) ^ 2 ≤ (K : ℝ) * a ^ 2 := by
    have hfl : (41 / 2 : ℝ) / a ^ 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl (sq_pos_of_pos ha0)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne'] at hmul
    nlinarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by nlinarith
    exact_mod_cast this
  -- Show rp * exp(θ/2) < 1 via rp^2 * exp(θ) < 1
  have hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1 := by
    set ρtp := (1 - a) * Real.exp (θ / 2)
    set atp := 1 - ρtp
    set rp := 2 * ρtp / (1 + ρtp ^ 2)
    have hexp_half : Real.exp (θ / 2) ≤ 1 + θ / 2 + (θ / 2) ^ 2 :=
      exp_le_one_add_add_sq (by linarith) (by linarith)
    have hatp_ge : (9 / 10 : ℝ) * a ≤ atp := by
      have : ρtp ≤ (1 - a) * (1 + θ / 2 + (θ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_half (by linarith)
      dsimp only [atp, θ] at *
      nlinarith
    have ⟨_, _, hρtp0, hρtp1, hatp0, hatp1⟩ := tilted_param_bounds ha0 ha_lt1 hrp
    have h1mrp2 : 1 - rp ^ 2 = atp ^ 2 * (2 - atp) ^ 2 / (1 + ρtp ^ 2) ^ 2 := by
      have hid := (bin_eig_algebraic_ids hatp0 hatp1).1
      have h1 : 1 - atp = ρtp := by ring
      rwa [h1] at hid
    have hρtp_pos : 0 < ρtp := hρtp0
    have hρtp_lt1 : ρtp < 1 := hρtp1
    have h1mrp2_ge : (2 / 5 : ℝ) * a ^ 2 ≤ 1 - rp ^ 2 := by
      rw [h1mrp2]
      have hρtp2_le1 : ρtp ^ 2 ≤ 1 := by nlinarith only [hρtp_pos, hρtp_lt1]
      have hden_le : (1 + ρtp ^ 2) ^ 2 ≤ 4 := by nlinarith only [hρtp2_le1]
      have hden_pos : 0 < (1 + ρtp ^ 2) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      have h2atp : (3 / 2 : ℝ) ≤ 2 - atp := by
        have : atp ≤ a := by
          have h1e : 1 ≤ Real.exp (θ / 2) := Real.one_le_exp (by linarith)
          have hmul : (1 - a) * 1 ≤ (1 - a) * Real.exp (θ / 2) :=
            mul_le_mul_of_nonneg_left h1e (by linarith)
          dsimp only [atp, ρtp]; linarith
        linarith
      have hnum : (9 / 10 : ℝ) ^ 2 * a ^ 2 * (3 / 2 : ℝ) ^ 2 ≤ atp ^ 2 * (2 - atp) ^ 2 := by
        have h1 : (9 / 10 : ℝ) ^ 2 * a ^ 2 ≤ atp ^ 2 := by nlinarith only [hatp_ge, ha0]
        have h2 : (3 / 2 : ℝ) ^ 2 ≤ (2 - atp) ^ 2 := by nlinarith only [h2atp]
        exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
      have hleft : (2 / 5 : ℝ) * a ^ 2 * (1 + ρtp ^ 2) ^ 2 ≤ (2 / 5 : ℝ) * a ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      have hmid : (2 / 5 : ℝ) * a ^ 2 * 4 ≤ (9 / 10 : ℝ) ^ 2 * a ^ 2 * (3 / 2 : ℝ) ^ 2 := by
        have hcoef : (2 / 5 : ℝ) * 4 ≤ (9 / 10 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2 := by norm_num
        have hmul := mul_le_mul_of_nonneg_left hcoef (sq_nonneg a)
        linarith only [hmul]
      linarith only [hleft, hmid, hnum]
    have hrp2_ep : rp ^ 2 * Real.exp θ < 1 := by
      have hrp2_le : rp ^ 2 ≤ 1 - (2 / 5 : ℝ) * a ^ 2 := by linarith only [h1mrp2_ge]
      have hprod : (1 - (2 / 5 : ℝ) * a ^ 2) * (1 + θ + θ ^ 2) < 1 := by
        have hexp : (1 - (2 / 5 : ℝ) * a ^ 2) * (1 + θ + θ ^ 2) =
            1 - (1 / 4 : ℝ) * a ^ 2 - (3 / 80 : ℝ) * a ^ 4 - (9 / 1000 : ℝ) * a ^ 6 := by
          dsimp only [θ]; ring
        rw [hexp]
        have ha2p : 0 < a ^ 2 := sq_pos_of_pos ha0
        have ha4n : 0 ≤ a ^ 4 := pow_nonneg ha0.le 4
        have ha6n : 0 ≤ a ^ 6 := pow_nonneg ha0.le 6
        linarith only [ha2p, ha4n, ha6n]
      have h1m_nn : 0 ≤ 1 - (2 / 5 : ℝ) * a ^ 2 := by linarith only [ha2_le]
      have h1 : rp ^ 2 * Real.exp θ ≤ (1 - (2 / 5 : ℝ) * a ^ 2) * (1 + θ + θ ^ 2) :=
        mul_le_mul hrp2_le hexp_θ (Real.exp_pos _).le h1m_nn
      linarith only [h1, hprod]
    have hsq : (rp * Real.exp (θ / 2)) ^ 2 = rp ^ 2 * Real.exp θ := by
      have he : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
        rw [← Real.exp_add]; congr 1; ring
      calc (rp * Real.exp (θ / 2)) ^ 2 = rp ^ 2 * (Real.exp (θ / 2) * Real.exp (θ / 2)) := by ring
        _ = rp ^ 2 * Real.exp θ := by rw [he]
    by_contra hge
    push Not at hge
    have hge_sq : 1 ≤ (rp * Real.exp (θ / 2)) ^ 2 := by
      rw [sq]; exact one_le_mul_of_one_le_of_one_le hge hge
    rw [hsq] at hge_sq
    linarith only [hge_sq, hrp2_ep]
  exact ⟨ha_lt1, hθ0, hrp, hrp_e, hK1, hK_ge, hK_le⟩

/-- Helper 1 for Theorem E(1): uniform KL bound `pureDiscreteKLBound a θ K / (K * a^2) ≤ 26 / 10000`. -/
private lemma pure_discrete_KL_small_a
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    pureDiscreteKLBound a θ K / ((K : ℝ) * a ^ 2) ≤ 26 / 10000 := by
  dsimp only
  set a0 : ℝ := 1 / 500
  set c : ℝ := 41 / 2
  set β : ℝ := 3 / 20
  set K : ℕ := Nat.floor (c / a ^ 2)
  set θ : ℝ := β * a ^ 2
  set ρ : ℝ := 1 - a
  have ⟨ha_lt1, hθ0, hrp, _, hK1, hK_ge, hK_le⟩ := small_a_params_valid ha0 ha1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKa2_pos : (0 : ℝ) < (K : ℝ) * a ^ 2 := by positivity
  unfold pureDiscreteKLBound; dsimp only
  set ψp := Real.log (a / (1 - ρ * Real.exp θ))
  set ψm := Real.log (a / (1 - ρ * Real.exp (-θ)))
  set μ := ρ / a
  set k2 := ρ / a ^ 2
  set k3 := ρ * (1 + ρ) / a ^ 3
  set k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
  set δ := ((K : ℝ) / 2) * (ψp - ψm - 2 * θ * μ)
  set EY2 := (K : ℝ) * k2
  set EY3 := (K : ℝ) * k3
  set EY4 := 3 * EY2 ^ 2 + (K : ℝ) * k4
  set EZ2 := θ ^ 2 * EY2 + δ ^ 2
  set EZ4 := θ ^ 4 * EY4 - 4 * θ ^ 3 * δ * EY3 + 6 * θ ^ 2 * δ ^ 2 * EY2 + δ ^ 4
  have hθa : θ ≤ a / 4 := by dsimp only [θ, β]; nlinarith
  have hθ1 : θ ≤ 1 := by linarith
  have hcm1 : Real.cosh θ - 1 ≤ θ ^ 2 / 2 + θ ^ 4 / 12 := cosh_sub_one_le hθ0.le hθ1
  have hcm0 : 0 ≤ Real.cosh θ - 1 := by
    have hcs := Real.cosh_sq_sub_sinh_sq θ
    have hc0 := Real.cosh_pos θ
    nlinarith [sq_nonneg (Real.sinh θ)]
  set u := (2 * ρ / a ^ 2) * (Real.cosh θ - 1)
  have hu0 : 0 ≤ u := by
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg a)) hcm0
  have hu_le : u ≤ (ρ / a ^ 2) * θ ^ 2 + (ρ / (6 * a ^ 2)) * θ ^ 4 := by
    have h1 : (2 * ρ / a ^ 2) * (Real.cosh θ - 1) ≤ (2 * ρ / a ^ 2) * (θ ^ 2 / 2 + θ ^ 4 / 12) :=
      mul_le_mul_of_nonneg_left hcm1 (div_nonneg (by dsimp only [ρ]; linarith) (sq_nonneg a))
    have h2 : (2 * ρ / a ^ 2) * (θ ^ 2 / 2 + θ ^ 4 / 12) =
        (ρ / a ^ 2) * θ ^ 2 + (ρ / (6 * a ^ 2)) * θ ^ 4 := by
      field_simp [ha0.ne']; ring
    linarith
  have hterm_t2 : (ρ / a ^ 2) * θ ^ 2 = ρ * β ^ 2 * a ^ 2 := by
    dsimp only [θ]
    calc (ρ / a ^ 2) * (β * a ^ 2) ^ 2 = (ρ * β ^ 2 * a ^ 2) * (a ^ 2 / a ^ 2) := by ring
      _ = ρ * β ^ 2 * a ^ 2 := by rw [div_self (sq_pos_of_pos ha0).ne', mul_one]
  have hterm_t4 : (ρ / (6 * a ^ 2)) * θ ^ 4 = ρ * β ^ 4 * a ^ 6 / 6 := by
    dsimp only [θ]
    calc (ρ / (6 * a ^ 2)) * (β * a ^ 2) ^ 4 = (ρ * β ^ 4 * a ^ 6 / 6) * (a ^ 2 / a ^ 2) := by ring
      _ = ρ * β ^ 4 * a ^ 6 / 6 := by rw [div_self (sq_pos_of_pos ha0).ne', mul_one]
  have hu_le' : u ≤ ρ * β ^ 2 * a ^ 2 + ρ * β ^ 4 * a ^ 6 / 6 := by
    rwa [hterm_t2, hterm_t4] at hu_le
  have hu_half : u ≤ 1 / 2 := by
    have ha2 : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have ha6 : a ^ 6 ≤ a0 ^ 2 := by
      have ha2_1 : a ^ 2 ≤ 1 := by dsimp only [a0] at ha2; linarith only [ha2]
      have ha4_1 : a ^ 4 ≤ a ^ 2 := by nlinarith only [sq_nonneg a, ha2_1]
      have ha6_2 : a ^ 6 ≤ a ^ 2 := by nlinarith only [sq_nonneg (a ^ 2), ha2_1, ha4_1]
      linarith only [ha6_2, ha2]
    have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
    have ht1_le : ρ * β ^ 2 * a ^ 2 ≤ 1 * β ^ 2 * a0 ^ 2 := by
      have h_1 : ρ * β ^ 2 ≤ 1 * β ^ 2 := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg β)
      exact mul_le_mul h_1 ha2 (sq_nonneg a) (by positivity)
    have ht2_le : ρ * β ^ 4 * a ^ 6 / 6 ≤ 1 * β ^ 4 * a0 ^ 2 / 6 := by
      have h_1 : ρ * β ^ 4 ≤ 1 * β ^ 4 := mul_le_mul_of_nonneg_right hρ1 (by positivity)
      have h_2 : ρ * β ^ 4 * a ^ 6 ≤ 1 * β ^ 4 * a0 ^ 2 :=
        mul_le_mul h_1 ha6 (pow_nonneg ha0.le 6) (by positivity)
      exact div_le_div_of_nonneg_right h_2 (by norm_num)
    have hnum : 1 * β ^ 2 * a0 ^ 2 + 1 * β ^ 4 * a0 ^ 2 / 6 ≤ 1 / 2 := by
      dsimp only [β, a0]; norm_num
    calc u ≤ ρ * β ^ 2 * a ^ 2 + ρ * β ^ 4 * a ^ 6 / 6 := hu_le'
      _ ≤ 1 * β ^ 2 * a0 ^ 2 + 1 * β ^ 4 * a0 ^ 2 / 6 := add_le_add ht1_le ht2_le
      _ ≤ 1 / 2 := hnum
  have hpsi_sum : ψp + ψm = -Real.log (1 - u) := by
    have hap0 : 0 < 1 - ρ * Real.exp θ := by linarith only [hrp]
    have ham0 : 0 < 1 - ρ * Real.exp (-θ) := by
      have hθ_pos : 0 < θ := hθ0
      have hle1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ_pos])
      have hmul : ρ * Real.exp (-θ) ≤ ρ * 1 := mul_le_mul_of_nonneg_left hle1 (by dsimp only [ρ]; linarith only [ha_lt1])
      have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith only [ha0]
      linarith only [hmul, hρ_lt1]
    have hprod : (a / (1 - ρ * Real.exp θ)) * (a / (1 - ρ * Real.exp (-θ))) = (1 - u)⁻¹ := by
      have h1mu : 1 - u = (1 - ρ * Real.exp θ) * (1 - ρ * Real.exp (-θ)) / a ^ 2 := by
        dsimp only [u]
        rw [Real.cosh_eq]
        have hexp : Real.exp θ * Real.exp (-θ) = 1 := by rw [← Real.exp_add]; simp
        have h1 : (1 - ρ * Real.exp θ) * (1 - ρ * Real.exp (-θ)) =
            1 - ρ * (Real.exp θ + Real.exp (-θ)) + ρ ^ 2 * (Real.exp θ * Real.exp (-θ)) := by ring
        rw [h1, hexp, mul_one]
        have hnum : a ^ 2 - 2 * ρ * ((Real.exp θ + Real.exp (-θ)) / 2 - 1) =
            1 - ρ * (Real.exp θ + Real.exp (-θ)) + ρ ^ 2 := by dsimp only [ρ]; ring
        rw [← hnum, sub_div, div_self (sq_pos_of_pos ha0).ne']
        ring
      rw [h1mu, inv_div, div_mul_div_comm, ← sq]
    rw [show ψp + ψm = Real.log ((a / (1 - ρ * Real.exp θ)) * (a / (1 - ρ * Real.exp (-θ)))) from
      (Real.log_mul (div_pos ha0 hap0).ne' (div_pos ha0 ham0).ne').symm,
      hprod, Real.log_inv]
  have hpsi_ub : ψp + ψm ≤ u + u ^ 2 := by
    rw [hpsi_sum]; exact neg_log_one_sub_le hu0 hu_half
  have ⟨hδ_raw0, hδ_raw_ub⟩ := kl_drift_bounds ha0 ha_lt1 hθ0.le hθa
  have hδ0 : 0 ≤ δ := mul_nonneg (by positivity) hδ_raw0
  have hδ_ub : δ ≤ (4 / 3 : ℝ) * c * β ^ 3 * a := by
    have h1 : δ ≤ ((K : ℝ) / 2) * ((8 / (3 * a ^ 3)) * θ ^ 3) :=
      mul_le_mul_of_nonneg_left hδ_raw_ub (by positivity)
    have h2 : ((K : ℝ) / 2) * ((8 / (3 * a ^ 3)) * θ ^ 3) =
        ((K : ℝ) * a ^ 2) * ((4 / 3 : ℝ) * β ^ 3 * a) := by
      dsimp only [θ]
      calc ((K : ℝ) / 2) * ((8 / (3 * a ^ 3)) * (β * a ^ 2) ^ 3)
          = (((K : ℝ) * a ^ 2) * ((4 / 3 : ℝ) * β ^ 3 * a)) * (a ^ 3 / a ^ 3) := by ring
        _ = ((K : ℝ) * a ^ 2) * ((4 / 3 : ℝ) * β ^ 3 * a) := by
            rw [div_self (pow_ne_zero 3 ha0.ne'), mul_one]
    have h3 : ((K : ℝ) * a ^ 2) * ((4 / 3 : ℝ) * β ^ 3 * a) ≤ c * ((4 / 3 : ℝ) * β ^ 3 * a) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h4 : c * ((4 / 3 : ℝ) * β ^ 3 * a) = (4 / 3 : ℝ) * c * β ^ 3 * a := by ring
    linarith only [h1, h2, h3, h4]
  have hu_small : u ≤ (23 / 1000 : ℝ) * a ^ 2 := by
    have ha2_1 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha_lt1]
    have ha4_1 : a ^ 4 ≤ 1 := by nlinarith only [sq_nonneg a, ha2_1]
    have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
    have h3 : ρ * β ^ 4 * a ^ 6 / 6 ≤ (β ^ 4 / 6) * a ^ 2 := by
      have h_a : a ^ 6 ≤ a ^ 2 := by
        have : a ^ 6 = a ^ 4 * a ^ 2 := by ring
        rw [this]; nlinarith only [sq_nonneg a, ha4_1]
      have h_1 : ρ * β ^ 4 ≤ β ^ 4 := by
        have hβ4 : 0 ≤ β ^ 4 := by positivity
        nlinarith only [hρ1, hβ4]
      have h_2 : ρ * β ^ 4 * a ^ 6 ≤ β ^ 4 * a ^ 2 :=
        mul_le_mul h_1 h_a (pow_nonneg ha0.le 6) (by positivity)
      exact (div_le_div_of_nonneg_right h_2 (by norm_num)).trans_eq (by ring)
    have h4 : ρ * β ^ 2 * a ^ 2 ≤ β ^ 2 * a ^ 2 := by
      have h_1 : ρ * β ^ 2 ≤ β ^ 2 := by nlinarith only [hρ1, sq_nonneg β]
      exact mul_le_mul_of_nonneg_right h_1 (sq_nonneg a)
    have hcoef : β ^ 2 + β ^ 4 / 6 ≤ 23 / 1000 := by dsimp only [β]; norm_num
    have hcomb : (β ^ 2 + β ^ 4 / 6) * a ^ 2 ≤ (23 / 1000 : ℝ) * a ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
    calc u ≤ ρ * β ^ 2 * a ^ 2 + ρ * β ^ 4 * a ^ 6 / 6 := hu_le'
      _ ≤ β ^ 2 * a ^ 2 + (β ^ 4 / 6) * a ^ 2 := add_le_add h4 h3
      _ = (β ^ 2 + β ^ 4 / 6) * a ^ 2 := by ring
      _ ≤ (23 / 1000 : ℝ) * a ^ 2 := hcomb
  -- Cancellation of leading θ^2 EY2 / 2 term
  have hlead : ((K : ℝ) / 2) * (ψp + ψm) - EZ2 / 2 ≤
      ((K : ℝ) / 2) * ((ρ / (6 * a ^ 2)) * θ ^ 4 + u ^ 2) := by
    have h1 : ((K : ℝ) / 2) * (ψp + ψm) ≤ ((K : ℝ) / 2) * (u + u ^ 2) :=
      mul_le_mul_of_nonneg_left hpsi_ub (by positivity)
    have h2 : ((K : ℝ) / 2) * (u + u ^ 2) - EZ2 / 2 ≤
        ((K : ℝ) / 2) * ((ρ / a ^ 2) * θ ^ 2 + (ρ / (6 * a ^ 2)) * θ ^ 4 + u ^ 2) -
          (θ ^ 2 * ((K : ℝ) * (ρ / a ^ 2))) / 2 := by
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hmul := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ (K : ℝ) / 2)
      dsimp only [EZ2, EY2, k2]
      linarith only [hmul, hδ2]
    linarith only [h1, h2]
  have hlead_div : (((K : ℝ) / 2) * ((ρ / (6 * a ^ 2)) * θ ^ 4 + u ^ 2)) / ((K : ℝ) * a ^ 2) ≤
      (1 / 2 : ℝ) * (β ^ 4 / 6 + (23 / 1000 : ℝ) ^ 2) * a0 ^ 2 := by
    rw [div_le_iff₀ hKa2_pos, hterm_t4]
    have hu2 : u ^ 2 ≤ (23 / 1000 : ℝ) ^ 2 * a ^ 4 := by nlinarith only [hu0, hu_small]
    have ha2_le : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have ha4_le : a ^ 4 ≤ a0 ^ 2 * a ^ 2 := by nlinarith only [ha2_le, sq_nonneg a]
    have hterm1 : ρ * β ^ 4 * a ^ 6 / 6 ≤ (β ^ 4 / 6) * a0 ^ 2 * a ^ 2 := by
      have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
      have ha4_1 : a ^ 4 ≤ a0 ^ 2 := by
        have ha2_1 : a ^ 2 ≤ 1 := by dsimp only [a0] at ha2_le; linarith only [ha2_le]
        nlinarith only [sq_nonneg a, ha2_1, ha2_le]
      have ha6_le : a ^ 6 ≤ a0 ^ 2 * a ^ 2 := by
        have : a ^ 6 = a ^ 4 * a ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right ha4_1 (sq_nonneg a)
      have h_1 : ρ * β ^ 4 ≤ β ^ 4 := by
        have hβ4 : 0 ≤ β ^ 4 := by positivity
        nlinarith only [hρ1, hβ4]
      have h_2 : ρ * β ^ 4 * a ^ 6 ≤ β ^ 4 * (a0 ^ 2 * a ^ 2) :=
        mul_le_mul h_1 ha6_le (pow_nonneg ha0.le 6) (by positivity)
      exact (div_le_div_of_nonneg_right h_2 (by norm_num)).trans_eq (by ring)
    have hsum_le : ρ * β ^ 4 * a ^ 6 / 6 + u ^ 2 ≤ (β ^ 4 / 6 + (23 / 1000 : ℝ) ^ 2) * a0 ^ 2 * a ^ 2 := by
      have h_u : u ^ 2 ≤ (23 / 1000 : ℝ) ^ 2 * a0 ^ 2 * a ^ 2 :=
        hu2.trans ((mul_le_mul_of_nonneg_left ha4_le (by positivity)).trans_eq (by ring))
      linarith only [hterm1, h_u]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (K : ℝ) / 2 by positivity)
    linarith only [hmul]
  -- Bound EZ4 / (12 * K * a^2)
  have hEY3_nn : 0 ≤ 4 * θ ^ 3 * δ * EY3 := by
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
    dsimp only [EY3, k3]; positivity
  have hEZ4_le : EZ4 ≤ θ ^ 4 * EY4 + 6 * θ ^ 2 * δ ^ 2 * EY2 + δ ^ 4 := by
    dsimp only [EZ4]; linarith only [hEY3_nn]
  have ht1 : (θ ^ 4 * (3 * EY2 ^ 2)) / (12 * ((K : ℝ) * a ^ 2)) ≤ (1 / 4 : ℝ) * c * β ^ 4 := by
    have heq : (θ ^ 4 * (3 * EY2 ^ 2)) / (12 * ((K : ℝ) * a ^ 2)) =
        (1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 * ρ ^ 2 := by
      dsimp only [θ, EY2, k2]
      calc (β * a ^ 2) ^ 4 * (3 * ((K : ℝ) * (ρ / a ^ 2)) ^ 2) / (12 * ((K : ℝ) * a ^ 2))
          = ((1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 * ρ ^ 2) *
              (((K : ℝ) * a ^ 6) / ((K : ℝ) * a ^ 6)) := by ring
        _ = (1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 * ρ ^ 2 := by
            rw [div_self (mul_ne_zero hKpos.ne' (pow_ne_zero 6 ha0.ne')), mul_one]
    rw [heq]
    have hρ2 : ρ ^ 2 ≤ 1 := by
      have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
      have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
      nlinarith only [hρ0, hρ1]
    have hβ4 : 0 ≤ β ^ 4 := by positivity
    have h1 : (1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 * ρ ^ 2 ≤
        (1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left hρ2 (by positivity)
    have h2 : (1 / 4 : ℝ) * ((K : ℝ) * a ^ 2) * β ^ 4 ≤ (1 / 4 : ℝ) * c * β ^ 4 := by
      have hK_le' : (K : ℝ) * a ^ 2 ≤ c := hK_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le' (by norm_num)) hβ4
    linarith only [h1, h2]
  have ht2 : (θ ^ 4 * ((K : ℝ) * k4)) / (12 * ((K : ℝ) * a ^ 2)) ≤ (1 / 2 : ℝ) * β ^ 4 * a0 ^ 2 := by
    have heq : (θ ^ 4 * ((K : ℝ) * k4)) / (12 * ((K : ℝ) * a ^ 2)) =
        β ^ 4 * a ^ 2 * (ρ * (1 + 4 * ρ + ρ ^ 2)) / 12 := by
      dsimp only [θ, k4]
      calc (β * a ^ 2) ^ 4 * ((K : ℝ) * (ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4)) / (12 * ((K : ℝ) * a ^ 2))
          = (β ^ 4 * a ^ 2 * (ρ * (1 + 4 * ρ + ρ ^ 2)) / 12) *
              (((K : ℝ) * a ^ 6) / ((K : ℝ) * a ^ 6)) := by ring
        _ = β ^ 4 * a ^ 2 * (ρ * (1 + 4 * ρ + ρ ^ 2)) / 12 := by
            rw [div_self (mul_ne_zero hKpos.ne' (pow_ne_zero 6 ha0.ne')), mul_one]
    rw [heq]
    have hpoly : ρ * (1 + 4 * ρ + ρ ^ 2) ≤ 6 := by
      have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
      have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
      nlinarith only [hρ0, hρ1]
    have ha2_le : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have hβ4 : 0 ≤ β ^ 4 := by positivity
    have h1 : β ^ 4 * a ^ 2 * (ρ * (1 + 4 * ρ + ρ ^ 2)) ≤ β ^ 4 * a ^ 2 * 6 :=
      mul_le_mul_of_nonneg_left hpoly (mul_nonneg hβ4 (sq_nonneg a))
    have h2 : β ^ 4 * a ^ 2 * 6 ≤ β ^ 4 * a0 ^ 2 * 6 := by
      have := mul_le_mul_of_nonneg_left ha2_le hβ4
      linarith only [this]
    exact (div_le_div_of_nonneg_right (h1.trans h2) (by norm_num)).trans_eq (by ring)
  have ht3 : (6 * θ ^ 2 * δ ^ 2 * EY2) / (12 * ((K : ℝ) * a ^ 2)) ≤
      (1 / 2 : ℝ) * β ^ 2 * ((4 / 3 : ℝ) * c * β ^ 3) ^ 2 * a0 ^ 2 := by
    have heq : (6 * θ ^ 2 * δ ^ 2 * EY2) / (12 * ((K : ℝ) * a ^ 2)) =
        (1 / 2 : ℝ) * β ^ 2 * ρ * δ ^ 2 := by
      dsimp only [θ, EY2, k2]
      calc 6 * (β * a ^ 2) ^ 2 * δ ^ 2 * ((K : ℝ) * (ρ / a ^ 2)) / (12 * ((K : ℝ) * a ^ 2))
          = ((1 / 2 : ℝ) * β ^ 2 * ρ * δ ^ 2) *
              (((K : ℝ) * a ^ 4) / ((K : ℝ) * a ^ 4)) := by ring
        _ = (1 / 2 : ℝ) * β ^ 2 * ρ * δ ^ 2 := by
            rw [div_self (mul_ne_zero hKpos.ne' (pow_ne_zero 4 ha0.ne')), mul_one]
    rw [heq]
    have hδ2 : δ ^ 2 ≤ ((4 / 3 : ℝ) * c * β ^ 3) ^ 2 * a0 ^ 2 := by
      have hcβ : 0 ≤ (4 / 3 : ℝ) * c * β ^ 3 := by positivity
      have h1 : δ ≤ (4 / 3 : ℝ) * c * β ^ 3 * a0 := by
        have hmul := mul_le_mul_of_nonneg_left ha1 hcβ
        linarith only [hδ_ub, hmul]
      nlinarith only [hδ0, h1]
    have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
    have h1 : (1 / 2 : ℝ) * β ^ 2 * ρ * δ ^ 2 ≤ (1 / 2 : ℝ) * β ^ 2 * 1 * δ ^ 2 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * β ^ 2 * δ ^ 2 := by positivity
      nlinarith only [hρ1, hnn]
    have h2 : (1 / 2 : ℝ) * β ^ 2 * δ ^ 2 ≤
        (1 / 2 : ℝ) * β ^ 2 * (((4 / 3 : ℝ) * c * β ^ 3) ^ 2 * a0 ^ 2) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    linarith only [h1, h2]
  have ht4 : δ ^ 4 / (12 * ((K : ℝ) * a ^ 2)) ≤
      ((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4 / (12 * (c - a0 ^ 2)) := by
    have hδ4 : δ ^ 4 ≤ ((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4 := by
      have hcβ : 0 ≤ (4 / 3 : ℝ) * c * β ^ 3 := by positivity
      have h1 : δ ≤ (4 / 3 : ℝ) * c * β ^ 3 * a0 := by
        have hmul := mul_le_mul_of_nonneg_left ha1 hcβ
        linarith only [hδ_ub, hmul]
      have h2 : δ ^ 2 ≤ ((4 / 3 : ℝ) * c * β ^ 3 * a0) ^ 2 := by nlinarith only [hδ0, h1]
      have h3 : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      have h4 : ((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4 = (((4 / 3 : ℝ) * c * β ^ 3 * a0) ^ 2) ^ 2 := by ring
      rw [h3, h4]
      nlinarith only [h2, sq_nonneg δ]
    have hden_ge : 0 < 12 * (c - a0 ^ 2) := by dsimp only [c, a0]; norm_num
    have hK_ge' : c - a0 ^ 2 ≤ (K : ℝ) * a ^ 2 := hK_ge
    have hden_le : 12 * (c - a0 ^ 2) ≤ 12 * ((K : ℝ) * a ^ 2) := by linarith only [hK_ge']
    calc δ ^ 4 / (12 * ((K : ℝ) * a ^ 2))
        ≤ (((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4) / (12 * ((K : ℝ) * a ^ 2)) :=
          div_le_div_of_nonneg_right hδ4 (by positivity)
      _ ≤ (((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4) / (12 * (c - a0 ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_ge hden_le
  have hsplit_EZ4 : (EZ4 / 12) / ((K : ℝ) * a ^ 2) ≤
      (θ ^ 4 * (3 * EY2 ^ 2)) / (12 * ((K : ℝ) * a ^ 2)) +
      (θ ^ 4 * ((K : ℝ) * k4)) / (12 * ((K : ℝ) * a ^ 2)) +
      (6 * θ ^ 2 * δ ^ 2 * EY2) / (12 * ((K : ℝ) * a ^ 2)) +
      δ ^ 4 / (12 * ((K : ℝ) * a ^ 2)) := by
    have hrhs : (θ ^ 4 * (3 * EY2 ^ 2)) / (12 * ((K : ℝ) * a ^ 2)) +
        (θ ^ 4 * ((K : ℝ) * k4)) / (12 * ((K : ℝ) * a ^ 2)) +
        (6 * θ ^ 2 * δ ^ 2 * EY2) / (12 * ((K : ℝ) * a ^ 2)) +
        δ ^ 4 / (12 * ((K : ℝ) * a ^ 2)) =
        ((θ ^ 4 * EY4 + 6 * θ ^ 2 * δ ^ 2 * EY2 + δ ^ 4) / 12) / ((K : ℝ) * a ^ 2) := by
      dsimp only [EY4]; ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hEZ4_le (by norm_num)) hKa2_pos.le
  have htotal : (((K : ℝ) / 2) * (ψp + ψm) - EZ2 / 2 + EZ4 / 12) / ((K : ℝ) * a ^ 2) ≤
      (1 / 2 : ℝ) * (β ^ 4 / 6 + (23 / 1000 : ℝ) ^ 2) * a0 ^ 2 +
      (1 / 4 : ℝ) * c * β ^ 4 +
      (1 / 2 : ℝ) * β ^ 4 * a0 ^ 2 +
      (1 / 2 : ℝ) * β ^ 2 * ((4 / 3 : ℝ) * c * β ^ 3) ^ 2 * a0 ^ 2 +
      ((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4 / (12 * (c - a0 ^ 2)) := by
    have h1 : (((K : ℝ) / 2) * (ψp + ψm) - EZ2 / 2 + EZ4 / 12) / ((K : ℝ) * a ^ 2) =
        (((K : ℝ) / 2) * (ψp + ψm) - EZ2 / 2) / ((K : ℝ) * a ^ 2) +
        (EZ4 / 12) / ((K : ℝ) * a ^ 2) := by ring
    rw [h1]
    have h2 := div_le_div_of_nonneg_right hlead hKa2_pos.le
    linarith only [h2, hlead_div, hsplit_EZ4, ht1, ht2, ht3, ht4]
  have hnum : (1 / 2 : ℝ) * (β ^ 4 / 6 + (23 / 1000 : ℝ) ^ 2) * a0 ^ 2 +
      (1 / 4 : ℝ) * c * β ^ 4 +
      (1 / 2 : ℝ) * β ^ 4 * a0 ^ 2 +
      (1 / 2 : ℝ) * β ^ 2 * ((4 / 3 : ℝ) * c * β ^ 3) ^ 2 * a0 ^ 2 +
      ((4 / 3 : ℝ) * c * β ^ 3) ^ 4 * a0 ^ 4 / (12 * (c - a0 ^ 2)) ≤ 26 / 10000 := by
    dsimp only [c, β, a0]; norm_num
  linarith only [htotal, hnum]

/-- Helper 2a for Theorem E(1): uniform bounds on `atp, atm, κp^K * Λp^K, κm^K * Λm^K`. -/
private lemma small_a_kap_lam_bounds
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) :
    let a0 : ℝ := 1 / 500
    let c : ℝ := 41 / 2
    let β : ℝ := 3 / 20
    let K : ℕ := Nat.floor (c / a ^ 2)
    let θ : ℝ := β * a ^ 2
    let ρ : ℝ := 1 - a
    let ap := 1 - ρ * Real.exp θ
    let am := 1 - ρ * Real.exp (-θ)
    let ρtp := ρ * Real.exp (θ / 2)
    let ρtm := ρ * Real.exp (-θ / 2)
    let atp := 1 - ρtp
    let atm := 1 - ρtm
    let κp := a * ap / atp ^ 2
    let κm := a * am / atm ^ 2
    let Λp := 2 * (1 + ρtp ^ 2) / (2 - atp) ^ 2
    let Λm := 2 * (1 + ρtm ^ 2) / (2 - atm) ^ 2
    let fac_lo : ℝ := 1 - (1 / 2 : ℝ) * β * a0
    let fac_hi : ℝ := 1 + (1 / 2 : ℝ) * β * a0
    let kap_c : ℝ := (1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2)
    let lam_c : ℝ := fac_hi ^ 2 / (2 - fac_hi * a0) ^ 2
    fac_lo * a ≤ atp ∧ atp ≤ a ∧ atp ≤ fac_hi * a ∧
    a ≤ atm ∧ atm ≤ fac_hi * a ∧
    κp ^ K * Λp ^ K ≤ Real.exp (c * (lam_c - kap_c)) ∧
    κm ^ K * Λm ^ K ≤ Real.exp (c * (lam_c - kap_c)) := by
  dsimp only
  set a0 : ℝ := 1 / 500
  set c : ℝ := 41 / 2
  set β : ℝ := 3 / 20
  set K : ℕ := Nat.floor (c / a ^ 2)
  set θ : ℝ := β * a ^ 2
  set ρ : ℝ := 1 - a
  set ap := 1 - ρ * Real.exp θ
  set am := 1 - ρ * Real.exp (-θ)
  set ρtp := ρ * Real.exp (θ / 2)
  set ρtm := ρ * Real.exp (-θ / 2)
  set atp := 1 - ρtp
  set atm := 1 - ρtm
  set κp := a * ap / atp ^ 2
  set κm := a * am / atm ^ 2
  set Λp := 2 * (1 + ρtp ^ 2) / (2 - atp) ^ 2
  set Λm := 2 * (1 + ρtm ^ 2) / (2 - atm) ^ 2
  set fac_lo : ℝ := 1 - (1 / 2 : ℝ) * β * a0
  set fac_hi : ℝ := 1 + (1 / 2 : ℝ) * β * a0
  set kap_c : ℝ := (1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2)
  set lam_c : ℝ := fac_hi ^ 2 / (2 - fac_hi * a0) ^ 2
  have ⟨ha_lt1, hθ0, hrp, _, _, _, hK_le⟩ := small_a_params_valid ha0 ha1
  have hθ_pos : 0 < θ := hθ0
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [ha_lt1]
  have hK_le' : (K : ℝ) * a ^ 2 ≤ c := hK_le
  have hrm : ρ * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hθ_pos])
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith only [ha0]
    calc ρ * Real.exp (-θ) < ρ * 1 := mul_lt_mul_of_pos_left h1 hρ_pos
      _ < 1 := by linarith only [hρ_lt1]
  have ⟨hap0, _, hρtp0, _, hatp0, _⟩ := tilted_param_bounds ha0 ha_lt1 hrp
  have ⟨ham0, _, hρtm0, _, hatm0, _⟩ := tilted_param_bounds ha0 ha_lt1 hrm
  have hρtp_pos : 0 < ρtp := hρtp0
  have hρtm_pos : 0 < ρtm := hρtm0
  have hatp_pos : 0 < atp := hatp0
  have hatm_pos : 0 < atm := hatm0
  have hθ_half : θ / 2 ≤ 1 / 2 := by
    have ha2 : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have hnum : β * a0 ^ 2 / 2 ≤ 1 / 2 := by dsimp only [β, a0]; norm_num
    have hmul : β * a ^ 2 ≤ β * a0 ^ 2 := mul_le_mul_of_nonneg_left ha2 (by dsimp only [β]; norm_num)
    dsimp only [θ]
    exact (div_le_div_of_nonneg_right hmul (by norm_num)).trans hnum
  have hexp_half_ub : Real.exp (θ / 2) ≤ 1 + θ / 2 + (θ / 2) ^ 2 :=
    exp_le_one_add_add_sq (by linarith only [hθ_pos]) hθ_half
  have hatp_ge : fac_lo * a ≤ atp := by
    have h1 : ρtp ≤ ρ * (1 + θ / 2 + (θ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_half_ub hρ_pos.le
    have h2 : ρ * (θ / 2 + (θ / 2) ^ 2) ≤ (1 / 2 : ℝ) * β * a0 * a := by
      have hdiff : (1 / 2 : ℝ) * β * a * a - (1 - a) * (β * a ^ 2 / 2 + (β * a ^ 2 / 2) ^ 2) =
          (β * a ^ 2 / 2) * (a * (1 - (1 - a) * β * a / 2)) := by ring
      have hpos_in : 0 ≤ 1 - (1 - a) * β * a / 2 := by
        have hβ1 : β ≤ 1 := by dsimp only [β]; norm_num
        have h1a : 1 - a ≤ 1 := by linarith only [ha0]
        have hprod1 : (1 - a) * β ≤ 1 :=
          (mul_le_mul h1a hβ1 (by dsimp only [β]; norm_num) zero_le_one).trans_eq (one_mul 1)
        have hprod2 : (1 - a) * β * a ≤ 1 :=
          (mul_le_mul hprod1 ha_lt1.le ha0.le zero_le_one).trans_eq (one_mul 1)
        have hhalf : (1 - a) * β * a / 2 ≤ 1 / 2 := div_le_div_of_nonneg_right hprod2 (by norm_num)
        linarith only [hhalf]
      have hle_a : (1 - a) * (β * a ^ 2 / 2 + (β * a ^ 2 / 2) ^ 2) ≤ (1 / 2 : ℝ) * β * a * a := by
        have : 0 ≤ (β * a ^ 2 / 2) * (a * (1 - (1 - a) * β * a / 2)) := by positivity
        linarith only [hdiff, this]
      have hle_a0 : (1 / 2 : ℝ) * β * a * a ≤ (1 / 2 : ℝ) * β * a0 * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 (by dsimp only [β]; norm_num)) ha0.le
      dsimp only [ρ, θ]; linarith only [hle_a, hle_a0]
    have h3 : ρ * (1 + θ / 2 + (θ / 2) ^ 2) = ρ + ρ * (θ / 2 + (θ / 2) ^ 2) := by ring
    have h4 : fac_lo * a = a - (1 / 2 : ℝ) * β * a0 * a := by dsimp only [fac_lo]; ring
    have h5 : atp = 1 - ρtp := rfl
    have h6 : 1 - ρ = a := by dsimp only [ρ]; ring
    rw [h3] at h1
    rw [h4, h5, ← h6]
    linarith only [h1, h2]
  have hatp_le : atp ≤ a := by
    have h1e : 1 ≤ Real.exp (θ / 2) := Real.one_le_exp (by linarith only [hθ_pos])
    have hmul : ρ * 1 ≤ ρ * Real.exp (θ / 2) := mul_le_mul_of_nonneg_left h1e hρ_pos.le
    have h6 : 1 - ρ = a := by dsimp only [ρ]; ring
    change 1 - ρ * Real.exp (θ / 2) ≤ a
    linarith only [hmul, h6]
  have hatp_le_hi : atp ≤ fac_hi * a := by
    have hfh : 1 ≤ fac_hi := by dsimp only [fac_hi, β, a0]; norm_num
    have hmul : 1 * a ≤ fac_hi * a := mul_le_mul_of_nonneg_right hfh ha0.le
    linarith only [hatp_le, hmul]
  have hatm_ge : a ≤ atm := by
    have h1e : Real.exp (-θ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ_pos])
    have hmul : ρ * Real.exp (-θ / 2) ≤ ρ * 1 := mul_le_mul_of_nonneg_left h1e hρ_pos.le
    have h6 : 1 - ρ = a := by dsimp only [ρ]; ring
    change a ≤ 1 - ρ * Real.exp (-θ / 2)
    linarith only [hmul, h6]
  have hatm_le : atm ≤ fac_hi * a := by
    have h1 : 1 - θ / 2 ≤ Real.exp (-θ / 2) := by
      have := Real.add_one_le_exp (-θ / 2)
      linarith only [this]
    have h2 : ρ * (1 - θ / 2) ≤ ρtm := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    have h3 : ρ * (θ / 2) ≤ (1 / 2 : ℝ) * β * a0 * a := by
      have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
      have h_1 : ρ * (β * a ^ 2 / 2) ≤ 1 * (β * a ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hρ1 (by positivity)
      have h_2 : (1 / 2 : ℝ) * β * a * a ≤ (1 / 2 : ℝ) * β * a0 * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 (by dsimp only [β]; norm_num)) ha0.le
      dsimp only [θ]; linarith only [h_1, h_2]
    have h4 : fac_hi * a = a + (1 / 2 : ℝ) * β * a0 * a := by dsimp only [fac_hi]; ring
    have h5 : ρ * (1 - θ / 2) = ρ - ρ * (θ / 2) := by ring
    have h6 : 1 - ρ = a := by dsimp only [ρ]; ring
    rw [h5] at h2
    change 1 - ρtm ≤ fac_hi * a
    rw [h4, ← h6]
    linarith only [h2, h3]
  have hsinh_lb : θ / 2 ≤ Real.exp (θ / 4) - Real.exp (-(θ / 4)) := by
    have hs := sinh_ge_self (show 0 ≤ θ / 4 by linarith only [hθ_pos])
    rw [Real.sinh_eq] at hs; linarith only [hs]
  have hfh_nn : 0 ≤ fac_hi := by dsimp only [fac_hi, β, a0]; norm_num
  have hfh_ne : fac_hi ≠ 0 := by dsimp only [fac_hi, β, a0]; norm_num
  have hκp_le : κp ≤ Real.exp (-kap_c * a ^ 2) := by
    have h1m : 1 - κp = ρtp * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 / atp ^ 2 := by
      have he1 : Real.exp (θ / 4) * Real.exp (θ / 4) = Real.exp (θ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(θ / 4)) * Real.exp (-(θ / 4)) = Real.exp (-(θ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (θ / 4) * Real.exp (-(θ / 4)) = 1 := by
        rw [← Real.exp_add]; simp
      have he4 : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
        rw [← Real.exp_add]; congr 1; ring
      have he5 : Real.exp (θ / 2) * Real.exp (-(θ / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hnum : atp ^ 2 - a * ap = ρtp * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
        dsimp only [atp, ρtp, ap, ρ]
        have hsq : (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 =
            Real.exp (θ / 2) - 2 + Real.exp (-(θ / 2)) := by
          calc (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2
              = Real.exp (θ / 4) * Real.exp (θ / 4) - 2 * (Real.exp (θ / 4) * Real.exp (-(θ / 4))) +
                Real.exp (-(θ / 4)) * Real.exp (-(θ / 4)) := by ring
            _ = Real.exp (θ / 2) - 2 + Real.exp (-(θ / 2)) := by rw [he1, he2, he3]; ring
        rw [hsq, ← he4]
        calc (1 - (1 - a) * Real.exp (θ / 2)) ^ 2 -
              a * (1 - (1 - a) * (Real.exp (θ / 2) * Real.exp (θ / 2)))
            = (1 - a) * (Real.exp (θ / 2) * Real.exp (θ / 2)) - 2 * (1 - a) * Real.exp (θ / 2) +
              (1 - a) * 1 := by ring
          _ = (1 - a) * (Real.exp (θ / 2) * Real.exp (θ / 2)) - 2 * (1 - a) * Real.exp (θ / 2) +
              (1 - a) * (Real.exp (θ / 2) * Real.exp (-(θ / 2))) := by rw [he5]
          _ = (1 - a) * Real.exp (θ / 2) * (Real.exp (θ / 2) - 2 + Real.exp (-(θ / 2))) := by ring
      dsimp only [κp]
      rw [one_sub_div (pow_ne_zero 2 hatp_pos.ne'), hnum]
    have h1m_ge : kap_c * a ^ 2 ≤ 1 - κp := by
      rw [h1m]
      have hρtp_ge : 1 - fac_hi * a0 ≤ ρtp := by
        have h1 : atp ≤ fac_hi * a0 := hatp_le_hi.trans (mul_le_mul_of_nonneg_left ha1 hfh_nn)
        have hdef : atp = 1 - ρtp := rfl
        linarith only [h1, hdef]
      have hnum_ge : (1 - fac_hi * a0) * (θ / 2) ^ 2 ≤
          ρtp * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
        have hsq : (θ / 2) ^ 2 ≤ (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
          nlinarith only [hsinh_lb, hθ_pos]
        exact mul_le_mul hρtp_ge hsq (sq_nonneg _) hρtp_pos.le
      have hden_le : atp ^ 2 ≤ (fac_hi * a) ^ 2 := by nlinarith only [hatp_pos, hatp_le_hi]
      have h1 : (1 - fac_hi * a0) * (θ / 2) ^ 2 / (fac_hi * a) ^ 2 ≤
          ρtp * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 / atp ^ 2 :=
        div_le_div₀ (mul_nonneg hρtp_pos.le (sq_nonneg _)) hnum_ge (sq_pos_of_pos hatp_pos) hden_le
      have heq : (1 - fac_hi * a0) * (θ / 2) ^ 2 / (fac_hi * a) ^ 2 = kap_c * a ^ 2 := by
        dsimp only [kap_c, θ]
        calc (1 - fac_hi * a0) * (β * a ^ 2 / 2) ^ 2 / (fac_hi * a) ^ 2
            = ((1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2) * a ^ 2) * (a ^ 2 / a ^ 2) := by ring
          _ = (1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2) * a ^ 2 := by
              rw [div_self (sq_pos_of_pos ha0).ne', mul_one]
      linarith only [h1, heq]
    calc κp ≤ 1 - kap_c * a ^ 2 := by linarith only [h1m_ge]
      _ = -kap_c * a ^ 2 + 1 := by ring
      _ ≤ Real.exp (-kap_c * a ^ 2) := Real.add_one_le_exp _
  have hκm_le : κm ≤ Real.exp (-kap_c * a ^ 2) := by
    have h1m : 1 - κm = ρtm * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 / atm ^ 2 := by
      have he1 : Real.exp (θ / 4) * Real.exp (θ / 4) = Real.exp (θ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(θ / 4)) * Real.exp (-(θ / 4)) = Real.exp (-(θ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (θ / 4) * Real.exp (-(θ / 4)) = 1 := by
        rw [← Real.exp_add]; simp
      have he4 : Real.exp (-θ / 2) * Real.exp (-θ / 2) = Real.exp (-θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he5 : Real.exp (-θ / 2) * Real.exp (θ / 2) = 1 := by
        rw [← Real.exp_add, show -θ / 2 + θ / 2 = 0 by ring, Real.exp_zero]
      have he6 : Real.exp (-(θ / 2)) = Real.exp (-θ / 2) := by congr 1; ring
      have hnum : atm ^ 2 - a * am = ρtm * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
        dsimp only [atm, ρtm, am, ρ]
        have hsq : (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 =
            Real.exp (θ / 2) - 2 + Real.exp (-θ / 2) := by
          calc (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2
              = Real.exp (θ / 4) * Real.exp (θ / 4) - 2 * (Real.exp (θ / 4) * Real.exp (-(θ / 4))) +
                Real.exp (-(θ / 4)) * Real.exp (-(θ / 4)) := by ring
            _ = Real.exp (θ / 2) - 2 + Real.exp (-θ / 2) := by rw [he1, he2, he3, he6]; ring
        rw [hsq, ← he4]
        calc (1 - (1 - a) * Real.exp (-θ / 2)) ^ 2 -
              a * (1 - (1 - a) * (Real.exp (-θ / 2) * Real.exp (-θ / 2)))
            = (1 - a) * (Real.exp (-θ / 2) * Real.exp (-θ / 2)) - 2 * (1 - a) * Real.exp (-θ / 2) +
              (1 - a) * 1 := by ring
          _ = (1 - a) * (Real.exp (-θ / 2) * Real.exp (-θ / 2)) - 2 * (1 - a) * Real.exp (-θ / 2) +
              (1 - a) * (Real.exp (-θ / 2) * Real.exp (θ / 2)) := by rw [he5]
          _ = (1 - a) * Real.exp (-θ / 2) * (Real.exp (θ / 2) - 2 + Real.exp (-θ / 2)) := by ring
      dsimp only [κm]
      rw [one_sub_div (pow_ne_zero 2 hatm_pos.ne'), hnum]
    have h1m_ge : kap_c * a ^ 2 ≤ 1 - κm := by
      rw [h1m]
      have hρtm_ge : 1 - fac_hi * a0 ≤ ρtm := by
        have h1 : atm ≤ fac_hi * a0 := hatm_le.trans (mul_le_mul_of_nonneg_left ha1 hfh_nn)
        have hdef : atm = 1 - ρtm := rfl
        linarith only [h1, hdef]
      have hnum_ge : (1 - fac_hi * a0) * (θ / 2) ^ 2 ≤
          ρtm * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
        have hsq : (θ / 2) ^ 2 ≤ (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 := by
          nlinarith only [hsinh_lb, hθ_pos]
        exact mul_le_mul hρtm_ge hsq (sq_nonneg _) hρtm_pos.le
      have hden_le : atm ^ 2 ≤ (fac_hi * a) ^ 2 := by nlinarith only [hatm_pos, hatm_le]
      have h1 : (1 - fac_hi * a0) * (θ / 2) ^ 2 / (fac_hi * a) ^ 2 ≤
          ρtm * (Real.exp (θ / 4) - Real.exp (-(θ / 4))) ^ 2 / atm ^ 2 :=
        div_le_div₀ (mul_nonneg hρtm_pos.le (sq_nonneg _)) hnum_ge (sq_pos_of_pos hatm_pos) hden_le
      have heq : (1 - fac_hi * a0) * (θ / 2) ^ 2 / (fac_hi * a) ^ 2 = kap_c * a ^ 2 := by
        dsimp only [kap_c, θ]
        calc (1 - fac_hi * a0) * (β * a ^ 2 / 2) ^ 2 / (fac_hi * a) ^ 2
            = ((1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2) * a ^ 2) * (a ^ 2 / a ^ 2) := by ring
          _ = (1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2) * a ^ 2 := by
              rw [div_self (sq_pos_of_pos ha0).ne', mul_one]
      linarith only [h1, heq]
    calc κm ≤ 1 - kap_c * a ^ 2 := by linarith only [h1m_ge]
      _ = -kap_c * a ^ 2 + 1 := by ring
      _ ≤ Real.exp (-kap_c * a ^ 2) := Real.add_one_le_exp _
  have hΛ_bound : ∀ x : ℝ, 0 < x → x ≤ fac_hi * a →
      2 * (1 + (1 - x) ^ 2) / (2 - x) ^ 2 ≤ Real.exp (lam_c * a ^ 2) := by
    intro x hx0 hx_le
    have hx_a0 : x ≤ fac_hi * a0 := hx_le.trans (mul_le_mul_of_nonneg_left ha1 hfh_nn)
    have h2x_ge : 2 - fac_hi * a0 ≤ 2 - x := by linarith only [hx_a0]
    have h2x_pos : 0 < 2 - fac_hi * a0 := by dsimp only [fac_hi, β, a0]; norm_num
    have hrew : 2 * (1 + (1 - x) ^ 2) / (2 - x) ^ 2 = 1 + x ^ 2 / (2 - x) ^ 2 := by
      have hne : (2 - x : ℝ) ≠ 0 := by linarith only [h2x_ge, h2x_pos]
      have hnum : 2 * (1 + (1 - x) ^ 2) = (2 - x) ^ 2 + x ^ 2 := by ring
      rw [hnum, add_div, div_self (pow_ne_zero 2 hne)]
    rw [hrew]
    have hfrac : x ^ 2 / (2 - x) ^ 2 ≤ lam_c * a ^ 2 := by
      have h1 : x ^ 2 / (2 - x) ^ 2 ≤ (fac_hi * a) ^ 2 / (2 - fac_hi * a0) ^ 2 :=
        div_le_div₀ (sq_nonneg _) (by nlinarith only [hx0, hx_le]) (sq_pos_of_pos h2x_pos)
          (by nlinarith only [h2x_ge, h2x_pos])
      have h2 : (fac_hi * a) ^ 2 / (2 - fac_hi * a0) ^ 2 = lam_c * a ^ 2 := by
        dsimp only [lam_c]; ring
      linarith only [h1, h2]
    calc 1 + x ^ 2 / (2 - x) ^ 2 ≤ lam_c * a ^ 2 + 1 := by linarith only [hfrac]
      _ ≤ Real.exp (lam_c * a ^ 2) := Real.add_one_le_exp _
  have hΛp_le : Λp ≤ Real.exp (lam_c * a ^ 2) := by
    have h1 : 1 - atp = ρtp := by ring
    simpa only [Λp, h1] using hΛ_bound atp hatp_pos hatp_le_hi
  have hΛm_le : Λm ≤ Real.exp (lam_c * a ^ 2) := by
    have h1 : 1 - atm = ρtm := by ring
    simpa only [Λm, h1] using hΛ_bound atm hatm_pos hatm_le
  have hκΛ_diff_pos : 0 < lam_c - kap_c := by
    dsimp only [lam_c, kap_c, fac_hi, β, a0]; norm_num
  have hpow_ub : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ≤ Real.exp (-kap_c * a ^ 2) → y ≤ Real.exp (lam_c * a ^ 2) →
      x ^ K * y ^ K ≤ Real.exp (c * (lam_c - kap_c)) := by
    intro x y hx0 hy0 hx hy
    have hxy : x * y ≤ Real.exp ((lam_c - kap_c) * a ^ 2) := by
      calc x * y ≤ Real.exp (-kap_c * a ^ 2) * Real.exp (lam_c * a ^ 2) :=
            mul_le_mul hx hy hy0 (Real.exp_pos _).le
        _ = Real.exp ((lam_c - kap_c) * a ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc x ^ K * y ^ K = (x * y) ^ K := (mul_pow x y K).symm
      _ ≤ (Real.exp ((lam_c - kap_c) * a ^ 2)) ^ K := pow_le_pow_left₀ (mul_nonneg hx0 hy0) hxy K
      _ = Real.exp ((K : ℝ) * ((lam_c - kap_c) * a ^ 2)) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (((K : ℝ) * a ^ 2) * (lam_c - kap_c)) := by congr 1; ring
      _ ≤ Real.exp (c * (lam_c - kap_c)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK_le' hκΛ_diff_pos.le)
  have hκp0 : 0 ≤ κp := div_nonneg (mul_nonneg ha0.le hap0.le) (sq_nonneg _)
  have hκm0 : 0 ≤ κm := div_nonneg (mul_nonneg ha0.le ham0.le) (sq_nonneg _)
  have hΛp0 : 0 ≤ Λp := div_nonneg (by positivity) (sq_nonneg _)
  have hΛm0 : 0 ≤ Λm := div_nonneg (by positivity) (sq_nonneg _)
  exact ⟨hatp_ge, hatp_le, hatp_le_hi, hatm_ge, hatm_le,
    hpow_ub κp Λp hκp0 hΛp0 hκp_le hΛp_le, hpow_ub κm Λm hκm0 hΛm0 hκm_le hΛm_le⟩

/-- Helper 2 for Theorem E(1): uniform operator-norm bound `log(pureDiscreteOpBound a θ K) / (K * a^2) ≤ 2464 / 10000`. -/
private lemma pure_discrete_op_small_a
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    Real.log (pureDiscreteOpBound a θ K) / ((K : ℝ) * a ^ 2) ≤ 2464 / 10000 := by
  dsimp only
  set a0 : ℝ := 1 / 500
  set c : ℝ := 41 / 2
  set β : ℝ := 3 / 20
  set K : ℕ := Nat.floor (c / a ^ 2)
  set θ : ℝ := β * a ^ 2
  set ρ : ℝ := 1 - a
  have ⟨ha_lt1, hθ0, hrp, hrp_e, hK1, hK_ge, _⟩ := small_a_params_valid ha0 ha1
  have hθ_pos : 0 < θ := hθ0
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKa2_pos : (0 : ℝ) < (K : ℝ) * a ^ 2 := by positivity
  rw [div_le_iff₀ hKa2_pos]
  have hK_ge' : c - a0 ^ 2 ≤ (K : ℝ) * a ^ 2 := hK_ge
  have hE_target : (5051 / 1000 : ℝ) ≤ (2464 / 10000 : ℝ) * ((K : ℝ) * a ^ 2) := by
    have hnum : (5051 / 1000 : ℝ) ≤ (2464 / 10000 : ℝ) * (c - a0 ^ 2) := by
      dsimp only [c, a0]; norm_num
    exact hnum.trans (mul_le_mul_of_nonneg_left hK_ge' (by norm_num))
  suffices hU_exp : pureDiscreteOpBound a θ K ≤ Real.exp (5051 / 1000 : ℝ) by
    have hU_pos : 0 < pureDiscreteOpBound a θ K := by
      have hge1 := pureDiscreteOpBound_ge_one (K := K) ha0 ha_lt1 hθ0 hrp hrp_e
      linarith only [hge1]
    have hlog : Real.log (pureDiscreteOpBound a θ K) ≤ 5051 / 1000 :=
      (Real.log_le_iff_le_exp hU_pos).mpr hU_exp
    linarith only [hlog, hE_target]
  unfold pureDiscreteOpBound; dsimp only
  set ap := 1 - ρ * Real.exp θ
  set am := 1 - ρ * Real.exp (-θ)
  set ρtp := ρ * Real.exp (θ / 2)
  set ρtm := ρ * Real.exp (-θ / 2)
  set atp := 1 - ρtp
  set atm := 1 - ρtm
  set κp := a * ap / atp ^ 2
  set κm := a * am / atm ^ 2
  set rp := 2 * ρtp / (1 + ρtp ^ 2)
  set rm := 2 * ρtm / (1 + ρtm ^ 2)
  set Λp := 2 * (1 + ρtp ^ 2) / (2 - atp) ^ 2
  set Λm := 2 * (1 + ρtm ^ 2) / (2 - atm) ^ 2
  set αp := κp ^ K * Λp ^ K * (1 - rp ^ 2) / 4
  set αm := κm ^ K * Λm ^ K * (1 - rm ^ 2) / 4
  set αmax := max αp αm
  set N2 := 1 / (1 - rp ^ 2 * Real.exp (-θ)) + (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ)
  set N0 := (1 + rp ^ 2) / (1 - rp ^ 2)
  set fac_lo : ℝ := 1 - (1 / 2 : ℝ) * β * a0
  set fac_hi : ℝ := 1 + (1 / 2 : ℝ) * β * a0
  set kap_c : ℝ := (1 - fac_hi * a0) * β ^ 2 / (4 * fac_hi ^ 2)
  set lam_c : ℝ := fac_hi ^ 2 / (2 - fac_hi * a0) ^ 2
  have hrm : ρ * Real.exp (-θ) < 1 := by
    have h1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hθ_pos])
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [ha_lt1]
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith only [ha0]
    calc ρ * Real.exp (-θ) < ρ * 1 := mul_lt_mul_of_pos_left h1 hρ_pos
      _ < 1 := by linarith only [hρ_lt1]
  have ⟨hap0, _, hρtp0, hρtp1, hatp0, hatp1⟩ := tilted_param_bounds ha0 ha_lt1 hrp
  have ⟨_, _, _, _, hatm0, hatm1⟩ := tilted_param_bounds ha0 ha_lt1 hrm
  have hρtp_pos : 0 < ρtp := hρtp0
  have hρtp_lt1 : ρtp < 1 := hρtp1
  have hatp_pos : 0 < atp := hatp0
  have hatm_pos : 0 < atm := hatm0
  have ⟨hatp_ge0, hatp_le0, hatp_le_hi0, _, hatm_le0, hκpΛp_K0, hκmΛm_K0⟩ :=
    small_a_kap_lam_bounds ha0 ha1
  have hatp_ge : fac_lo * a ≤ atp := hatp_ge0
  have hatp_le : atp ≤ a := hatp_le0
  have hatp_le_hi : atp ≤ fac_hi * a := hatp_le_hi0
  have hatm_le : atm ≤ fac_hi * a := hatm_le0
  have hκpΛp_K : κp ^ K * Λp ^ K ≤ Real.exp (c * (lam_c - kap_c)) := hκpΛp_K0
  have hκmΛm_K : κm ^ K * Λm ^ K ≤ Real.exp (c * (lam_c - kap_c)) := hκmΛm_K0
  -- Bounds on 1 - rp^2, 1 - rm^2, N2, N0
  set omr2_hi : ℝ := fac_hi ^ 2 * 4 / (1 + (1 - fac_hi * a0) ^ 2) ^ 2
  set omr2_lo : ℝ := fac_lo ^ 2 * (2 - a0) ^ 2 / 4
  have h1mrp2_eq : 1 - rp ^ 2 = atp ^ 2 * (2 - atp) ^ 2 / (1 + ρtp ^ 2) ^ 2 := by
    have hid := (bin_eig_algebraic_ids hatp0 hatp1).1
    have h1 : 1 - atp = ρtp := by ring
    rwa [h1] at hid
  have h1mrm2_eq : 1 - rm ^ 2 = atm ^ 2 * (2 - atm) ^ 2 / (1 + ρtm ^ 2) ^ 2 := by
    have hid := (bin_eig_algebraic_ids hatm0 hatm1).1
    have h1 : 1 - atm = ρtm := by ring
    rwa [h1] at hid
  have h1mrp2_ge : omr2_lo * a ^ 2 ≤ 1 - rp ^ 2 := by
    rw [h1mrp2_eq]
    have hnum : (fac_lo * a) ^ 2 * (2 - a0) ^ 2 ≤ atp ^ 2 * (2 - atp) ^ 2 := by
      have h1 : (fac_lo * a) ^ 2 ≤ atp ^ 2 := by
        have hfl0 : 0 ≤ fac_lo := by dsimp only [fac_lo, β, a0]; norm_num
        exact pow_le_pow_left₀ (mul_nonneg hfl0 ha0.le) hatp_ge 2
      have h2 : (2 - a0) ^ 2 ≤ (2 - atp) ^ 2 := by
        have hatp_a0 : atp ≤ a0 := hatp_le.trans ha1
        have h2a0 : 0 ≤ 2 - a0 := by dsimp only [a0]; norm_num
        nlinarith only [hatp_a0, h2a0]
      exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have hρtp2_le1 : ρtp ^ 2 ≤ 1 := by nlinarith only [hρtp_pos, hρtp_lt1]
    have hden : (1 + ρtp ^ 2) ^ 2 ≤ 4 := by nlinarith only [hρtp2_le1]
    calc omr2_lo * a ^ 2 = (fac_lo * a) ^ 2 * (2 - a0) ^ 2 / 4 := by dsimp only [omr2_lo]; ring
      _ ≤ atp ^ 2 * (2 - atp) ^ 2 / (1 + ρtp ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
  have h1mr_le : ∀ x : ℝ, 0 < x → x ≤ fac_hi * a →
      x ^ 2 * (2 - x) ^ 2 / (1 + (1 - x) ^ 2) ^ 2 ≤ omr2_hi * a ^ 2 := by
    intro x hx0 hx_le
    have hfh0 : 0 ≤ fac_hi := by dsimp only [fac_hi, β, a0]; norm_num
    have hx_a0 : x ≤ fac_hi * a0 := hx_le.trans (mul_le_mul_of_nonneg_left ha1 hfh0)
    have hnum : x ^ 2 * (2 - x) ^ 2 ≤ (fac_hi * a) ^ 2 * 4 := by
      have h1 : x ^ 2 ≤ (fac_hi * a) ^ 2 := by nlinarith only [hx0, hx_le]
      have h2 : (2 - x) ^ 2 ≤ 4 := by
        have h2x : x ≤ 2 := by
          have : fac_hi * a0 ≤ 2 := by dsimp only [fac_hi, β, a0]; norm_num
          linarith only [hx_a0, this]
        nlinarith only [hx0, h2x]
      exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have hden : (1 + (1 - fac_hi * a0) ^ 2) ^ 2 ≤ (1 + (1 - x) ^ 2) ^ 2 := by
      have h1 : 1 - fac_hi * a0 ≤ 1 - x := by linarith only [hx_a0]
      have h0 : 0 ≤ 1 - fac_hi * a0 := by dsimp only [fac_hi, β, a0]; norm_num
      have hsq : (1 - fac_hi * a0) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith only [h1, h0]
      nlinarith only [hsq, sq_nonneg (1 - fac_hi * a0)]
    calc x ^ 2 * (2 - x) ^ 2 / (1 + (1 - x) ^ 2) ^ 2
        ≤ (fac_hi * a) ^ 2 * 4 / (1 + (1 - fac_hi * a0) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = omr2_hi * a ^ 2 := by dsimp only [omr2_hi]; ring
  have h1mrp2_le : 1 - rp ^ 2 ≤ omr2_hi * a ^ 2 := by
    rw [h1mrp2_eq]
    have h1 : 1 - atp = ρtp := by ring
    simpa only [h1] using h1mr_le atp hatp_pos hatp_le_hi
  have h1mrm2_le : 1 - rm ^ 2 ≤ omr2_hi * a ^ 2 := by
    rw [h1mrm2_eq]
    have h1 : 1 - atm = ρtm := by ring
    simpa only [h1] using h1mr_le atm hatm_pos hatm_le
  have hαmax_le : αmax ≤ (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) := by
    have h1mrp0 : 0 ≤ 1 - rp ^ 2 := by rw [h1mrp2_eq]; positivity
    have h1mrm0 : 0 ≤ 1 - rm ^ 2 := by rw [h1mrm2_eq]; positivity
    have hαp_ub : αp ≤ (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) := by
      dsimp only [αp]
      have h := mul_le_mul hκpΛp_K h1mrp2_le h1mrp0 (Real.exp_pos _).le
      exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)
    have hαm_ub : αm ≤ (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) := by
      dsimp only [αm]
      have h := mul_le_mul hκmΛm_K h1mrm2_le h1mrm0 (Real.exp_pos _).le
      exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)
    exact max_le hαp_ub hαm_ub
  -- Denominators for N2 and N0
  set den_p : ℝ := omr2_lo - β - β ^ 2 * a0 ^ 2
  set den_m : ℝ := omr2_lo + β - omr2_lo * β * a0 ^ 2 - (1 / 2 : ℝ) * β ^ 2 * a0 ^ 2
  have hden_p_pos : 0 < den_p := by dsimp only [den_p, omr2_lo, fac_lo, β, a0]; norm_num
  have hden_m_pos : 0 < den_m := by dsimp only [den_m, omr2_lo, fac_lo, β, a0]; norm_num
  have homr2_lo_pos : 0 < omr2_lo := by dsimp only [omr2_lo, fac_lo, β, a0]; norm_num
  have hθ_half' : θ ≤ 1 / 2 := by
    have ha2 : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have hnum : β * a0 ^ 2 ≤ 1 / 2 := by dsimp only [β, a0]; norm_num
    have hmul : β * a ^ 2 ≤ β * a0 ^ 2 := mul_le_mul_of_nonneg_left ha2 (by dsimp only [β]; norm_num)
    exact hmul.trans hnum
  have hden_p_ge : den_p * a ^ 2 ≤ 1 - rp ^ 2 * Real.exp θ := by
    have hexp_ub := exp_le_one_add_add_sq hθ_pos.le hθ_half'
    have hrp2_le : rp ^ 2 ≤ 1 - omr2_lo * a ^ 2 := by linarith only [h1mrp2_ge]
    have h1m_nn : 0 ≤ 1 - omr2_lo * a ^ 2 := by
      have hom1 : omr2_lo ≤ 1 := by dsimp only [omr2_lo, fac_lo, β, a0]; norm_num
      have ha2 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha_lt1]
      nlinarith only [hom1, ha2, homr2_lo_pos, sq_nonneg a]
    have h1 : rp ^ 2 * Real.exp θ ≤ (1 - omr2_lo * a ^ 2) * (1 + θ + θ ^ 2) :=
      mul_le_mul hrp2_le hexp_ub (Real.exp_pos _).le h1m_nn
    have h2 : 1 - (1 - omr2_lo * a ^ 2) * (1 + θ + θ ^ 2) =
        a ^ 2 * (omr2_lo - β - β ^ 2 * a ^ 2 + omr2_lo * (θ + θ ^ 2)) := by
      dsimp only [θ]; ring
    have ha2 : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have hpos_ext : 0 ≤ omr2_lo * (θ + θ ^ 2) := by positivity
    have hβ2 : β ^ 2 * a ^ 2 ≤ β ^ 2 * a0 ^ 2 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg β)
    have hmul : a ^ 2 * den_p ≤ a ^ 2 * (omr2_lo - β - β ^ 2 * a ^ 2 + omr2_lo * (θ + θ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by dsimp only [den_p]; linarith only [hβ2, hpos_ext]) (sq_nonneg a)
    linarith only [h1, h2, hmul]
  have hden_m_ge : den_m * a ^ 2 ≤ 1 - rp ^ 2 * Real.exp (-θ) := by
    have hexp_ub := exp_neg_le_one_sub_add_half_sq hθ_pos.le
    have hrp2_le : rp ^ 2 ≤ 1 - omr2_lo * a ^ 2 := by linarith only [h1mrp2_ge]
    have h1m_nn : 0 ≤ 1 - omr2_lo * a ^ 2 := by
      have hom1 : omr2_lo ≤ 1 := by dsimp only [omr2_lo, fac_lo, β, a0]; norm_num
      have ha2 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha_lt1]
      nlinarith only [hom1, ha2, homr2_lo_pos, sq_nonneg a]
    have h1 : rp ^ 2 * Real.exp (-θ) ≤ (1 - omr2_lo * a ^ 2) * (1 - θ + θ ^ 2 / 2) :=
      mul_le_mul hrp2_le hexp_ub (Real.exp_pos _).le h1m_nn
    have h2 : 1 - (1 - omr2_lo * a ^ 2) * (1 - θ + θ ^ 2 / 2) =
        a ^ 2 * (omr2_lo + β - omr2_lo * β * a ^ 2 - (1 / 2 : ℝ) * β ^ 2 * a ^ 2 +
          (1 / 2 : ℝ) * omr2_lo * β ^ 2 * a ^ 4) := by
      dsimp only [θ]; ring
    have ha2 : a ^ 2 ≤ a0 ^ 2 := by nlinarith only [ha0, ha1]
    have hpos_ext : 0 ≤ (1 / 2 : ℝ) * omr2_lo * β ^ 2 * a ^ 4 := by positivity
    have h_ob : omr2_lo * β * a ^ 2 ≤ omr2_lo * β * a0 ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    have h_b2 : (1 / 2 : ℝ) * β ^ 2 * a ^ 2 ≤ (1 / 2 : ℝ) * β ^ 2 * a0 ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    have hmul : a ^ 2 * den_m ≤
        a ^ 2 * (omr2_lo + β - omr2_lo * β * a ^ 2 - (1 / 2 : ℝ) * β ^ 2 * a ^ 2 +
          (1 / 2 : ℝ) * omr2_lo * β ^ 2 * a ^ 4) :=
      mul_le_mul_of_nonneg_left (by dsimp only [den_m]; linarith only [h_ob, h_b2, hpos_ext]) (sq_nonneg a)
    calc den_m * a ^ 2 = a ^ 2 * den_m := mul_comm den_m (a ^ 2)
      _ ≤ a ^ 2 * (omr2_lo + β - omr2_lo * β * a ^ 2 - (1 / 2 : ℝ) * β ^ 2 * a ^ 2 +
            (1 / 2 : ℝ) * omr2_lo * β ^ 2 * a ^ 4) := hmul
      _ = 1 - (1 - omr2_lo * a ^ 2) * (1 - θ + θ ^ 2 / 2) := h2.symm
      _ ≤ 1 - rp ^ 2 * Real.exp (-θ) := sub_le_sub_left h1 1
  have hN2N0_ub : N2 + N0 ≤ (1 / den_m + 1 / den_p + 2 / omr2_lo) / a ^ 2 := by
    have h1 : 1 / (1 - rp ^ 2 * Real.exp (-θ)) ≤ (1 / den_m) / a ^ 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos hden_m_pos (sq_pos_of_pos ha0)) hden_m_ge
    have h2 : (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ) ≤ (1 / den_p) / a ^ 2 := by
      have hnum_le : rp ^ 2 * Real.exp θ ≤ 1 := by
        have : 0 < den_p * a ^ 2 := mul_pos hden_p_pos (sq_pos_of_pos ha0)
        linarith only [hden_p_ge, this]
      rw [div_div]
      exact div_le_div₀ zero_le_one hnum_le (mul_pos hden_p_pos (sq_pos_of_pos ha0)) hden_p_ge
    have h3 : N0 ≤ (2 / omr2_lo) / a ^ 2 := by
      dsimp only [N0]
      have hrp2_le1 : rp ^ 2 ≤ 1 := by
        have h1m : 0 ≤ 1 - rp ^ 2 := by rw [h1mrp2_eq]; positivity
        linarith only [h1m]
      rw [div_div]
      exact div_le_div₀ (by norm_num) (by linarith only [hrp2_le1])
        (mul_pos homr2_lo_pos (sq_pos_of_pos ha0)) h1mrp2_ge
    dsimp only [N2]
    have hadd : (1 / den_m) / a ^ 2 + (1 / den_p) / a ^ 2 + (2 / omr2_lo) / a ^ 2 =
        (1 / den_m + 1 / den_p + 2 / omr2_lo) / a ^ 2 := by ring
    linarith only [h1, h2, h3, hadd]
  set A_sum : ℝ := 1 / den_m + 1 / den_p + 2 / omr2_lo
  have hA_sum_pos : 0 < A_sum := by positivity
  have hN2N0_nn : 0 ≤ N2 + N0 := by
    have h1 : 0 < 1 - rp ^ 2 * Real.exp (-θ) := by
      have : 0 < den_m * a ^ 2 := mul_pos hden_m_pos (sq_pos_of_pos ha0); linarith only [hden_m_ge, this]
    have h2 : 0 < 1 - rp ^ 2 * Real.exp θ := by
      have : 0 < den_p * a ^ 2 := mul_pos hden_p_pos (sq_pos_of_pos ha0); linarith only [hden_p_ge, this]
    have h3 : 0 < 1 - rp ^ 2 := by
      have : 0 < omr2_lo * a ^ 2 := mul_pos homr2_lo_pos (sq_pos_of_pos ha0); linarith only [h1mrp2_ge, this]
    dsimp only [N2, N0]; positivity
  have hterm_r2 : αmax * (N2 + N0) ≤
      ((1 / 4 : ℝ) * omr2_hi * A_sum) * Real.exp (c * (lam_c - kap_c)) := by
    have hom_hi_pos : 0 ≤ omr2_hi := by dsimp only [omr2_hi, fac_hi, β, a0]; norm_num
    have h := mul_le_mul hαmax_le hN2N0_ub hN2N0_nn (by positivity)
    have heq : (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) * (A_sum / a ^ 2) =
        ((1 / 4 : ℝ) * omr2_hi * A_sum) * Real.exp (c * (lam_c - kap_c)) := by
      calc (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) * (A_sum / a ^ 2)
          = (((1 / 4 : ℝ) * omr2_hi * A_sum) * Real.exp (c * (lam_c - kap_c))) * (a ^ 2 / a ^ 2) := by ring
        _ = ((1 / 4 : ℝ) * omr2_hi * A_sum) * Real.exp (c * (lam_c - kap_c)) := by
            rw [div_self (sq_pos_of_pos ha0).ne', mul_one]
    linarith only [h, heq]
  have hterm_d0 : αmax * Real.sqrt (2 * (N2 + N0)) ≤
      ((1 / 4 : ℝ) * omr2_hi * a0 * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c)) := by
    have hA_le : 2 * A_sum ≤ (29 / 10 : ℝ) ^ 2 := by
      dsimp only [A_sum, den_m, den_p, omr2_lo, fac_lo, β, a0]; norm_num
    have hsq : Real.sqrt (2 * (N2 + N0)) ≤ (29 / 10 : ℝ) / a := by
      have h1 : 2 * (N2 + N0) ≤ ((29 / 10 : ℝ) / a) ^ 2 := by
        rw [div_pow]
        have h2a : 2 * (N2 + N0) ≤ 2 * (A_sum / a ^ 2) := by linarith only [hN2N0_ub]
        have h2b : 2 * (A_sum / a ^ 2) = (2 * A_sum) / a ^ 2 := by ring
        have h3 := div_le_div_of_nonneg_right hA_le (sq_nonneg a)
        linarith only [h2a, h2b, h3]
      calc Real.sqrt (2 * (N2 + N0))
          ≤ Real.sqrt (((29 / 10 : ℝ) / a) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (29 / 10 : ℝ) / a := Real.sqrt_sq (by positivity)
    have hom_hi_pos : 0 ≤ omr2_hi := by dsimp only [omr2_hi, fac_hi, β, a0]; norm_num
    have h := mul_le_mul hαmax_le hsq (Real.sqrt_nonneg _) (by positivity)
    have heq : (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) * ((29 / 10 : ℝ) / a) =
        ((1 / 4 : ℝ) * omr2_hi * a * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c)) := by
      calc (1 / 4 : ℝ) * omr2_hi * a ^ 2 * Real.exp (c * (lam_c - kap_c)) * ((29 / 10 : ℝ) / a)
          = (((1 / 4 : ℝ) * omr2_hi * a * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c))) * (a / a) := by ring
        _ = ((1 / 4 : ℝ) * omr2_hi * a * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c)) := by
            rw [div_self ha0.ne', mul_one]
    have ha_le_a0 : ((1 / 4 : ℝ) * omr2_hi * a * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c)) ≤
        ((1 / 4 : ℝ) * omr2_hi * a0 * (29 / 10 : ℝ)) * Real.exp (c * (lam_c - kap_c)) := by
      have hcoef : 0 ≤ (1 / 4 : ℝ) * omr2_hi * (29 / 10 : ℝ) * Real.exp (c * (lam_c - kap_c)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left ha1 hcoef
      linarith only [hmul]
    linarith only [h, heq, ha_le_a0]
  have hsqrta : Real.sqrt a ≤ 9 / 200 := by
    have h1 : a ≤ (9 / 200 : ℝ) ^ 2 :=
      ha1.trans (show a0 ≤ (9 / 200 : ℝ) ^ 2 by dsimp only [a0]; norm_num)
    calc Real.sqrt a ≤ Real.sqrt ((9 / 200 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 9 / 200 := Real.sqrt_sq (by norm_num)
  -- Final numerical comparison using exp(5) > (27/10)^5 > 143 and 1 + x ≤ exp(x)
  set E_exp : ℝ := c * (lam_c - kap_c)
  set M_pref : ℝ := (1 / 4 : ℝ) * omr2_hi * (A_sum + a0 * (29 / 10 : ℝ))
  have hE_ge5 : (5 : ℝ) ≤ E_exp := by
    dsimp only [E_exp, c, lam_c, kap_c, fac_hi, β, a0]; norm_num
  have hE_le : E_exp ≤ 5022 / 1000 := by
    dsimp only [E_exp, c, lam_c, kap_c, fac_hi, β, a0]; norm_num
  have hM_le : M_pref ≤ 1020 / 1000 := by
    dsimp only [M_pref, omr2_hi, A_sum, den_m, den_p, omr2_lo, fac_hi, fac_lo, β, a0]; norm_num
  have hexp5 : (143 : ℝ) ≤ Real.exp 5 := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : (27 / 10 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    have he5 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he5] at h5
    linarith only [h5, show (143 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 by norm_num]
  have hexp_E_ge : (143 : ℝ) ≤ Real.exp E_exp :=
    hexp5.trans (Real.exp_le_exp.mpr hE_ge5)
  have hcomb : 1 + Real.sqrt a + αmax * (N2 + N0) + αmax * Real.sqrt (2 * (N2 + N0)) ≤
      (1 + 9 / 200 : ℝ) + M_pref * Real.exp E_exp := by
    have hM : ((1 / 4 : ℝ) * omr2_hi * A_sum) * Real.exp E_exp +
        ((1 / 4 : ℝ) * omr2_hi * a0 * (29 / 10 : ℝ)) * Real.exp E_exp =
        M_pref * Real.exp E_exp := by dsimp only [M_pref]; ring
    linarith only [hsqrta, hterm_r2, hterm_d0, hM]
  have hfinal : (1 + 9 / 200 : ℝ) + M_pref * Real.exp E_exp ≤ Real.exp (5051 / 1000 : ℝ) := by
    have hdiff_exp : (1029 / 1000 : ℝ) ≤ Real.exp ((5051 / 1000 : ℝ) - E_exp) := by
      have h1 : (29 / 1000 : ℝ) ≤ (5051 / 1000 : ℝ) - E_exp := by linarith only [hE_le]
      have h2 := Real.add_one_le_exp ((5051 / 1000 : ℝ) - E_exp)
      linarith only [h1, h2]
    have h1 : (1 + 9 / 200 : ℝ) + M_pref * Real.exp E_exp ≤
        ((1 + 9 / 200 : ℝ) / 143 + M_pref) * Real.exp E_exp := by
      have hle1 : (1 + 9 / 200 : ℝ) ≤ ((1 + 9 / 200 : ℝ) / 143) * Real.exp E_exp := by
        have hmul := mul_le_mul_of_nonneg_left hexp_E_ge (show (0 : ℝ) ≤ (1 + 9 / 200 : ℝ) / 143 by norm_num)
        linarith only [hmul, show ((1 + 9 / 200 : ℝ) / 143) * 143 = 1 + 9 / 200 by norm_num]
      linarith only [hle1]
    have h2 : (1 + 9 / 200 : ℝ) / 143 + M_pref ≤ 1029 / 1000 := by
      linarith only [hM_le, show (1 + 9 / 200 : ℝ) / 143 + 1020 / 1000 ≤ 1029 / 1000 by norm_num]
    calc (1 + 9 / 200 : ℝ) + M_pref * Real.exp E_exp
        ≤ ((1 + 9 / 200 : ℝ) / 143 + M_pref) * Real.exp E_exp := h1
      _ ≤ (1029 / 1000 : ℝ) * Real.exp E_exp :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ Real.exp ((5051 / 1000 : ℝ) - E_exp) * Real.exp E_exp :=
          mul_le_mul_of_nonneg_right hdiff_exp (Real.exp_pos _).le
      _ = Real.exp (5051 / 1000 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
  linarith only [hcomb, hfinal]

/-- **Theorem E(1):** Uniform finite-`a` analytic bound `≤ (249 / 1000) * a^3` for ALL `a ∈ (0, 1/500]`. -/
theorem pure_discrete_sub_quarter_all_small_a
    (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    (a / (K : ℝ)) * Real.log (pureDiscreteOpBound a θ K) +
      (a / (K : ℝ)) * pureDiscreteKLBound a θ K ≤
      (249 / 1000 : ℝ) * a ^ 3 := by
  dsimp only
  set K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
  set θ : ℝ := (3 / 20 : ℝ) * a ^ 2
  have ⟨_, _, _, _, hK1, _, _⟩ := small_a_params_valid ha0 ha1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKL_ub := pure_discrete_KL_small_a ha0 ha1
  have hOp_ub := pure_discrete_op_small_a ha0 ha1
  have hdiv : Real.log (pureDiscreteOpBound a θ K) / ((K : ℝ) * a ^ 2) +
      pureDiscreteKLBound a θ K / ((K : ℝ) * a ^ 2) ≤ 249 / 1000 := by
    linarith only [hKL_ub, hOp_ub]
  have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg ha0.le 3)
  have hlhs : (Real.log (pureDiscreteOpBound a θ K) / ((K : ℝ) * a ^ 2) +
      pureDiscreteKLBound a θ K / ((K : ℝ) * a ^ 2)) * a ^ 3 =
      (a / (K : ℝ)) * Real.log (pureDiscreteOpBound a θ K) +
      (a / (K : ℝ)) * pureDiscreteKLBound a θ K := by
    field_simp [hKpos.ne', ha0.ne']
  linarith only [hmul, hlhs]

/-- **Theorem E(2):** Asymptotic closed-form strictly sub-`1/4` witness (`< 249 / 1000`). -/
theorem closed_form_sub_quarter_witness :
    let c : ℝ := 41 / 2
    let β : ℝ := 3 / 20
    (1 / c) * Real.log (1 + ((2 - β ^ 2) / (2 * (1 - β ^ 2))) * Real.exp (c * (1 - β ^ 2) / 4)) +
      c * β ^ 4 / 4 < 249 / 1000 := by
  dsimp only
  set c : ℝ := 41 / 2
  set β : ℝ := 3 / 20
  set E : ℝ := c * (1 - β ^ 2) / 4
  set M : ℝ := (2 - β ^ 2) / (2 * (1 - β ^ 2))
  set T : ℝ := c * ((249 / 1000 : ℝ) - c * β ^ 4 / 4)
  have hE5 : (5 : ℝ) ≤ E := by dsimp only [E, c, β]; norm_num
  have hexp5 : (143 : ℝ) ≤ Real.exp 5 := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : (27 / 10 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    have he5 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he5] at h5
    linarith [show (143 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 by norm_num]
  have hexpE : (143 : ℝ) ≤ Real.exp E := hexp5.trans (Real.exp_le_exp.mpr hE5)
  have hlt_exp : 1 + M * Real.exp E < Real.exp T := by
    have h1 : 1 + M * Real.exp E ≤ (1 / 143 + M) * Real.exp E := by
      have hle1 : (1 : ℝ) ≤ (1 / 143 : ℝ) * Real.exp E := by
        have hmul := mul_le_mul_of_nonneg_left hexpE (show (0 : ℝ) ≤ 1 / 143 by norm_num)
        linarith [show (1 / 143 : ℝ) * 143 = 1 by norm_num]
      linarith only [hle1]
    have h2 : 1 / 143 + M < 1 + (T - E) := by dsimp only [M, T, E, c, β]; norm_num
    have h3 : 1 + (T - E) ≤ Real.exp (T - E) := by linarith [Real.add_one_le_exp (T - E)]
    calc 1 + M * Real.exp E
        ≤ (1 / 143 + M) * Real.exp E := h1
      _ < (1 + (T - E)) * Real.exp E := mul_lt_mul_of_pos_right h2 (Real.exp_pos E)
      _ ≤ Real.exp (T - E) * Real.exp E := mul_le_mul_of_nonneg_right h3 (Real.exp_pos E).le
      _ = Real.exp T := by rw [← Real.exp_add]; congr 1; ring
  have harg_pos : 0 < 1 + M * Real.exp E := by
    have hM0 : 0 < M := by dsimp only [M, β]; norm_num
    positivity
  have hlog_lt : Real.log (1 + M * Real.exp E) < T :=
    (Real.log_lt_iff_lt_exp harg_pos).mpr hlt_exp
  have hc_pos : (0 : ℝ) < c := by dsimp only [c]; norm_num
  have hdiv : (1 / c) * Real.log (1 + M * Real.exp E) < (249 / 1000 : ℝ) - c * β ^ 4 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hlog_lt (one_div_pos.mpr hc_pos)
    have h2 : (1 / c) * T = (249 / 1000 : ℝ) - c * β ^ 4 / 4 := by
      dsimp only [T]; field_simp [hc_pos.ne']
    linarith
  linarith

/-- Bundled verification of **`SI-07b` (`DiscreteSubQuarterEngineProp`)**. -/
theorem discrete_sub_quarter_engine_verified : DiscreteSubQuarterEngineProp := by
  refine ⟨ln_cosh_quartic_lower, ?_, ?_, negbin_pmf_le_a, ?_,
    pure_discrete_sub_quarter_all_small_a, closed_form_sub_quarter_witness⟩
  · intro a θ ha0 ha1 hrp n
    exact exact_exp_tilt_factorization a θ ha0 ha1 hrp n
  · intro a ha0 ha1 K hK d k
    have hid := discrete_collision_remainder_identity_binary a ha0 ha1 K hK d k
    have hle := discrete_collision_remainder_le_binary a ha0 ha1 K hK d k
    exact ⟨hid, hle.1, hle.2⟩
  · intro a θ K ha0 ha1 hθ hrp hrp_e hK
    exact ⟨blockMix_l2_norm_le_pureDiscrete a θ K ha0 ha1 hθ hrp hrp_e hK,
      blockMix_telescoping_bound a θ K ha0 ha1 hθ hrp hrp_e hK⟩

/-! ### Part 4: Pure-Discrete `SI-07c` Glue Lemma 1 (`trunc_collision_sum_le_blockMix_iter`) -/

/-- Inter-arrival gap tuple `g_j = t_j - t_{j-1} - 1` (with `t_{-1} = -1`, so `g_0 = t_0`). -/
def gapTuple {M m : ℕ} (t : Fin m → Fin M) (j : Fin m) : ℕ :=
  if h : j.1 = 0 then (t j).1 else (t j).1 - (t ⟨j.1 - 1, by omega⟩).1 - 1

/-- Independent `Geom_0(a)` product weight of a retention-position tuple `t`. -/
def geomGapProd (a : ℝ) {M m : ℕ} (t : Fin m → Fin M) : ℝ :=
  ∏ j : Fin m, a * (1 - a) ^ (gapTuple t j)

/-- Block-mixture weight `Q_mix^{⊗ b}(t)` on `Fin (b * K) → Fin M`. -/
noncomputable def blockMixGapProd (a θ : ℝ) (K b : ℕ) {M : ℕ} (t : Fin (b * K) → Fin M) : ℝ :=
  ∏ s : Fin b,
    ((1 / 2 : ℝ) *
        (∏ r : Fin K,
          (1 - (1 - a) * Real.exp θ) *
            ((1 - a) * Real.exp θ) ^
              (gapTuple t ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩)) +
      (1 / 2 : ℝ) *
        (∏ r : Fin K,
          (1 - (1 - a) * Real.exp (-θ)) *
            ((1 - a) * Real.exp (-θ)) ^
              (gapTuple t ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩)))

lemma gapTuple_lt {M m : ℕ} (t : Fin m → Fin M) (j : Fin m) : gapTuple t j < M := by
  unfold gapTuple
  split_ifs
  · exact (t j).2
  · have := (t j).2; omega

lemma strictMono_pos_eq_sum_gapTuple {M m : ℕ} {t : Fin m → Fin M} (ht : StrictMono t) :
    ∀ j : Fin m, (t j).1 = (∑ i : Fin m, if i.1 ≤ j.1 then gapTuple t i else 0) + j.1 := by
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    have hsum : ∑ i : Fin m, (if i.1 ≤ 0 then gapTuple t i else 0) = gapTuple t ⟨0, hj⟩ := by
      have heq : (fun i : Fin m => if i.1 ≤ 0 then gapTuple t i else 0) =
          fun i : Fin m => if i = ⟨0, hj⟩ then gapTuple t i else 0 := by
        ext ⟨i, hi⟩
        have hiff : (i ≤ 0) ↔ (⟨i, hi⟩ : Fin m) = ⟨0, hj⟩ := by
          constructor <;> intro h
          · exact Fin.ext (by dsimp only; omega)
          · have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [hiff]
      rw [heq, Finset.sum_ite_eq']
      simp
    rw [hsum, add_zero]
    unfold gapTuple; simp
  | succ j ih =>
    have hj' : j < m := by omega
    have hprev := ih hj'
    have hlt : (t ⟨j, hj'⟩).1 < (t ⟨j + 1, hj⟩).1 := ht (by show j < j + 1; omega)
    have hgap : gapTuple t ⟨j + 1, hj⟩ = (t ⟨j + 1, hj⟩).1 - (t ⟨j, hj'⟩).1 - 1 := by
      unfold gapTuple
      have hne : j + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
    have hsum_step : (∑ i : Fin m, if i.1 ≤ j + 1 then gapTuple t i else 0) =
        (∑ i : Fin m, if i.1 ≤ j then gapTuple t i else 0) + gapTuple t ⟨j + 1, hj⟩ := by
      have heq : ∀ i : Fin m, (if i.1 ≤ j + 1 then gapTuple t i else 0) =
          (if i.1 ≤ j then gapTuple t i else 0) +
            (if i = ⟨j + 1, hj⟩ then gapTuple t i else 0) := by
        intro ⟨i, hi⟩
        by_cases h1 : i ≤ j
        · have h2 : i ≤ j + 1 := by omega
          have h3 : (⟨i, hi⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := by
            intro he; have hv := congrArg Fin.val he; dsimp only at hv; omega
          simp [h1, h2, h3]
        · by_cases h2 : i = j + 1
          · subst h2
            have hle : j + 1 ≤ j + 1 := le_rfl
            have heq' : (⟨j + 1, hi⟩ : Fin m) = ⟨j + 1, hj⟩ := rfl
            simp only [h1, hle, heq', ↓reduceIte, zero_add]
          · have h3 : ¬ i ≤ j + 1 := by omega
            have h4 : (⟨i, hi⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := by
              intro he; have hv := congrArg Fin.val he; dsimp only at hv; omega
            simp [h1, h3, h4]
      simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    dsimp only at hprev ⊢
    rw [hsum_step, hgap]
    omega

lemma gapTuple_injOn_strictMono {M m : ℕ} :
    Set.InjOn (fun (t : Fin m → Fin M) => fun j : Fin m => (⟨gapTuple t j, gapTuple_lt t j⟩ : Fin M))
      {t : Fin m → Fin M | StrictMono t} := by
  intro t1 ht1 t2 ht2 heq
  ext j
  have h1 := strictMono_pos_eq_sum_gapTuple ht1 j
  have h2 := strictMono_pos_eq_sum_gapTuple ht2 j
  have hgap : ∀ i : Fin m, gapTuple t1 i = gapTuple t2 i := fun i =>
    congrArg Fin.val (congrFun heq i)
  simp_rw [hgap] at h1
  linarith

/-- End difference after `r` steps starting from offset `x0 : ℤ`. -/
def endDiff (x0 : ℤ) {r : ℕ} (g gstar : Fin r → ℕ) : ℤ :=
  x0 + ∑ j : Fin r, ((g j : ℤ) - (gstar j : ℤ))

/-- Collision weight `2^{# zeros}` along `r` steps starting from offset `x0 : ℤ`. -/
def collWeight (x0 : ℤ) {r : ℕ} (g gstar : Fin r → ℕ) : ℝ :=
  ∏ j : Fin r,
    if x0 + (∑ i : Fin r, if i.1 ≤ j.1 then ((g i : ℤ) - (gstar i : ℤ)) else 0) = 0 then
      (2 : ℝ)
    else 1

lemma strictMono_coll_eq_collWeight {M m : ℕ} {t tstar : Fin m → Fin M}
    (ht : StrictMono t) (hts : StrictMono tstar) :
    (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card =
      collWeight 0 (gapTuple t) (gapTuple tstar) := by
  unfold collWeight
  have hcond : ∀ j : Fin m,
      (t j = tstar j) ↔
        (0 : ℤ) + (∑ i : Fin m, if i.1 ≤ j.1 then
          ((gapTuple t i : ℤ) - (gapTuple tstar i : ℤ)) else 0) = 0 := by
    intro j
    have h1 := strictMono_pos_eq_sum_gapTuple ht j
    have h2 := strictMono_pos_eq_sum_gapTuple hts j
    have hsum_cast : (∑ i : Fin m, if i.1 ≤ j.1 then
          ((gapTuple t i : ℤ) - (gapTuple tstar i : ℤ)) else 0) =
        ((∑ i : Fin m, if i.1 ≤ j.1 then gapTuple t i else 0 : ℕ) : ℤ) -
          ((∑ i : Fin m, if i.1 ≤ j.1 then gapTuple tstar i else 0 : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [zero_add, hsum_cast, sub_eq_zero]
    constructor
    · intro heq
      have hv : (t j).1 = (tstar j).1 := congrArg Fin.val heq
      exact_mod_cast (show (∑ i : Fin m, if i.1 ≤ j.1 then gapTuple t i else 0) =
          ∑ i : Fin m, if i.1 ≤ j.1 then gapTuple tstar i else 0 by omega)
    · intro heq
      have hnat : (∑ i : Fin m, if i.1 ≤ j.1 then gapTuple t i else 0) =
          ∑ i : Fin m, if i.1 ≤ j.1 then gapTuple tstar i else 0 := by exact_mod_cast heq
      exact Fin.ext (by omega)
  have hprod : ∏ j : Fin m,
      (if (0 : ℤ) + (∑ i : Fin m, if i.1 ≤ j.1 then
          ((gapTuple t i : ℤ) - (gapTuple tstar i : ℤ)) else 0) = 0 then (2 : ℝ) else 1) =
      ∏ j : Fin m, (if t j = tstar j then (2 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hcond j]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Equivalence splitting `Fin (r + 1) → α` into `(Fin r → α) × α` via `Fin.snoc`. -/
def finSuccFunEquiv (r : ℕ) (α : Type*) : (Fin (r + 1) → α) ≃ (Fin r → α) × α where
  toFun f := (fun j => f j.castSucc, f (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc_last]
    · intro i; simp [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨g, x⟩
    ext j
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

@[simp] lemma finSuccFunEquiv_apply (r : ℕ) (α : Type*) (f : Fin (r + 1) → α) :
    finSuccFunEquiv r α f = (fun j => f j.castSucc, f (Fin.last r)) := rfl

/-- Equivalence splitting `Fin ((b + 1) * K) → α` into `(Fin (b * K) → α) × (Fin K → α)`. -/
def finBlockSplitEquiv (b K : ℕ) (α : Type*) :
    (Fin ((b + 1) * K) → α) ≃ (Fin (b * K) → α) × (Fin K → α) where
  toFun f :=
    (fun j => f ⟨j.1, by nlinarith [j.2]⟩,
     fun r => f ⟨b * K + r.1, by nlinarith [r.2]⟩)
  invFun p j :=
    if h : j.1 < b * K then p.1 ⟨j.1, h⟩
    else p.2 ⟨j.1 - b * K, by
      have hj : j.1 < b * K + K := by rw [← Nat.succ_mul]; exact j.2
      omega⟩
  left_inv f := by
    ext ⟨j, hj⟩
    by_cases h : j < b * K
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨g1, g2⟩
    ext j
    · simp [j.2]
    · have hnot : ¬ b * K + j.1 < b * K := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

@[simp] lemma finBlockSplitEquiv_apply (b K : ℕ) (α : Type*) (f : Fin ((b + 1) * K) → α) :
    finBlockSplitEquiv b K α f =
      (fun j => f ⟨j.1, by nlinarith [j.2]⟩,
       fun r => f ⟨b * K + r.1, by nlinarith [r.2]⟩) := rfl

/-- 1-step finite-box gap-difference bound: summing `aStar*(1-aStar)^gstar * a*(1-a)^g`
over `(gstar, g) ∈ Fin M × Fin M` with `x + g - gstar = d` is `≤ walkKernel a aStar d x`. -/
lemma single_step_gap_sum_le_walkKernel {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (M : ℕ) (d x : ℤ) :
    ∑ gstar : Fin M, ∑ g : Fin M,
      (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
        (aStar * (1 - aStar) ^ gstar.1) * (a * (1 - a) ^ g.1)
      else 0) ≤ walkKernel a aStar d x := by
  set ρ := 1 - a
  set ρs := 1 - aStar
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hρs0 : 0 ≤ ρs := by linarith
  have hρs1 : ρs < 1 := by linarith
  have hρρs0 : 0 ≤ ρ * ρs := mul_nonneg hρ0 hρs0
  have hρρs1 : ρ * ρs < 1 := by nlinarith
  have hterm_nn : ∀ gstar g : ℕ, 0 ≤ (aStar * ρs ^ gstar) * (a * ρ ^ g) := fun _ _ => by positivity
  by_cases hle : x ≤ d
  · set Δ := (d - x).natAbs
    have hΔ : (Δ : ℤ) = d - x := Int.natAbs_of_nonneg (by omega)
    have hinner : ∀ gstar : Fin M,
        ∑ g : Fin M,
          (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
            (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
          else 0) ≤ (a * aStar * ρ ^ Δ) * (ρ * ρs) ^ gstar.1 := by
      intro gstar
      by_cases hlt : gstar.1 + Δ < M
      · set g0 : Fin M := ⟨gstar.1 + Δ, hlt⟩
        have heq : ∀ g : Fin M,
            (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
              (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
            else 0) =
            if g = g0 then (aStar * ρs ^ gstar.1) * (a * ρ ^ (gstar.1 + Δ)) else 0 := by
          intro g
          have hiff : (x + (g.1 : ℤ) - (gstar.1 : ℤ) = d) ↔ g = g0 := by
            constructor
            · intro h; exact Fin.ext (by dsimp only [g0]; omega)
            · intro h; subst h; dsimp only [g0]; omega
          by_cases hg : g = g0
          · subst hg
            have htrue : x + (g0.1 : ℤ) - (gstar.1 : ℤ) = d := hiff.mpr rfl
            simp only [htrue, ↓reduceIte, g0]
          · have hng : ¬ x + (g.1 : ℤ) - (gstar.1 : ℤ) = d := fun h => hg (hiff.mp h)
            simp [hg, hng]
        simp_rw [heq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [pow_add, mul_pow]; exact le_of_eq (by ring)
      · have h0 : ∀ g : Fin M, ¬ x + (g.1 : ℤ) - (gstar.1 : ℤ) = d := by
          intro g hg; have := g.2; omega
        simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc ∑ gstar : Fin M, ∑ g : Fin M,
          (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
            (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
          else 0)
        ≤ ∑ gstar : Fin M, (a * aStar * ρ ^ Δ) * (ρ * ρs) ^ gstar.1 :=
          Finset.sum_le_sum fun gstar _ => hinner gstar
      _ = ∑ n ∈ Finset.range M, (a * aStar * ρ ^ Δ) * (ρ * ρs) ^ n :=
          Fin.sum_univ_eq_sum_range (fun n => (a * aStar * ρ ^ Δ) * (ρ * ρs) ^ n) M
      _ ≤ ∑' n : ℕ, (a * aStar * ρ ^ Δ) * (ρ * ρs) ^ n :=
          ((summable_geometric_of_lt_one hρρs0 hρρs1).mul_left _).sum_le_tsum
            (Finset.range M) (fun n _ => by positivity)
      _ = walkKernel a aStar d x := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρρs0 hρρs1]
          unfold walkKernel; dsimp only [ρ, ρs, Δ]
          simp only [hle, ↓reduceIte, div_eq_mul_inv]
          ring
  · set Δ := (x - d).natAbs
    have hΔ : (Δ : ℤ) = x - d := Int.natAbs_of_nonneg (by omega)
    rw [Finset.sum_comm]
    have hinner : ∀ g : Fin M,
        ∑ gstar : Fin M,
          (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
            (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
          else 0) ≤ (a * aStar * ρs ^ Δ) * (ρ * ρs) ^ g.1 := by
      intro g
      by_cases hlt : g.1 + Δ < M
      · set gs0 : Fin M := ⟨g.1 + Δ, hlt⟩
        have heq : ∀ gstar : Fin M,
            (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
              (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
            else 0) =
            if gstar = gs0 then (aStar * ρs ^ (g.1 + Δ)) * (a * ρ ^ g.1) else 0 := by
          intro gstar
          have hiff : (x + (g.1 : ℤ) - (gstar.1 : ℤ) = d) ↔ gstar = gs0 := by
            constructor
            · intro h; exact Fin.ext (by dsimp only [gs0]; omega)
            · intro h; subst h; dsimp only [gs0]; omega
          by_cases hgs : gstar = gs0
          · subst hgs
            have htrue : x + (g.1 : ℤ) - (gs0.1 : ℤ) = d := hiff.mpr rfl
            simp only [htrue, ↓reduceIte, gs0]
          · have hng : ¬ x + (g.1 : ℤ) - (gstar.1 : ℤ) = d := fun h => hgs (hiff.mp h)
            simp [hgs, hng]
        simp_rw [heq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [pow_add, mul_pow]; exact le_of_eq (by ring)
      · have h0 : ∀ gstar : Fin M, ¬ x + (g.1 : ℤ) - (gstar.1 : ℤ) = d := by
          intro gstar hg; have := gstar.2; omega
        simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc ∑ g : Fin M, ∑ gstar : Fin M,
          (if x + (g.1 : ℤ) - (gstar.1 : ℤ) = d then
            (aStar * ρs ^ gstar.1) * (a * ρ ^ g.1)
          else 0)
        ≤ ∑ g : Fin M, (a * aStar * ρs ^ Δ) * (ρ * ρs) ^ g.1 :=
          Finset.sum_le_sum fun g _ => hinner g
      _ = ∑ n ∈ Finset.range M, (a * aStar * ρs ^ Δ) * (ρ * ρs) ^ n :=
          Fin.sum_univ_eq_sum_range (fun n => (a * aStar * ρs ^ Δ) * (ρ * ρs) ^ n) M
      _ ≤ ∑' n : ℕ, (a * aStar * ρs ^ Δ) * (ρ * ρs) ^ n :=
          ((summable_geometric_of_lt_one hρρs0 hρρs1).mul_left _).sum_le_tsum
            (Finset.range M) (fun n _ => by positivity)
      _ = walkKernel a aStar d x := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρρs0 hρρs1]
          unfold walkKernel; dsimp only [ρ, ρs, Δ]
          simp only [hle, ↓reduceIte, div_eq_mul_inv]
          ring

/-- Single-block `r`-step induction: finite-box gap sum with fixed start `x0` and end `d`
is bounded above by `transferPowBin a aStar r d x0`. -/
lemma single_block_gap_sum_le_transferPowBin {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (M : ℕ) :
    ∀ (r : ℕ) (d x0 : ℤ),
      ∑ gstar : Fin r → Fin M, ∑ g : Fin r → Fin M,
        (if endDiff x0 (fun j => (g j).1) (fun j => (gstar j).1) = d then
          (∏ j : Fin r, aStar * (1 - aStar) ^ (gstar j).1) *
          (∏ j : Fin r, a * (1 - a) ^ (g j).1) *
          collWeight x0 (fun j => (g j).1) (fun j => (gstar j).1)
        else 0)
      ≤ transferPowBin a aStar r d x0
  | 0, d, x0 => by
    simp only [endDiff, collWeight, transferPowBin, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, Finset.prod_empty, mul_one]
    have heq : (x0 = d) ↔ (d = x0) := eq_comm
    simp [heq]
  | r + 1, d, x0 => by
    have hih := single_block_gap_sum_le_transferPowBin ha0 ha1 hs0 hs1 M r
    have heq_equiv :
        ∑ gstar : Fin (r + 1) → Fin M, ∑ g : Fin (r + 1) → Fin M,
          (if endDiff x0 (fun j => (g j).1) (fun j => (gstar j).1) = d then
            (∏ j : Fin (r + 1), aStar * (1 - aStar) ^ (gstar j).1) *
            (∏ j : Fin (r + 1), a * (1 - a) ^ (g j).1) *
            collWeight x0 (fun j => (g j).1) (fun j => (gstar j).1)
          else 0) =
        ∑ pstar : (Fin r → Fin M) × Fin M, ∑ p : (Fin r → Fin M) × Fin M,
          (if endDiff x0 (fun j => (p.1 j).1) (fun j => (pstar.1 j).1) +
                (p.2.1 : ℤ) - (pstar.2.1 : ℤ) = d then
            ((if d = 0 then (2 : ℝ) else 1) *
              ((aStar * (1 - aStar) ^ pstar.2.1) * (a * (1 - a) ^ p.2.1))) *
            ((∏ j : Fin r, aStar * (1 - aStar) ^ (pstar.1 j).1) *
              (∏ j : Fin r, a * (1 - a) ^ (p.1 j).1) *
              collWeight x0 (fun j => (p.1 j).1) (fun j => (pstar.1 j).1))
          else 0) := by
      refine Fintype.sum_equiv (finSuccFunEquiv r (Fin M)) _ _ fun gstar => ?_
      refine Fintype.sum_equiv (finSuccFunEquiv r (Fin M)) _ _ fun g => ?_
      simp only [finSuccFunEquiv_apply]
      have hend : endDiff x0 (fun j => (g j).1) (fun j => (gstar j).1) =
          endDiff x0 (fun j => (g j.castSucc).1) (fun j => (gstar j.castSucc).1) +
            ((g (Fin.last r)).1 : ℤ) - ((gstar (Fin.last r)).1 : ℤ) := by
        unfold endDiff
        rw [Fin.sum_univ_castSucc]
        ring
      have hcoll : collWeight x0 (fun j => (g j).1) (fun j => (gstar j).1) =
          collWeight x0 (fun j => (g j.castSucc).1) (fun j => (gstar j.castSucc).1) *
            (if endDiff x0 (fun j => (g j).1) (fun j => (gstar j).1) = 0 then (2 : ℝ) else 1) := by
        unfold collWeight
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hsum_eq : (∑ i : Fin (r + 1), if i.1 ≤ j.castSucc.1 then
                ((g i).1 : ℤ) - ((gstar i).1 : ℤ) else 0) =
              ∑ i : Fin r, if i.1 ≤ j.1 then
                ((g i.castSucc).1 : ℤ) - ((gstar i.castSucc).1 : ℤ) else 0 := by
            rw [Fin.sum_univ_castSucc]
            have hnot : ¬ (Fin.last r).1 ≤ j.1 := by
              have := j.2; simp only [Fin.val_last]; omega
            simp only [Fin.val_castSucc, hnot, ↓reduceIte, add_zero]
          rw [hsum_eq]
        · have hall : ∀ i : Fin (r + 1), i.1 ≤ (Fin.last r).1 := fun i => by
            have := i.2; simp only [Fin.val_last]; omega
          simp only [hall, ↓reduceIte]
          rfl
      rw [hend] at hcoll ⊢
      by_cases hcond : endDiff x0 (fun j => (g j.castSucc).1) (fun j => (gstar j.castSucc).1) +
          ((g (Fin.last r)).1 : ℤ) - ((gstar (Fin.last r)).1 : ℤ) = d
      · simp only [hcond, ↓reduceIte]
        rw [hcoll, hcond, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        ring
      · simp only [hcond, ↓reduceIte]
    rw [heq_equiv]
    -- Reorder sums: outer over (gstar_init, g_init), group by x = endDiff x0 g_init gstar_init
    set S : Finset ℤ := Finset.Icc (x0 - (r : ℤ) * (M : ℤ)) (x0 + (r : ℤ) * (M : ℤ))
    have hmemS : ∀ (g1 g2 : Fin r → Fin M),
        endDiff x0 (fun j => (g1 j).1) (fun j => (g2 j).1) ∈ S := by
      intro g1 g2
      simp only [S, Finset.mem_Icc, endDiff]
      have hlb : -((r : ℤ) * (M : ℤ)) ≤ ∑ j : Fin r, (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) := by
        calc -((r : ℤ) * (M : ℤ)) = ∑ _j : Fin r, -(M : ℤ) := by simp
          _ ≤ ∑ j : Fin r, (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) :=
              Finset.sum_le_sum fun j _ => by have := (g2 j).2; omega
      have hub : ∑ j : Fin r, (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) ≤ (r : ℤ) * (M : ℤ) := by
        calc ∑ j : Fin r, (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ))
            ≤ ∑ _j : Fin r, (M : ℤ) := Finset.sum_le_sum fun j _ => by have := (g1 j).2; omega
          _ = (r : ℤ) * (M : ℤ) := by simp
      constructor <;> linarith
    -- Rewrite double product sum into sum over x ∈ S of (step sum) * (init sum)
    have hfactor :
        ∑ pstar : (Fin r → Fin M) × Fin M, ∑ p : (Fin r → Fin M) × Fin M,
          (if endDiff x0 (fun j => (p.1 j).1) (fun j => (pstar.1 j).1) +
                (p.2.1 : ℤ) - (pstar.2.1 : ℤ) = d then
            ((if d = 0 then (2 : ℝ) else 1) *
              ((aStar * (1 - aStar) ^ pstar.2.1) * (a * (1 - a) ^ p.2.1))) *
            ((∏ j : Fin r, aStar * (1 - aStar) ^ (pstar.1 j).1) *
              (∏ j : Fin r, a * (1 - a) ^ (p.1 j).1) *
              collWeight x0 (fun j => (p.1 j).1) (fun j => (pstar.1 j).1))
          else 0) =
        (if d = 0 then (2 : ℝ) else 1) *
          ∑ x ∈ S,
            (∑ gstar_l : Fin M, ∑ g_l : Fin M,
              if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
              else 0) *
            (∑ gstar_i : Fin r → Fin M, ∑ g_i : Fin r → Fin M,
              if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
                (∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1)
              else 0) := by
      -- First expand Fintype.sum_prod_type on LHS and pull out (gstar_i, g_i)
      simp_rw [Fintype.sum_prod_type]
      have hswap : ∀ (gstar_i : Fin r → Fin M),
          ∑ gstar_l : Fin M, ∑ g_i : Fin r → Fin M, ∑ g_l : Fin M,
            (if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) +
                  (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
              ((if d = 0 then (2 : ℝ) else 1) *
                ((aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1))) *
              ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1))
            else 0) =
          (if d = 0 then (2 : ℝ) else 1) *
            ∑ g_i : Fin r → Fin M,
              ∑ x ∈ S,
                (if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
                  (∑ gstar_l : Fin M, ∑ g_l : Fin M,
                    if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                      (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
                    else 0) *
                  ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                    (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                    collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1))
                else 0) := by
        intro gstar_i
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g_i _ => ?_
        set x := endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1)
        have hxS : x ∈ S := hmemS g_i gstar_i
        have hcollapse : ∑ y ∈ S,
            (if x = y then
              (∑ gstar_l : Fin M, ∑ g_l : Fin M,
                if y + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                  (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
                else 0) *
              ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1))
            else 0) =
            (∑ gstar_l : Fin M, ∑ g_l : Fin M,
              if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
              else 0) *
            ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
              (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
              collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1)) := by
          rw [Finset.sum_ite_eq S x]
          simp [hxS]
        rw [hcollapse, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun gstar_l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g_l _ => ?_
        split_ifs <;> ring
      simp_rw [hswap]
      rw [← Finset.mul_sum]
      congr 1
      have hcomm1 : ∀ (gstar_i : Fin r → Fin M),
          ∑ g_i : Fin r → Fin M, ∑ x ∈ S,
            (if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
              (∑ gstar_l : Fin M, ∑ g_l : Fin M,
                if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                  (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
                else 0) *
              ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1))
            else 0) =
          ∑ x ∈ S, ∑ g_i : Fin r → Fin M,
            (if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
              (∑ gstar_l : Fin M, ∑ g_l : Fin M,
                if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
                  (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
                else 0) *
              ((∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
                (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
                collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1))
            else 0) := fun gstar_i => Finset.sum_comm
      simp_rw [hcomm1]
      rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun gstar_i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g_i _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    have hB0 : 0 ≤ (if d = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
    have hterm_le : ∀ x ∈ S,
        (∑ gstar_l : Fin M, ∑ g_l : Fin M,
          if x + (g_l.1 : ℤ) - (gstar_l.1 : ℤ) = d then
            (aStar * (1 - aStar) ^ gstar_l.1) * (a * (1 - a) ^ g_l.1)
          else 0) *
        (∑ gstar_i : Fin r → Fin M, ∑ g_i : Fin r → Fin M,
          if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
            (∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
            (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
            collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1)
          else 0) ≤
        walkKernel a aStar d x * transferPowBin a aStar r x x0 := by
      intro x _
      have h1 := single_step_gap_sum_le_walkKernel ha0 ha1 hs0 hs1 M d x
      have h2 := hih x x0
      have h2_nn : 0 ≤ ∑ gstar_i : Fin r → Fin M, ∑ g_i : Fin r → Fin M,
          if endDiff x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) = x then
            (∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1) *
            (∏ j : Fin r, a * (1 - a) ^ (g_i j).1) *
            collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1)
          else 0 := by
        refine Finset.sum_nonneg fun gstar_i _ => Finset.sum_nonneg fun g_i _ => ?_
        split_ifs
        · have h1_nn : 0 ≤ ∏ j : Fin r, aStar * (1 - aStar) ^ (gstar_i j).1 :=
            Finset.prod_nonneg fun j _ => by
              have : 0 ≤ 1 - aStar := by linarith
              positivity
          have h2_nn' : 0 ≤ ∏ j : Fin r, a * (1 - a) ^ (g_i j).1 :=
            Finset.prod_nonneg fun j _ => by
              have : 0 ≤ 1 - a := by linarith
              positivity
          have h3_nn : 0 ≤ collWeight x0 (fun j => (g_i j).1) (fun j => (gstar_i j).1) :=
            Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
          positivity
        · exact le_rfl
      exact mul_le_mul h1 h2 h2_nn (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
    calc (if d = 0 then (2 : ℝ) else 1) *
          ∑ x ∈ S, _ * _
        ≤ (if d = 0 then (2 : ℝ) else 1) *
            ∑ x ∈ S, walkKernel a aStar d x * transferPowBin a aStar r x x0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hB0
      _ ≤ (if d = 0 then (2 : ℝ) else 1) *
            ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar r x x0 :=
          mul_le_mul_of_nonneg_left
            ((walkKernel_mul_transferPowBin_summable ha0 ha1 hs0 hs1 r d x0).sum_le_tsum S
              (fun x _ => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
                (transferPowBin_nonneg ha0 ha1 hs0 hs1 r x x0))) hB0
      _ = transferPowBin a aStar (r + 1) d x0 := rfl

/-- Raw block-mixture weight on gap tuples `g : Fin (b * K) → ℕ`. -/
noncomputable def blockMixRawWeight (a θ : ℝ) (K b : ℕ) (g : Fin (b * K) → ℕ) : ℝ :=
  ∏ s : Fin b,
    ((1 / 2 : ℝ) *
        (∏ r : Fin K,
          (1 - (1 - a) * Real.exp θ) *
            ((1 - a) * Real.exp θ) ^ (g ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩)) +
      (1 / 2 : ℝ) *
        (∏ r : Fin K,
          (1 - (1 - a) * Real.exp (-θ)) *
            ((1 - a) * Real.exp (-θ)) ^ (g ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩)))

/-- Multi-block induction on `b`: finite-box gap sum with end offset `d` is `≤ (M_K^b δ₀) d`. -/
lemma multi_block_gap_sum_le_blockMix_iter {a θ : ℝ} {K : ℕ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1)
    (hK : 1 ≤ K) (M : ℕ) :
    ∀ (b : ℕ) (d : ℤ),
      ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M,
        (if endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) = d then
          blockMixRawWeight a θ K b (fun j => (gstar j).1) *
          (∏ j : Fin (b * K), a * (1 - a) ^ (g j).1) *
          collWeight 0 (fun j => (g j).1) (fun j => (gstar j).1)
        else 0)
      ≤ (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
          (fun d' => if d' = 0 then (1 : ℝ) else 0)) d
  | 0, d => by
    simp [endDiff, blockMixRawWeight, collWeight, eq_comm]
  | b + 1, d => by
    have hih := multi_block_gap_sum_le_blockMix_iter ha0 ha1 hθ hrp hrp_e hK M b
    have hrm : (1 - a) * Real.exp (-θ) < 1 := by
      have : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    have ⟨hap0, hap1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrp
    have ⟨ham0, ham1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrm
    set ap := 1 - (1 - a) * Real.exp θ
    set am := 1 - (1 - a) * Real.exp (-θ)
    have h1ap : 1 - ap = (1 - a) * Real.exp θ := by dsimp only [ap]; ring
    have h1am : 1 - am = (1 - a) * Real.exp (-θ) := by dsimp only [am]; ring
    set u_b : ℤ → ℝ := Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
      (fun d' => if d' = 0 then (1 : ℝ) else 0)
    -- Split Fin ((b + 1) * K) → Fin M into prefix (Fin (b * K) → Fin M) and suffix (Fin K → Fin M)
    have heq_split :
        ∑ gstar : Fin ((b + 1) * K) → Fin M, ∑ g : Fin ((b + 1) * K) → Fin M,
          (if endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) = d then
            blockMixRawWeight a θ K (b + 1) (fun j => (gstar j).1) *
            (∏ j : Fin ((b + 1) * K), a * (1 - a) ^ (g j).1) *
            collWeight 0 (fun j => (g j).1) (fun j => (gstar j).1)
          else 0) =
        ∑ ps : (Fin (b * K) → Fin M) × (Fin K → Fin M),
        ∑ p : (Fin (b * K) → Fin M) × (Fin K → Fin M),
          (if endDiff (endDiff 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
                (fun r => (p.2 r).1) (fun r => (ps.2 r).1) = d then
            (((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (ps.2 r).1) +
              (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (ps.2 r).1)) *
              (∏ r : Fin K, a * (1 - a) ^ (p.2 r).1) *
              collWeight (endDiff 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
                (fun r => (p.2 r).1) (fun r => (ps.2 r).1)) *
            (blockMixRawWeight a θ K b (fun j => (ps.1 j).1) *
              (∏ j : Fin (b * K), a * (1 - a) ^ (p.1 j).1) *
              collWeight 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
          else 0) := by
      refine Fintype.sum_equiv (finBlockSplitEquiv b K (Fin M)) _ _ fun gstar => ?_
      refine Fintype.sum_equiv (finBlockSplitEquiv b K (Fin M)) _ _ fun g => ?_
      simp only [finBlockSplitEquiv_apply]
      set g1 : Fin (b * K) → ℕ := fun j => (g ⟨j.1, by nlinarith [j.2]⟩).1
      set g2 : Fin K → ℕ := fun r => (g ⟨b * K + r.1, by nlinarith [r.2]⟩).1
      set gs1 : Fin (b * K) → ℕ := fun j => (gstar ⟨j.1, by nlinarith [j.2]⟩).1
      set gs2 : Fin K → ℕ := fun r => (gstar ⟨b * K + r.1, by nlinarith [r.2]⟩).1
      -- Helper splitting sum/prod over Fin ((b + 1) * K) into Fin (b * K) and Fin K
      have hsum_split : ∀ (h : Fin ((b + 1) * K) → ℤ),
          ∑ j : Fin ((b + 1) * K), h j =
            (∑ j : Fin (b * K), h ⟨j.1, by nlinarith [j.2]⟩) +
            ∑ r : Fin K, h ⟨b * K + r.1, by nlinarith [r.2]⟩ := by
        intro h
        have hlen : (b + 1) * K = b * K + K := Nat.succ_mul b K
        let e : Fin (b * K) ⊕ Fin K ≃ Fin ((b + 1) * K) :=
          (finSumFinEquiv).trans (finCongr hlen.symm)
        rw [← Fintype.sum_equiv e (fun x => h (e x)) h (fun _ => rfl), Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => congrArg h (Fin.ext (by simp [e]))
        · refine Finset.sum_congr rfl fun i _ => congrArg h (Fin.ext (by simp [e]))
      have hprod_split : ∀ (h : Fin ((b + 1) * K) → ℝ),
          ∏ j : Fin ((b + 1) * K), h j =
            (∏ j : Fin (b * K), h ⟨j.1, by nlinarith [j.2]⟩) *
            ∏ r : Fin K, h ⟨b * K + r.1, by nlinarith [r.2]⟩ := by
        intro h
        have hlen : (b + 1) * K = b * K + K := Nat.succ_mul b K
        let e : Fin (b * K) ⊕ Fin K ≃ Fin ((b + 1) * K) :=
          (finSumFinEquiv).trans (finCongr hlen.symm)
        rw [← Fintype.prod_equiv e (fun x => h (e x)) h (fun _ => rfl), Fintype.prod_sum_type]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun i _ => congrArg h (Fin.ext (by simp [e]))
        · refine Finset.prod_congr rfl fun i _ => congrArg h (Fin.ext (by simp [e]))
      have hend : endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) =
          endDiff (endDiff 0 g1 gs1) g2 gs2 := by
        unfold endDiff
        rw [hsum_split]; ring
      have hbm : blockMixRawWeight a θ K (b + 1) (fun j => (gstar j).1) =
          blockMixRawWeight a θ K b gs1 *
            ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ gs2 r) +
             (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ gs2 r)) := by
        unfold blockMixRawWeight
        rw [Fin.prod_univ_castSucc]
        simp only [h1ap, h1am, Fin.val_castSucc, Fin.val_last]
        rfl
      have hgeom : ∏ j : Fin ((b + 1) * K), a * (1 - a) ^ (g j).1 =
          (∏ j : Fin (b * K), a * (1 - a) ^ g1 j) * ∏ r : Fin K, a * (1 - a) ^ g2 r :=
        hprod_split (fun j => a * (1 - a) ^ (g j).1)
      have hcoll : collWeight 0 (fun j => (g j).1) (fun j => (gstar j).1) =
          collWeight 0 g1 gs1 * collWeight (endDiff 0 g1 gs1) g2 gs2 := by
        unfold collWeight
        rw [hprod_split]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; congr 1; congr 1
          rw [hsum_split]
          have hzero : ∑ r : Fin K, (if (b * K + r.1) ≤ j.1 then
                ((g ⟨b * K + r.1, by nlinarith [r.2]⟩).1 : ℤ) -
                ((gstar ⟨b * K + r.1, by nlinarith [r.2]⟩).1 : ℤ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hnot : ¬ b * K + r.1 ≤ j.1 := by have := j.2; omega
            simp [hnot]
          rw [hzero, add_zero]
        · refine Finset.prod_congr rfl fun r _ => ?_
          congr 1; congr 1
          rw [hsum_split]
          unfold endDiff
          have hall : ∀ j : Fin (b * K), j.1 ≤ b * K + r.1 := fun j => by have := j.2; omega
          have hiff : ∀ i : Fin K, (b * K + i.1 ≤ b * K + r.1) ↔ i.1 ≤ r.1 := fun i => by omega
          simp only [hall, hiff, ↓reduceIte]
          ring
      rw [hend, hbm, hgeom, hcoll]
      change (if endDiff (endDiff 0 g1 gs1) g2 gs2 = d then _ else 0) =
             (if endDiff (endDiff 0 g1 gs1) g2 gs2 = d then
               (((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ gs2 r) +
                 (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ gs2 r)) *
                 (∏ r : Fin K, a * (1 - a) ^ g2 r) *
                 collWeight (endDiff 0 g1 gs1) g2 gs2) *
               (blockMixRawWeight a θ K b gs1 *
                 (∏ j : Fin (b * K), a * (1 - a) ^ g1 j) *
                 collWeight 0 g1 gs1)
             else 0)
      split_ifs <;> ring
    rw [heq_split]
    -- Group by intermediate endpoint k = endDiff 0 p.1 ps.1 ∈ S
    set S : Finset ℤ := Finset.Icc (-((b * K : ℕ) : ℤ) * (M : ℤ)) (((b * K : ℕ) : ℤ) * (M : ℤ))
    have hmemS : ∀ (g1 g2 : Fin (b * K) → Fin M),
        endDiff 0 (fun j => (g1 j).1) (fun j => (g2 j).1) ∈ S := by
      intro g1 g2
      simp only [S, Finset.mem_Icc, endDiff, zero_add]
      have hlb : -(((b * K : ℕ) : ℤ) * (M : ℤ)) ≤ ∑ j : Fin (b * K), (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) := by
        calc -(((b * K : ℕ) : ℤ) * (M : ℤ)) = ∑ _j : Fin (b * K), -(M : ℤ) := by simp
          _ ≤ ∑ j : Fin (b * K), (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) :=
              Finset.sum_le_sum fun j _ => by have := (g2 j).2; omega
      have hub : ∑ j : Fin (b * K), (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ)) ≤ ((b * K : ℕ) : ℤ) * (M : ℤ) := by
        calc ∑ j : Fin (b * K), (((g1 j).1 : ℤ) - ((g2 j).1 : ℤ))
            ≤ ∑ _j : Fin (b * K), (M : ℤ) := Finset.sum_le_sum fun j _ => by have := (g1 j).2; omega
          _ = ((b * K : ℕ) : ℤ) * (M : ℤ) := by simp
      exact ⟨by linarith, by linarith⟩
    -- Factor sum over S
    have hfactor :
        ∑ ps : (Fin (b * K) → Fin M) × (Fin K → Fin M),
        ∑ p : (Fin (b * K) → Fin M) × (Fin K → Fin M),
          (if endDiff (endDiff 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
                (fun r => (p.2 r).1) (fun r => (ps.2 r).1) = d then
            (((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (ps.2 r).1) +
              (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (ps.2 r).1)) *
              (∏ r : Fin K, a * (1 - a) ^ (p.2 r).1) *
              collWeight (endDiff 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
                (fun r => (p.2 r).1) (fun r => (ps.2 r).1)) *
            (blockMixRawWeight a θ K b (fun j => (ps.1 j).1) *
              (∏ j : Fin (b * K), a * (1 - a) ^ (p.1 j).1) *
              collWeight 0 (fun j => (p.1 j).1) (fun j => (ps.1 j).1))
          else 0) =
        ∑ k ∈ S,
          (∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
            if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
              ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
               (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
              (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
              collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
            else 0) *
          (∑ gs1 : Fin (b * K) → Fin M, ∑ g1 : Fin (b * K) → Fin M,
            if endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1) = k then
              blockMixRawWeight a θ K b (fun j => (gs1 j).1) *
              (∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1) *
              collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1)
            else 0) := by
      simp_rw [Fintype.sum_prod_type]
      have hswap : ∀ (gs1 : Fin (b * K) → Fin M),
          ∑ gs2 : Fin K → Fin M, ∑ g1 : Fin (b * K) → Fin M, ∑ g2 : Fin K → Fin M,
            (if endDiff (endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1))
                  (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
              (((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
                (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
                (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
                collWeight (endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1))
                  (fun r => (g2 r).1) (fun r => (gs2 r).1)) *
              (blockMixRawWeight a θ K b (fun j => (gs1 j).1) *
                (∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1) *
                collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1))
            else 0) =
          ∑ k ∈ S, ∑ g1 : Fin (b * K) → Fin M,
            (if endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1) = k then
              (∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
                if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
                  ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
                   (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
                  (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
                  collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
                else 0) *
              (blockMixRawWeight a θ K b (fun j => (gs1 j).1) *
                (∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1) *
                collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1))
            else 0) := by
        intro gs1
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [Finset.sum_comm (s := S) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun g1 _ => ?_
        set k := endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1)
        have hkS : k ∈ S := hmemS g1 gs1
        rw [Finset.sum_ite_eq S k]
        simp only [hkS, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun gs2 _ => ?_
        refine Finset.sum_congr rfl fun g2 _ => ?_
        split_ifs <;> ring
      simp_rw [hswap]
      rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun gs1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    -- Bound each k-term by blockMixKernel a θ K d k * u_b k
    have hk_le : ∀ k ∈ S,
        (∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
          if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
            ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
             (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
            (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
            collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
          else 0) *
        (∑ gs1 : Fin (b * K) → Fin M, ∑ g1 : Fin (b * K) → Fin M,
          if endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1) = k then
            blockMixRawWeight a θ K b (fun j => (gs1 j).1) *
            (∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1) *
            collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1)
          else 0) ≤
        blockMixKernel a θ K d k * u_b k := by
      intro k _
      have hblk_le : ∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
          (if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
            ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
             (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
            (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
            collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
          else 0) ≤ blockMixKernel a θ K d k := by
        have hsplit2 : ∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
            (if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
              ((1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) +
               (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1)) *
              (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
              collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
            else 0) =
            (1 / 2 : ℝ) *
              (∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
                if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
                  (∏ r : Fin K, ap * (1 - ap) ^ (gs2 r).1) *
                  (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
                  collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
                else 0) +
            (1 / 2 : ℝ) *
              (∑ gs2 : Fin K → Fin M, ∑ g2 : Fin K → Fin M,
                if endDiff k (fun r => (g2 r).1) (fun r => (gs2 r).1) = d then
                  (∏ r : Fin K, am * (1 - am) ^ (gs2 r).1) *
                  (∏ r : Fin K, a * (1 - a) ^ (g2 r).1) *
                  collWeight k (fun r => (g2 r).1) (fun r => (gs2 r).1)
                else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun gs2 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g2 _ => ?_
          split_ifs <;> ring
        rw [hsplit2]
        unfold blockMixKernel; dsimp only
        have hp := single_block_gap_sum_le_transferPowBin ha0 ha1 hap0 hap1 M K d k
        have hm := single_block_gap_sum_le_transferPowBin ha0 ha1 ham0 ham1 M K d k
        linarith only [hp, hm]
      have hpref_nn : 0 ≤ ∑ gs1 : Fin (b * K) → Fin M, ∑ g1 : Fin (b * K) → Fin M,
          if endDiff 0 (fun j => (g1 j).1) (fun j => (gs1 j).1) = k then
            blockMixRawWeight a θ K b (fun j => (gs1 j).1) *
            (∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1) *
            collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1)
          else 0 := by
        refine Finset.sum_nonneg fun gs1 _ => Finset.sum_nonneg fun g1 _ => ?_
        split_ifs
        · have hbm_nn : 0 ≤ blockMixRawWeight a θ K b (fun j => (gs1 j).1) :=
            Finset.prod_nonneg fun s _ => by
              have h1 : 0 ≤ ∏ r : Fin K, (1 - (1 - a) * Real.exp θ) *
                  ((1 - a) * Real.exp θ) ^ (gs1 ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩).1 :=
                Finset.prod_nonneg fun r _ =>
                  mul_nonneg hap0.le (pow_nonneg (mul_nonneg (by linarith only [ha1]) (Real.exp_pos _).le) _)
              have h2 : 0 ≤ ∏ r : Fin K, (1 - (1 - a) * Real.exp (-θ)) *
                  ((1 - a) * Real.exp (-θ)) ^ (gs1 ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩).1 :=
                Finset.prod_nonneg fun r _ =>
                  mul_nonneg ham0.le (pow_nonneg (mul_nonneg (by linarith only [ha1]) (Real.exp_pos _).le) _)
              dsimp only
              linarith only [h1, h2]
          have hg_nn : 0 ≤ ∏ j : Fin (b * K), a * (1 - a) ^ (g1 j).1 :=
            Finset.prod_nonneg fun j _ => mul_nonneg ha0.le (pow_nonneg (by linarith only [ha1]) _)
          have hc_nn : 0 ≤ collWeight 0 (fun j => (g1 j).1) (fun j => (gs1 j).1) :=
            Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
          exact mul_nonneg (mul_nonneg hbm_nn hg_nn) hc_nn
        · exact le_rfl
      exact mul_le_mul hblk_le (hih k) hpref_nn (blockMixKernel_nonneg ha0 ha1 hθ hrp K d k)
    have hinv_b := blockMix_iter_invariants ha0 ha1 hθ hrp hrp_e hK b
    have hstep_b := applyBlockMix_props ha0 ha1 hθ hrp hrp_e hK hinv_b.1 hinv_b.2.1 hinv_b.2.2.1
    have hiter_step : (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) (b + 1)
        (fun d' => if d' = 0 then (1 : ℝ) else 0)) d =
        ∑' k : ℤ, blockMixKernel a θ K d k * u_b k :=
      congrFun (Function.iterate_succ_apply' (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b _) d
    rw [hiter_step]
    calc ∑ k ∈ S, _ * _
        ≤ ∑ k ∈ S, blockMixKernel a θ K d k * u_b k := Finset.sum_le_sum hk_le
      _ ≤ ∑' k : ℤ, blockMixKernel a θ K d k * u_b k :=
          (hstep_b.2.1 d).sum_le_tsum S (fun k _ =>
            mul_nonneg (blockMixKernel_nonneg ha0 ha1 hθ hrp K d k) (hinv_b.1 k))

/-- **Glue Lemma 1 for `SI-07c`:** Truncated finite-horizon collision sum under the
block-mixture law is bounded by `b * 2^K * (pureDiscreteOpBound a θ K)^b`. -/
theorem trunc_collision_sum_le_blockMix_iter
    (a θ : ℝ) (K b M : ℕ)
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hM : b * K ≤ M)
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
      Real.exp (θ / 2) < 1) :
    (∑ tstar : Fin (b * K) → Fin M, if StrictMono tstar then
      blockMixGapProd a θ K b tstar *
        (∑ t : Fin (b * K) → Fin M, if StrictMono t then
          geomGapProd a t * (2 : ℝ) ^ (Finset.univ.filter (fun j => t j = tstar j)).card
        else 0)
    else 0)
      ≤ (b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b := by
  have _ : 0 < M := by nlinarith
  have hrm : (1 - a) * Real.exp (-θ) < 1 := by
    have : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have ⟨hap0, hap1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrp
  have ⟨ham0, ham1, _, _, _, _⟩ := tilted_param_bounds ha0 ha1 hrm
  -- Embed {StrictMono tstar} × {StrictMono t} into (Fin (b*K) → Fin M) × (Fin (b*K) → Fin M) via gapTuple
  let Φ : (Fin (b * K) → Fin M) → (Fin (b * K) → Fin M) :=
    fun t j => ⟨gapTuple t j, gapTuple_lt t j⟩
  let rawTerm : (Fin (b * K) → Fin M) → (Fin (b * K) → Fin M) → ℝ :=
    fun gstar g =>
      blockMixRawWeight a θ K b (fun j => (gstar j).1) *
      (∏ j : Fin (b * K), a * (1 - a) ^ (g j).1) *
      collWeight 0 (fun j => (g j).1) (fun j => (gstar j).1)
  have hraw_nn : ∀ gstar g, 0 ≤ rawTerm gstar g := by
    intro gstar g
    dsimp only [rawTerm]
    have hbm_nn : 0 ≤ blockMixRawWeight a θ K b (fun j => (gstar j).1) :=
      Finset.prod_nonneg fun s _ => by
        have h1 : 0 ≤ ∏ r : Fin K, (1 - (1 - a) * Real.exp θ) *
            ((1 - a) * Real.exp θ) ^ (gstar ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩).1 :=
          Finset.prod_nonneg fun r _ => by
            have h1a : 0 ≤ 1 - (1 - a) * Real.exp θ := by linarith
            have h1b : 0 ≤ (1 - a) * Real.exp θ := by positivity
            positivity
        have h2 : 0 ≤ ∏ r : Fin K, (1 - (1 - a) * Real.exp (-θ)) *
            ((1 - a) * Real.exp (-θ)) ^ (gstar ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩).1 :=
          Finset.prod_nonneg fun r _ => by
            have h2a : 0 ≤ 1 - (1 - a) * Real.exp (-θ) := by linarith
            have h2b : 0 ≤ (1 - a) * Real.exp (-θ) := by positivity
            positivity
        linarith
    have hg_nn : 0 ≤ ∏ j : Fin (b * K), a * (1 - a) ^ (g j).1 :=
      Finset.prod_nonneg fun j _ => by
        have : 0 ≤ 1 - a := by linarith
        positivity
    have hc_nn : 0 ≤ collWeight 0 (fun j => (g j).1) (fun j => (gstar j).1) :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
    positivity
  -- Bound LHS by full sum ∑ gstar, ∑ g, rawTerm gstar g
  have hlhs_le_full :
      ∑ tstar : Fin (b * K) → Fin M, (if StrictMono tstar then
        blockMixGapProd a θ K b tstar *
          ∑ t : Fin (b * K) → Fin M, if StrictMono t then
            geomGapProd a t * (2 : ℝ) ^ (Finset.univ.filter (fun j => t j = tstar j)).card
          else 0
      else 0) ≤
      ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M, rawTerm gstar g := by
    let smSet : Finset (Fin (b * K) → Fin M) := Finset.univ.filter StrictMono
    have hsm_inj : Set.InjOn Φ ↑smSet := fun t1 ht1 t2 ht2 heq => by
      have h1 : StrictMono t1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).2
      have h2 : StrictMono t2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).2
      exact gapTuple_injOn_strictMono h1 h2 heq
    have hlhs_eq :
        ∑ tstar : Fin (b * K) → Fin M, (if StrictMono tstar then
          blockMixGapProd a θ K b tstar *
            ∑ t : Fin (b * K) → Fin M, if StrictMono t then
              geomGapProd a t * (2 : ℝ) ^ (Finset.univ.filter (fun j => t j = tstar j)).card
            else 0
        else 0) =
        ∑ tstar ∈ smSet, ∑ t ∈ smSet, rawTerm (Φ tstar) (Φ t) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun tstar hts => ?_
      have hts_sm : StrictMono tstar := (Finset.mem_filter.mp hts).2
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_sm : StrictMono t := (Finset.mem_filter.mp ht).2
      rw [strictMono_coll_eq_collWeight ht_sm hts_sm]
      dsimp only [rawTerm, Φ, blockMixGapProd, blockMixRawWeight, geomGapProd]
      ring
    rw [hlhs_eq]
    calc ∑ tstar ∈ smSet, ∑ t ∈ smSet, rawTerm (Φ tstar) (Φ t)
        ≤ ∑ tstar ∈ smSet, ∑ g : Fin (b * K) → Fin M, rawTerm (Φ tstar) g := by
          refine Finset.sum_le_sum fun tstar _ => ?_
          rw [← Finset.sum_image hsm_inj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun g _ _ => hraw_nn (Φ tstar) g)
      _ = ∑ gstar ∈ smSet.image Φ, ∑ g : Fin (b * K) → Fin M, rawTerm gstar g :=
          (Finset.sum_image (f := fun gstar => ∑ g : Fin (b * K) → Fin M, rawTerm gstar g) hsm_inj).symm
      _ ≤ ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M, rawTerm gstar g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun gstar _ _ => Finset.sum_nonneg fun g _ => hraw_nn gstar g)
  -- Group full sum by final offset d = endDiff 0 g gstar ∈ S_final
  set S_final : Finset ℤ := Finset.Icc (-((b * K : ℕ) : ℤ) * (M : ℤ)) (((b * K : ℕ) : ℤ) * (M : ℤ))
  have hmemS : ∀ (g gstar : Fin (b * K) → Fin M),
      endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) ∈ S_final := by
    intro g gstar
    simp only [S_final, Finset.mem_Icc, endDiff, zero_add]
    have hlb : -(((b * K : ℕ) : ℤ) * (M : ℤ)) ≤ ∑ j : Fin (b * K), (((g j).1 : ℤ) - ((gstar j).1 : ℤ)) := by
      calc -(((b * K : ℕ) : ℤ) * (M : ℤ)) = ∑ _j : Fin (b * K), -(M : ℤ) := by simp
        _ ≤ ∑ j : Fin (b * K), (((g j).1 : ℤ) - ((gstar j).1 : ℤ)) :=
            Finset.sum_le_sum fun j _ => by have := (gstar j).2; omega
    have hub : ∑ j : Fin (b * K), (((g j).1 : ℤ) - ((gstar j).1 : ℤ)) ≤ ((b * K : ℕ) : ℤ) * (M : ℤ) := by
      calc ∑ j : Fin (b * K), (((g j).1 : ℤ) - ((gstar j).1 : ℤ))
          ≤ ∑ _j : Fin (b * K), (M : ℤ) := Finset.sum_le_sum fun j _ => by have := (g j).2; omega
        _ = ((b * K : ℕ) : ℤ) * (M : ℤ) := by simp
    exact ⟨by linarith, by linarith⟩
  have hgroup : ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M, rawTerm gstar g =
      ∑ d ∈ S_final, ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M,
        if endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) = d then rawTerm gstar g else 0 := by
    rw [Finset.sum_comm (s := S_final) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun gstar _ => ?_
    rw [Finset.sum_comm (s := S_final) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_ite_eq S_final]
    simp [hmemS g gstar]
  have hinv_b := blockMix_iter_invariants ha0 ha1 hθ hrp hrp_e hK b
  calc ∑ tstar : Fin (b * K) → Fin M, (if StrictMono tstar then
        blockMixGapProd a θ K b tstar *
          ∑ t : Fin (b * K) → Fin M, if StrictMono t then
            geomGapProd a t * (2 : ℝ) ^ (Finset.univ.filter (fun j => t j = tstar j)).card
          else 0
      else 0)
      ≤ ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M, rawTerm gstar g := hlhs_le_full
    _ = ∑ d ∈ S_final, ∑ gstar : Fin (b * K) → Fin M, ∑ g : Fin (b * K) → Fin M,
          if endDiff 0 (fun j => (g j).1) (fun j => (gstar j).1) = d then rawTerm gstar g else 0 := hgroup
    _ ≤ ∑ d ∈ S_final,
          (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
            (fun d' => if d' = 0 then (1 : ℝ) else 0)) d :=
        Finset.sum_le_sum fun d _ =>
          multi_block_gap_sum_le_blockMix_iter ha0 ha1 hθ hrp hrp_e hK M b d
    _ ≤ ∑' d : ℤ,
          (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
            (fun d' => if d' = 0 then (1 : ℝ) else 0)) d :=
        hinv_b.2.1.sum_le_tsum S_final (fun d _ => hinv_b.1 d)
    _ ≤ (b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b :=
        blockMix_telescoping_bound a θ K ha0 ha1 hθ hrp hrp_e hK b hb

/-! ### Part 5: Pure-Discrete `SI-07c` Glue Lemma 2 (`trunc_blockMix_KL_le_pureDiscrete`) -/

/-- Exact ordinary moments `∑' n : ℕ, a * (1 - a)^n * n^d` for `d = 0, 1, 2, 3, 4` (`0 < a < 1`). -/
lemma geom_ordinary_moments {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ρ := 1 - a
    (HasSum (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 0) 1) ∧
    (HasSum (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 1) (ρ / a)) ∧
    (HasSum (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 2) (ρ * (1 + ρ) / a ^ 2)) ∧
    (HasSum (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 3) (ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 3)) ∧
    (HasSum (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 4) (ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) / a ^ 4)) := by
  dsimp only
  set ρ := 1 - a
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hnorm : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs : ∀ d : ℕ, Summable (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ d) := by
    intro d
    have h := (summable_pow_mul_geometric_of_norm_lt_one d hnorm).mul_left a
    exact h.congr fun n => by ring
  -- Shift recurrence: a * S_d = a * ρ * ∑' n, ((n + 1)^d - n^d) * ρ^n for d ≥ 1
  have hrec : ∀ d : ℕ, 1 ≤ d →
      a * (∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ d) =
        ρ * ∑' n : ℕ, a * ρ ^ n * (((n : ℝ) + 1) ^ d - (n : ℝ) ^ d) := by
    intro d hd
    have hshift : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ d =
        ∑' n : ℕ, a * ρ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ d := by
      rw [(hs d).tsum_eq_zero_add]
      have h0 : a * ρ ^ 0 * ((0 : ℕ) : ℝ) ^ d = 0 := by
        simp [zero_pow (by omega : d ≠ 0)]
      rw [h0, zero_add]
    have hmul_s : Summable (fun n : ℕ => ρ * (a * ρ ^ n * (n : ℝ) ^ d)) := (hs d).mul_left ρ
    have hmul_s1 : Summable (fun n : ℕ => ρ * (a * ρ ^ n * ((n : ℝ) + 1) ^ d)) := by
      have h := (summable_nat_add_iff 1).mpr (hs d)
      refine h.congr fun n => ?_
      rw [pow_succ]; push_cast; ring
    have hstep : (1 - ρ) * (∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ d) =
        ∑' n : ℕ, ρ * (a * ρ ^ n * (((n : ℝ) + 1) ^ d - (n : ℝ) ^ d)) := by
      have h1 : (1 - ρ) * (∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ d) =
          (∑' n : ℕ, a * ρ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ d) -
          ∑' n : ℕ, ρ * (a * ρ ^ n * (n : ℝ) ^ d) := by
        rw [sub_mul, one_mul, tsum_mul_left]
        congr 1
      have heq1 : (fun n : ℕ => a * ρ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ d) =
          fun n : ℕ => ρ * (a * ρ ^ n * ((n : ℝ) + 1) ^ d) := by
        ext n; rw [pow_succ]; push_cast; ring
      rw [h1, heq1, ← hmul_s1.tsum_sub hmul_s]
      congr 1; ext n; ring
    have h1ρ : 1 - ρ = a := by dsimp only [ρ]; ring
    rw [h1ρ, tsum_mul_left] at hstep
    exact hstep
  have hS0 : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 0 = 1 := by
    have heq : (fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 0) = fun n : ℕ => a * ρ ^ n := by
      ext n; simp
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    have : 1 - ρ = a := by dsimp only [ρ]; ring
    rw [this]; field_simp [ha0.ne']
  have hS1 : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 1 = ρ / a := by
    have h := hrec 1 (by omega)
    have heq : (fun n : ℕ => a * ρ ^ n * (((n : ℝ) + 1) ^ 1 - (n : ℝ) ^ 1)) =
        fun n : ℕ => a * ρ ^ n * (n : ℝ) ^ 0 := by ext n; ring
    rw [heq, hS0, mul_one] at h
    rw [eq_div_iff ha0.ne']; linarith
  have hS2 : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 2 = ρ * (1 + ρ) / a ^ 2 := by
    have h := hrec 2 (by omega)
    have heq : (fun n : ℕ => a * ρ ^ n * (((n : ℝ) + 1) ^ 2 - (n : ℝ) ^ 2)) =
        fun n : ℕ => 2 * (a * ρ ^ n * (n : ℝ) ^ 1) + a * ρ ^ n * (n : ℝ) ^ 0 := by ext n; ring
    rw [heq, ((hs 1).mul_left 2).tsum_add (hs 0), tsum_mul_left, hS1, hS0] at h
    rw [eq_div_iff (pow_ne_zero 2 ha0.ne')]
    have h1 : a * (a * ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 2) = a * (ρ * (2 * (ρ / a) + 1)) :=
      congrArg (a * ·) h
    have h2 : a * (ρ * (2 * (ρ / a) + 1)) = ρ * (1 + ρ) := by
      field_simp [ha0.ne']; dsimp only [ρ]; ring
    linarith
  have hS3 : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 3 = ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 3 := by
    have h := hrec 3 (by omega)
    have heq : (fun n : ℕ => a * ρ ^ n * (((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3)) =
        fun n : ℕ => (3 * (a * ρ ^ n * (n : ℝ) ^ 2) + 3 * (a * ρ ^ n * (n : ℝ) ^ 1)) +
          a * ρ ^ n * (n : ℝ) ^ 0 := by ext n; ring
    rw [heq, (((hs 2).mul_left 3).add ((hs 1).mul_left 3)).tsum_add (hs 0),
      ((hs 2).mul_left 3).tsum_add ((hs 1).mul_left 3),
      tsum_mul_left, tsum_mul_left, hS2, hS1, hS0] at h
    rw [eq_div_iff (pow_ne_zero 3 ha0.ne')]
    have h1 := congrArg (a ^ 2 * ·) h
    have h2 : a ^ 2 * (ρ * (3 * (ρ * (1 + ρ) / a ^ 2) + 3 * (ρ / a) + 1)) =
        ρ * (1 + 4 * ρ + ρ ^ 2) := by
      field_simp [ha0.ne']; dsimp only [ρ]; ring
    linarith
  have hS4 : ∑' n : ℕ, a * ρ ^ n * (n : ℝ) ^ 4 =
      ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) / a ^ 4 := by
    have h := hrec 4 (by omega)
    have heq : (fun n : ℕ => a * ρ ^ n * (((n : ℝ) + 1) ^ 4 - (n : ℝ) ^ 4)) =
        fun n : ℕ => ((4 * (a * ρ ^ n * (n : ℝ) ^ 3) + 6 * (a * ρ ^ n * (n : ℝ) ^ 2)) +
          4 * (a * ρ ^ n * (n : ℝ) ^ 1)) + a * ρ ^ n * (n : ℝ) ^ 0 := by ext n; ring
    rw [heq,
      ((((hs 3).mul_left 4).add ((hs 2).mul_left 6)).add ((hs 1).mul_left 4)).tsum_add (hs 0),
      (((hs 3).mul_left 4).add ((hs 2).mul_left 6)).tsum_add ((hs 1).mul_left 4),
      ((hs 3).mul_left 4).tsum_add ((hs 2).mul_left 6),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hS3, hS2, hS1, hS0] at h
    rw [eq_div_iff (pow_ne_zero 4 ha0.ne')]
    have h1 := congrArg (a ^ 3 * ·) h
    have h2 : a ^ 3 * (ρ * (4 * (ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 3) +
        6 * (ρ * (1 + ρ) / a ^ 2) + 4 * (ρ / a) + 1)) =
        ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) := by
      field_simp [ha0.ne']; dsimp only [ρ]; ring
    linarith
  exact ⟨hS0 ▸ (hs 0).hasSum, hS1 ▸ (hs 1).hasSum, hS2 ▸ (hs 2).hasSum,
    hS3 ▸ (hs 3).hasSum, hS4 ▸ (hs 4).hasSum⟩

/-- Truncated 1D central moments of `Geom_0(a)` converge to `(1, 0, k2, k3, k4 + 3 k2^2)`. -/
lemma geom_central_moments_tendsto {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ρ := 1 - a
    let μ := ρ / a
    let k2 := ρ / a ^ 2
    let k3 := ρ * (1 + ρ) / a ^ 3
    let k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
    Tendsto (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 0) atTop (nhds 1) ∧
    Tendsto (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 1) atTop (nhds 0) ∧
    Tendsto (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 2) atTop (nhds k2) ∧
    Tendsto (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 3) atTop (nhds k3) ∧
    Tendsto (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 4) atTop (nhds (k4 + 3 * k2 ^ 2)) := by
  dsimp only
  set ρ := 1 - a
  set μ := ρ / a
  set k2 := ρ / a ^ 2
  set k3 := ρ * (1 + ρ) / a ^ 3
  set k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
  have ⟨h0, h1, h2, h3, h4⟩ := geom_ordinary_moments ha0 ha1
  have ht0 := h0.tendsto_sum_nat
  have ht1 := h1.tendsto_sum_nat
  have ht2 := h2.tendsto_sum_nat
  have ht3 := h3.tendsto_sum_nat
  have ht4 := h4.tendsto_sum_nat
  have hcast_sum : ∀ (f : ℕ → ℝ) (M : ℕ), ∑ j : Fin M, f j.1 = ∑ j ∈ Finset.range M, f j :=
    fun f M => Fin.sum_univ_eq_sum_range f M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 0) =
        fun M : ℕ => ∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 0 := by
      ext M
      rw [hcast_sum (fun j => a * ρ ^ j * ((j : ℝ) - μ) ^ 0)]
      simp only [pow_zero]
    rw [heq]; exact ht0
  · have heq : (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 1) =
        fun M : ℕ => (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 1) -
          μ * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 0) := by
      ext M
      rw [hcast_sum (fun j => a * ρ ^ j * ((j : ℝ) - μ) ^ 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hlim := ht1.sub (ht0.const_mul μ)
    have hval : ρ / a - μ * 1 = 0 := by dsimp only [μ]; ring
    rwa [hval] at hlim
  · have heq : (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 2) =
        fun M : ℕ => (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 2) -
          2 * μ * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 1) +
          μ ^ 2 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 0) := by
      ext M
      rw [hcast_sum (fun j => a * ρ ^ j * ((j : ℝ) - μ) ^ 2), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hlim := (ht2.sub (ht1.const_mul (2 * μ))).add (ht0.const_mul (μ ^ 2))
    have hval : ρ * (1 + ρ) / a ^ 2 - 2 * μ * (ρ / a) + μ ^ 2 * 1 = k2 := by
      dsimp only [μ, k2]; field_simp [ha0.ne']; dsimp only [ρ]; ring
    rwa [hval] at hlim
  · have heq : (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 3) =
        fun M : ℕ => ((∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 3) -
          3 * μ * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 2) +
          3 * μ ^ 2 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 1)) -
          μ ^ 3 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 0) := by
      ext M
      rw [hcast_sum (fun j => a * ρ ^ j * ((j : ℝ) - μ) ^ 3), Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hlim := ((ht3.sub (ht2.const_mul (3 * μ))).add (ht1.const_mul (3 * μ ^ 2))).sub
      (ht0.const_mul (μ ^ 3))
    have hval : ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 3 - 3 * μ * (ρ * (1 + ρ) / a ^ 2) +
        3 * μ ^ 2 * (ρ / a) - μ ^ 3 * 1 = k3 := by
      dsimp only [μ, k3]; field_simp [ha0.ne']; dsimp only [ρ]; ring
    rwa [hval] at hlim
  · have heq : (fun M : ℕ => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ 4) =
        fun M : ℕ => (((∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 4) -
          4 * μ * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 3) +
          6 * μ ^ 2 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 2)) -
          4 * μ ^ 3 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 1)) +
          μ ^ 4 * (∑ j ∈ Finset.range M, a * ρ ^ j * (j : ℝ) ^ 0) := by
      ext M
      rw [hcast_sum (fun j => a * ρ ^ j * ((j : ℝ) - μ) ^ 4), Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hlim := (((ht4.sub (ht3.const_mul (4 * μ))).add (ht2.const_mul (6 * μ ^ 2))).sub
      (ht1.const_mul (4 * μ ^ 3))).add (ht0.const_mul (μ ^ 4))
    have hval : ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) / a ^ 4 -
        4 * μ * (ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 3) +
        6 * μ ^ 2 * (ρ * (1 + ρ) / a ^ 2) -
        4 * μ ^ 3 * (ρ / a) + μ ^ 4 * 1 = k4 + 3 * k2 ^ 2 := by
      dsimp only [μ, k2, k4]; field_simp [ha0.ne']; dsimp only [ρ]; ring
    rwa [hval] at hlim

/-- Induction on `K` for truncated `K`-fold block central moments `T_p(K, M)` (`p = 0..4`). -/
lemma block_central_moments_tendsto {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ K : ℕ,
      let ρ := 1 - a
      let μ := ρ / a
      let k2 := ρ / a ^ 2
      let k3 := ρ * (1 + ρ) / a ^ 3
      let k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
      Tendsto (fun M : ℕ => ∑ g : Fin K → Fin M,
        (∏ r : Fin K, a * ρ ^ (g r).1) * (∑ r : Fin K, ((g r).1 - μ)) ^ 0) atTop (nhds 1) ∧
      Tendsto (fun M : ℕ => ∑ g : Fin K → Fin M,
        (∏ r : Fin K, a * ρ ^ (g r).1) * (∑ r : Fin K, ((g r).1 - μ)) ^ 1) atTop (nhds 0) ∧
      Tendsto (fun M : ℕ => ∑ g : Fin K → Fin M,
        (∏ r : Fin K, a * ρ ^ (g r).1) * (∑ r : Fin K, ((g r).1 - μ)) ^ 2) atTop (nhds ((K : ℝ) * k2)) ∧
      Tendsto (fun M : ℕ => ∑ g : Fin K → Fin M,
        (∏ r : Fin K, a * ρ ^ (g r).1) * (∑ r : Fin K, ((g r).1 - μ)) ^ 3) atTop (nhds ((K : ℝ) * k3)) ∧
      Tendsto (fun M : ℕ => ∑ g : Fin K → Fin M,
        (∏ r : Fin K, a * ρ ^ (g r).1) * (∑ r : Fin K, ((g r).1 - μ)) ^ 4) atTop
        (nhds (3 * ((K : ℝ) * k2) ^ 2 + (K : ℝ) * k4))
  | 0 => by
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | K + 1 => by
    dsimp only
    set ρ := 1 - a
    set μ := ρ / a
    set k2 := ρ / a ^ 2
    set k3 := ρ * (1 + ρ) / a ^ 3
    set k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
    have ⟨ih0, ih1, ih2, ih3, ih4⟩ := block_central_moments_tendsto ha0 ha1 K
    have ⟨m0, m1, m2, m3, m4⟩ := geom_central_moments_tendsto ha0 ha1
    -- Helper: split Fin (K + 1) → Fin M into (Fin K → Fin M) × Fin M
    let T : ℕ → ℕ → ℕ → ℝ := fun n p M =>
      ∑ g : Fin n → Fin M, (∏ r : Fin n, a * ρ ^ (g r).1) * (∑ r : Fin n, ((g r).1 - μ)) ^ p
    let m : ℕ → ℕ → ℝ := fun d M => ∑ j : Fin M, a * ρ ^ j.1 * ((j.1 : ℝ) - μ) ^ d
    have hsplit_pow : ∀ (M : ℕ) (p : ℕ),
        T (K + 1) p M =
          ∑ g : Fin K → Fin M, ∑ j : Fin M,
            ((∏ r : Fin K, a * ρ ^ (g r).1) * (a * ρ ^ j.1)) *
            ((∑ r : Fin K, ((g r).1 - μ)) + ((j.1 : ℝ) - μ)) ^ p := by
      intro M p
      dsimp only [T]
      rw [Fintype.sum_equiv (finSuccFunEquiv K (Fin M)) _
        (fun q : (Fin K → Fin M) × Fin M =>
          ((∏ r : Fin K, a * ρ ^ (q.1 r).1) * (a * ρ ^ q.2.1)) *
            ((∑ r : Fin K, ((q.1 r).1 - μ)) + ((q.2.1 : ℝ) - μ)) ^ p)
        (fun g => by
          simp only [finSuccFunEquiv_apply]
          rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc])]
      exact Fintype.sum_prod_type _
    have hT0 : ∀ M, T (K + 1) 0 M = T K 0 M * m 0 M := by
      intro M; rw [hsplit_pow M 0]
      dsimp only [T, m]
      simp only [pow_zero, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
    have hT1 : ∀ M, T (K + 1) 1 M = T K 1 M * m 0 M + T K 0 M * m 1 M := by
      intro M; rw [hsplit_pow M 1]
      dsimp only [T, m]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hT2 : ∀ M, T (K + 1) 2 M =
        T K 2 M * m 0 M + 2 * (T K 1 M * m 1 M) + T K 0 M * m 2 M := by
      intro M; rw [hsplit_pow M 2]
      dsimp only [T, m]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hT3 : ∀ M, T (K + 1) 3 M =
        T K 3 M * m 0 M + 3 * (T K 2 M * m 1 M) + 3 * (T K 1 M * m 2 M) + T K 0 M * m 3 M := by
      intro M; rw [hsplit_pow M 3]
      dsimp only [T, m]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hT4 : ∀ M, T (K + 1) 4 M =
        T K 4 M * m 0 M + 4 * (T K 3 M * m 1 M) + 6 * (T K 2 M * m 2 M) +
          4 * (T K 1 M * m 3 M) + T K 0 M * m 4 M := by
      intro M; rw [hsplit_pow M 4]
      dsimp only [T, m]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change Tendsto (T (K + 1) 0) atTop (nhds 1)
      rw [show T (K + 1) 0 = fun M => T K 0 M * m 0 M from funext hT0]
      simpa only [mul_one] using ih0.mul m0
    · change Tendsto (T (K + 1) 1) atTop (nhds 0)
      rw [show T (K + 1) 1 = fun M => T K 1 M * m 0 M + T K 0 M * m 1 M from funext hT1]
      simpa only [zero_mul, mul_zero, add_zero] using (ih1.mul m0).add (ih0.mul m1)
    · change Tendsto (T (K + 1) 2) atTop (nhds (((K + 1 : ℕ) : ℝ) * k2))
      rw [show T (K + 1) 2 = fun M => T K 2 M * m 0 M + 2 * (T K 1 M * m 1 M) + T K 0 M * m 2 M from funext hT2]
      have hlim := ((ih2.mul m0).add ((ih1.mul m1).const_mul 2)).add (ih0.mul m2)
      have hval : (K : ℝ) * k2 * 1 + 2 * (0 * 0) + 1 * k2 = ((K + 1 : ℕ) : ℝ) * k2 := by
        push_cast; ring
      rwa [hval] at hlim
    · change Tendsto (T (K + 1) 3) atTop (nhds (((K + 1 : ℕ) : ℝ) * k3))
      rw [show T (K + 1) 3 = fun M => T K 3 M * m 0 M + 3 * (T K 2 M * m 1 M) +
          3 * (T K 1 M * m 2 M) + T K 0 M * m 3 M from funext hT3]
      have hlim := (((ih3.mul m0).add ((ih2.mul m1).const_mul 3)).add
        ((ih1.mul m2).const_mul 3)).add (ih0.mul m3)
      have hval : (K : ℝ) * k3 * 1 + 3 * ((K : ℝ) * k2 * 0) + 3 * (0 * k2) + 1 * k3 =
          ((K + 1 : ℕ) : ℝ) * k3 := by
        push_cast; ring
      rwa [hval] at hlim
    · change Tendsto (T (K + 1) 4) atTop (nhds (3 * (((K + 1 : ℕ) : ℝ) * k2) ^ 2 + ((K + 1 : ℕ) : ℝ) * k4))
      rw [show T (K + 1) 4 = fun M => T K 4 M * m 0 M + 4 * (T K 3 M * m 1 M) +
          6 * (T K 2 M * m 2 M) + 4 * (T K 1 M * m 3 M) + T K 0 M * m 4 M from funext hT4]
      have hlim := ((((ih4.mul m0).add ((ih3.mul m1).const_mul 4)).add
        ((ih2.mul m2).const_mul 6)).add ((ih1.mul m3).const_mul 4)).add (ih0.mul m4)
      have hval : (3 * ((K : ℝ) * k2) ^ 2 + (K : ℝ) * k4) * 1 +
          4 * ((K : ℝ) * k3 * 0) + 6 * ((K : ℝ) * k2 * k2) +
          4 * (0 * k3) + 1 * (k4 + 3 * k2 ^ 2) =
          3 * (((K + 1 : ℕ) : ℝ) * k2) ^ 2 + ((K + 1 : ℕ) : ℝ) * k4 := by
        push_cast; ring
      rwa [hval] at hlim

/-- **Glue Lemma 2 for `SI-07c`:** Truncated finite-horizon KL divergence between
`Geom_0(a)^{⊗ bK}` and the block mixture `Q_mix^{⊗ b}` is bounded by
`b * (pureDiscreteKLBound a θ K + ε) + 1` for all `M ≥ max M₀ (b * K)`. -/
theorem trunc_blockMix_KL_le_pureDiscrete
    (a ε : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 500) (hε : 0 < ε) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    ∃ M₀ : ℕ, ∀ (b M : ℕ), 1 ≤ b → max M₀ (b * K) ≤ M →
      (∑ tstar : Fin (b * K) → Fin M, if StrictMono tstar then
        geomGapProd a tstar * Real.log (geomGapProd a tstar / blockMixGapProd a θ K b tstar)
      else 0)
        ≤ (b : ℝ) * (pureDiscreteKLBound a θ K + ε) + 1 := by
  dsimp only
  set K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
  set θ : ℝ := (3 / 20 : ℝ) * a ^ 2
  set ρ : ℝ := 1 - a
  have ⟨ha_lt1, hθ0, hrp, _, hK1, _, _⟩ := small_a_params_valid ha0 ha1
  have hrm : ρ * Real.exp (-θ) < 1 := by
    have hlt1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [θ]; linarith)
    have hmul : ρ * Real.exp (-θ) < ρ * 1 := mul_lt_mul_of_pos_left hlt1 (by dsimp only [ρ]; linarith)
    dsimp only [ρ] at *; linarith
  have ⟨hap0, hap1, _, _, _, _⟩ := tilted_param_bounds ha0 ha_lt1 hrp
  have ⟨ham0, ham1, _, _, _, _⟩ := tilted_param_bounds ha0 ha_lt1 hrm
  set ap := 1 - ρ * Real.exp θ
  set am := 1 - ρ * Real.exp (-θ)
  set ψp := Real.log (a / ap)
  set ψm := Real.log (a / am)
  set μ := ρ / a
  set δ := ((K : ℝ) / 2) * (ψp - ψm - 2 * θ * μ)
  -- Single-block distributions p1, q1 on Fin K → Fin M
  let p1 : ∀ M : ℕ, (Fin K → Fin M) → ℝ := fun M g => ∏ r : Fin K, a * ρ ^ (g r).1
  let q1 : ∀ M : ℕ, (Fin K → Fin M) → ℝ := fun M g =>
    (1 / 2 : ℝ) * (∏ r : Fin K, ap * (1 - ap) ^ (g r).1) +
    (1 / 2 : ℝ) * (∏ r : Fin K, am * (1 - am) ^ (g r).1)
  have hp1_pos : ∀ M g, 0 < p1 M g := fun M g =>
    Finset.prod_pos fun r _ => mul_pos ha0 (pow_pos (by dsimp only [ρ]; linarith) _)
  have hq1_pos : ∀ M g, 0 < q1 M g := fun M g => by
    dsimp only [q1]
    have h1 : 0 < ∏ r : Fin K, ap * (1 - ap) ^ (g r).1 :=
      Finset.prod_pos fun r _ => mul_pos hap0 (pow_pos (by linarith) _)
    have h2 : 0 < ∏ r : Fin K, am * (1 - am) ^ (g r).1 :=
      Finset.prod_pos fun r _ => mul_pos ham0 (pow_pos (by linarith) _)
    linarith
  -- Truncated single-block KL and quartic upper bound
  let KL1 : ℕ → ℝ := fun M => ∑ g : Fin K → Fin M, p1 M g * Real.log (p1 M g / q1 M g)
  let Z1 : ∀ M : ℕ, (Fin K → Fin M) → ℝ := fun M g =>
    θ * (∑ r : Fin K, ((g r).1 - μ)) - δ
  let Q1 : ℕ → ℝ := fun M =>
    ∑ g : Fin K → Fin M, p1 M g * (((K : ℝ) / 2) * (ψp + ψm) - (Z1 M g) ^ 2 / 2 + (Z1 M g) ^ 4 / 12)
  have hKL1_le_Q1 : ∀ M : ℕ, KL1 M ≤ Q1 M := by
    intro M
    refine Finset.sum_le_sum fun g _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hp1_pos M g).le
    have hratio : q1 M g / p1 M g =
        Real.exp (-((K : ℝ) / 2) * (ψp + ψm)) * Real.cosh (Z1 M g) := by
      set S : ℝ := ∑ r : Fin K, ((g r).1 : ℝ)
      have h1ap : 1 - ap = ρ * Real.exp θ := by dsimp only [ap]; ring
      have h1am : 1 - am = ρ * Real.exp (-θ) := by dsimp only [am]; ring
      have hterm_p : (∏ r : Fin K, ap * (1 - ap) ^ (g r).1) / p1 M g =
          Real.exp (-(K : ℝ) * ψp + θ * S) := by
        dsimp only [p1]
        rw [← Finset.prod_div_distrib]
        have hfac : ∀ r : Fin K,
            (ap * (1 - ap) ^ (g r).1) / (a * ρ ^ (g r).1) =
              Real.exp (-ψp) * Real.exp (θ * ((g r).1 : ℝ)) := by
          intro r
          rw [h1ap, mul_pow, ← Real.exp_nat_mul]
          have hexp_psi : Real.exp (-ψp) = ap / a := by
            rw [Real.exp_neg, Real.exp_log (div_pos ha0 hap0), inv_div]
          rw [hexp_psi]
          have hρne : (ρ : ℝ) ≠ 0 := by dsimp only [ρ]; linarith
          have hpow_ne : ρ ^ (g r).1 ≠ 0 := pow_ne_zero _ hρne
          field_simp [ha0.ne', hpow_ne]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
        congr 1; dsimp only [S]; ring
      have hterm_m : (∏ r : Fin K, am * (1 - am) ^ (g r).1) / p1 M g =
          Real.exp (-(K : ℝ) * ψm - θ * S) := by
        dsimp only [p1]
        rw [← Finset.prod_div_distrib]
        have hfac : ∀ r : Fin K,
            (am * (1 - am) ^ (g r).1) / (a * ρ ^ (g r).1) =
              Real.exp (-ψm) * Real.exp ((-θ) * ((g r).1 : ℝ)) := by
          intro r
          rw [h1am, mul_pow, ← Real.exp_nat_mul]
          have hexp_psi : Real.exp (-ψm) = am / a := by
            rw [Real.exp_neg, Real.exp_log (div_pos ha0 ham0), inv_div]
          rw [hexp_psi]
          have hρne : (ρ : ℝ) ≠ 0 := by dsimp only [ρ]; linarith
          have hpow_ne : ρ ^ (g r).1 ≠ 0 := pow_ne_zero _ hρne
          field_simp [ha0.ne', hpow_ne]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
        congr 1; dsimp only [S]; ring
      have hZ_eq : Z1 M g = θ * (S - (K : ℝ) * μ) - δ := by
        dsimp only [Z1, S]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hexp1 : -((K : ℝ) / 2) * (ψp + ψm) + Z1 M g = -(K : ℝ) * ψp + θ * S := by
        rw [hZ_eq]; dsimp only [δ]; ring
      have hexp2 : -((K : ℝ) / 2) * (ψp + ψm) - Z1 M g = -(K : ℝ) * ψm - θ * S := by
        rw [hZ_eq]; dsimp only [δ]; ring
      dsimp only [q1]
      rw [add_div, mul_div_assoc, mul_div_assoc, hterm_p, hterm_m, Real.cosh_eq,
        ← hexp1, ← hexp2,
        Real.exp_add (-((K : ℝ) / 2) * (ψp + ψm)) (Z1 M g),
        Real.exp_sub (-((K : ℝ) / 2) * (ψp + ψm)) (Z1 M g),
        Real.exp_neg]
      ring
    have hlog_eq : Real.log (p1 M g / q1 M g) =
        ((K : ℝ) / 2) * (ψp + ψm) - Real.log (Real.cosh (Z1 M g)) := by
      have hinv : p1 M g / q1 M g = (q1 M g / p1 M g)⁻¹ := (inv_div _ _).symm
      rw [hinv, Real.log_inv, hratio, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',
        Real.log_exp]
      ring
    rw [hlog_eq]
    linarith [ln_cosh_quartic_lower (Z1 M g)]
  -- Show Q1 M → pureDiscreteKLBound a θ K as M → ∞
  have hQ1_tendsto : Tendsto Q1 atTop (nhds (pureDiscreteKLBound a θ K)) := by
    have ⟨ht0, ht1, ht2, ht3, ht4⟩ := block_central_moments_tendsto ha0 ha_lt1 K
    let T : ℕ → ℕ → ℝ := fun p M =>
      ∑ g : Fin K → Fin M, p1 M g * (∑ r : Fin K, ((g r).1 - μ)) ^ p
    have hQ1_eq : ∀ M : ℕ, Q1 M =
        (((K : ℝ) / 2) * (ψp + ψm) - δ ^ 2 / 2 + δ ^ 4 / 12) * T 0 M +
        (θ * δ - θ * δ ^ 3 / 3) * T 1 M +
        (-θ ^ 2 / 2 + θ ^ 2 * δ ^ 2 / 2) * T 2 M +
        (-θ ^ 3 * δ / 3) * T 3 M +
        (θ ^ 4 / 12) * T 4 M := by
      intro M
      dsimp only [Q1, Z1, T]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [show Q1 = fun M =>
        (((K : ℝ) / 2) * (ψp + ψm) - δ ^ 2 / 2 + δ ^ 4 / 12) * T 0 M +
        (θ * δ - θ * δ ^ 3 / 3) * T 1 M +
        (-θ ^ 2 / 2 + θ ^ 2 * δ ^ 2 / 2) * T 2 M +
        (-θ ^ 3 * δ / 3) * T 3 M +
        (θ ^ 4 / 12) * T 4 M from funext hQ1_eq]
    have hlim :=
      ((((ht0.const_mul (((K : ℝ) / 2) * (ψp + ψm) - δ ^ 2 / 2 + δ ^ 4 / 12)).add
        (ht1.const_mul (θ * δ - θ * δ ^ 3 / 3))).add
        (ht2.const_mul (-θ ^ 2 / 2 + θ ^ 2 * δ ^ 2 / 2))).add
        (ht3.const_mul (-θ ^ 3 * δ / 3))).add
        (ht4.const_mul (θ ^ 4 / 12))
    have hval :
        (((K : ℝ) / 2) * (ψp + ψm) - δ ^ 2 / 2 + δ ^ 4 / 12) * 1 +
        (θ * δ - θ * δ ^ 3 / 3) * 0 +
        (-θ ^ 2 / 2 + θ ^ 2 * δ ^ 2 / 2) * ((K : ℝ) * (ρ / a ^ 2)) +
        (-θ ^ 3 * δ / 3) * ((K : ℝ) * (ρ * (1 + ρ) / a ^ 3)) +
        (θ ^ 4 / 12) * (3 * ((K : ℝ) * (ρ / a ^ 2)) ^ 2 + (K : ℝ) * (ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4)) =
        pureDiscreteKLBound a θ K := by
      unfold pureDiscreteKLBound; dsimp only [ψp, ψm, μ, δ, ap, am, ρ]
      ring
    rwa [hval] at hlim
  -- Show 0 ≤ pureDiscreteKLBound a θ K using p log(p/q) ≥ p - q and ∑ (p1 - q1) → 0
  have hgeom_sum_1d : ∀ (c : ℝ) (M : ℕ), 0 < c → c < 1 →
      ∑ j : Fin M, c * (1 - c) ^ j.1 = 1 - (1 - c) ^ M := by
    intro c M hc0 hc1
    rw [Fin.sum_univ_eq_sum_range (fun n => c * (1 - c) ^ n) M, ← Finset.mul_sum,
      geom_sum_eq (by linarith)]
    have hne : (1 - c : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hbox_sum : ∀ (c : ℝ) (M : ℕ), 0 < c → c < 1 →
      ∑ g : Fin K → Fin M, (∏ r : Fin K, c * (1 - c) ^ (g r).1) = (1 - (1 - c) ^ M) ^ K := by
    intro c M hc0 hc1
    rw [← Fintype.prod_sum (fun (_ : Fin K) (j : Fin M) => c * (1 - c) ^ j.1)]
    simp only [hgeom_sum_1d c M hc0 hc1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp1_sum : ∀ M : ℕ, ∑ g : Fin K → Fin M, p1 M g = (1 - ρ ^ M) ^ K :=
    fun M => hbox_sum a M ha0 ha_lt1
  have hq1_sum : ∀ M : ℕ, ∑ g : Fin K → Fin M, q1 M g =
      (1 / 2 : ℝ) * (1 - (1 - ap) ^ M) ^ K + (1 / 2 : ℝ) * (1 - (1 - am) ^ M) ^ K := by
    intro M; dsimp only [q1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hbox_sum ap M hap0 hap1, hbox_sum am M ham0 ham1]
  have hKL_nonneg : 0 ≤ pureDiscreteKLBound a θ K := by
    have hlow : ∀ M : ℕ, (∑ g : Fin K → Fin M, p1 M g) - (∑ g : Fin K → Fin M, q1 M g) ≤ Q1 M := by
      intro M
      calc (∑ g : Fin K → Fin M, p1 M g) - (∑ g : Fin K → Fin M, q1 M g)
          = ∑ g : Fin K → Fin M, (p1 M g - q1 M g) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ KL1 M := Finset.sum_le_sum fun g _ => by
            have hp := hp1_pos M g
            have hq := hq1_pos M g
            have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
            have hinv : Real.log (p1 M g / q1 M g) = -Real.log (q1 M g / p1 M g) := by
              rw [← Real.log_inv, inv_div]
            rw [hinv]
            have hmul := mul_le_mul_of_nonneg_left hlog hp.le
            have hsimp : p1 M g * (q1 M g / p1 M g - 1) = q1 M g - p1 M g := by
              field_simp [hp.ne']
            linarith
        _ ≤ Q1 M := hKL1_le_Q1 M
    have ht_pow : ∀ c : ℝ, 0 < c → c < 1 →
        Tendsto (fun M : ℕ => (1 - (1 - c) ^ M) ^ K) atTop (nhds 1) := by
      intro c hc0 hc1
      have h0 : Tendsto (fun M : ℕ => (1 - c) ^ M) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      have h1 : Tendsto (fun M : ℕ => 1 - (1 - c) ^ M) atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      simpa only [one_pow] using h1.pow K
    have ht_diff : Tendsto (fun M : ℕ => (∑ g : Fin K → Fin M, p1 M g) -
        (∑ g : Fin K → Fin M, q1 M g)) atTop (nhds 0) := by
      simp_rw [hp1_sum, hq1_sum]
      have hp_t := ht_pow a ha0 ha_lt1
      have hq_t : Tendsto (fun M : ℕ => (1 / 2 : ℝ) * (1 - (1 - ap) ^ M) ^ K +
          (1 / 2 : ℝ) * (1 - (1 - am) ^ M) ^ K) atTop (nhds 1) := by
        have h := ((ht_pow ap hap0 hap1).const_mul (1 / 2 : ℝ)).add
          ((ht_pow am ham0 ham1).const_mul (1 / 2 : ℝ))
        norm_num at h
        exact h
      simpa only [sub_self] using hp_t.sub hq_t
    exact le_of_tendsto_of_tendsto ht_diff hQ1_tendsto (Eventually.of_forall hlow)
  -- Pick M₀ from Q1 M → pureDiscreteKLBound a θ K
  have hev : ∀ᶠ M in atTop, Q1 M < pureDiscreteKLBound a θ K + ε :=
    hQ1_tendsto.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun b M hb hM => ?_⟩
  have hM_ge_M0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hKL1_ub : KL1 M ≤ pureDiscreteKLBound a θ K + ε :=
    (hKL1_le_Q1 M).trans (hM₀ M hM_ge_M0).le
  -- Embed {StrictMono tstar : Fin (b*K) → Fin M} into Box := Fin b → Fin K → Fin M
  let Ψ : (Fin (b * K) → Fin M) → (Fin b → Fin K → Fin M) :=
    fun tstar s r => ⟨gapTuple tstar ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩, gapTuple_lt tstar _⟩
  let Pbox : (Fin b → Fin K → Fin M) → ℝ := fun G => ∏ s : Fin b, p1 M (G s)
  let Qbox : (Fin b → Fin K → Fin M) → ℝ := fun G => ∏ s : Fin b, q1 M (G s)
  have hPbox_pos : ∀ G, 0 < Pbox G := fun G => Finset.prod_pos fun s _ => hp1_pos M (G s)
  have hQbox_pos : ∀ G, 0 < Qbox G := fun G => Finset.prod_pos fun s _ => hq1_pos M (G s)
  let smSet : Finset (Fin (b * K) → Fin M) := Finset.univ.filter StrictMono
  have hΨ_inj : Set.InjOn Ψ ↑smSet := by
    intro t1 ht1 t2 ht2 heq
    have h1 : StrictMono t1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).2
    have h2 : StrictMono t2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).2
    refine gapTuple_injOn_strictMono h1 h2 ?_
    ext j
    let sr := finProdFinEquiv.symm j
    have hsr : finProdFinEquiv sr = j := finProdFinEquiv.apply_symm_apply j
    have hj_val : sr.1.1 * K + sr.2.1 = j.1 := by
      have hv := congrArg Fin.val hsr
      simp [finProdFinEquiv] at hv
      linarith
    have hcongr := congrArg Fin.val (congrFun (congrFun heq sr.1) sr.2)
    dsimp only [Ψ] at hcongr
    have hidx : (⟨sr.1.1 * K + sr.2.1, by nlinarith [sr.1.2, sr.2.2]⟩ : Fin (b * K)) = j :=
      Fin.ext hj_val
    simpa only [hidx] using hcongr
  have hP_match : ∀ tstar : Fin (b * K) → Fin M, geomGapProd a tstar = Pbox (Ψ tstar) := by
    intro tstar
    dsimp only [geomGapProd, Pbox, p1, Ψ]
    rw [← Fintype.prod_equiv finProdFinEquiv
      (fun sr => a * ρ ^ gapTuple tstar (finProdFinEquiv sr))
      (fun j => a * ρ ^ gapTuple tstar j) (fun _ => rfl),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun r _ => ?_
    congr 2
    exact congrArg (gapTuple tstar) (Fin.ext (by simp [finProdFinEquiv]; ring))
  have hQ_match : ∀ tstar : Fin (b * K) → Fin M, blockMixGapProd a θ K b tstar = Qbox (Ψ tstar) := by
    intro tstar
    dsimp only [blockMixGapProd, Qbox, q1, Ψ]
    have h1ap : 1 - ap = ρ * Real.exp θ := by dsimp only [ap]; ring
    have h1am : 1 - am = ρ * Real.exp (-θ) := by dsimp only [am]; ring
    simp only [h1ap, h1am, ap, am, ρ]
  -- Rewrite LHS as sum over image Img = smSet.image Ψ
  set Img : Finset (Fin b → Fin K → Fin M) := smSet.image Ψ
  have hlhs_img :
      ∑ tstar : Fin (b * K) → Fin M, (if StrictMono tstar then
        geomGapProd a tstar * Real.log (geomGapProd a tstar / blockMixGapProd a θ K b tstar)
      else 0) =
      ∑ G ∈ Img, Pbox G * Real.log (Pbox G / Qbox G) := by
    rw [← Finset.sum_filter]
    have heq : ∀ tstar ∈ smSet,
        geomGapProd a tstar * Real.log (geomGapProd a tstar / blockMixGapProd a θ K b tstar) =
        Pbox (Ψ tstar) * Real.log (Pbox (Ψ tstar) / Qbox (Ψ tstar)) := by
      intro tstar _
      rw [hP_match tstar, hQ_match tstar]
    rw [Finset.sum_congr rfl heq,
      ← Finset.sum_image (f := fun G => Pbox G * Real.log (Pbox G / Qbox G)) hΨ_inj]
  rw [hlhs_img]
  -- Split full box = Img ∪ Imgᶜ; bound complement sum from below by -1
  have hsplit_box :
      ∑ G ∈ Img, Pbox G * Real.log (Pbox G / Qbox G) =
        (∑ G : Fin b → Fin K → Fin M, Pbox G * Real.log (Pbox G / Qbox G)) -
        ∑ G ∈ Imgᶜ, Pbox G * Real.log (Pbox G / Qbox G) := by
    have h := Finset.sum_add_sum_compl Img (fun G => Pbox G * Real.log (Pbox G / Qbox G))
    linarith
  have hQbox_sum_le1 : ∑ G : Fin b → Fin K → Fin M, Qbox G ≤ 1 := by
    dsimp only [Qbox]
    rw [← Fintype.prod_sum (fun (_ : Fin b) (g : Fin K → Fin M) => q1 M g)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hq1_le1 : ∑ g : Fin K → Fin M, q1 M g ≤ 1 := by
      rw [hq1_sum M]
      have hap0' : 0 < ap := hap0
      have hap1' : ap < 1 := hap1
      have ham0' : 0 < am := ham0
      have ham1' : am < 1 := ham1
      have h1 : (1 - (1 - ap) ^ M) ^ K ≤ 1 := pow_le_one₀
        (by
          have hp : (1 - ap) ^ M ≤ 1 := pow_le_one₀ (by linarith only [hap1']) (by linarith only [hap0'])
          linarith only [hp])
        (by
          have hp : 0 ≤ (1 - ap) ^ M := pow_nonneg (by linarith only [hap1']) M
          linarith only [hp])
      have h2 : (1 - (1 - am) ^ M) ^ K ≤ 1 := pow_le_one₀
        (by
          have hm : (1 - am) ^ M ≤ 1 := pow_le_one₀ (by linarith only [ham1']) (by linarith only [ham0'])
          linarith only [hm])
        (by
          have hm : 0 ≤ (1 - am) ^ M := pow_nonneg (by linarith only [ham1']) M
          linarith only [hm])
      linarith only [h1, h2]
    have hq1_nn : 0 ≤ ∑ g : Fin K → Fin M, q1 M g :=
      Finset.sum_nonneg fun g _ => (hq1_pos M g).le
    exact pow_le_one₀ hq1_nn hq1_le1
  have hcompl_ge : -1 ≤ ∑ G ∈ Imgᶜ, Pbox G * Real.log (Pbox G / Qbox G) := by
    have h1 : ∑ G ∈ Imgᶜ, (Pbox G - Qbox G) ≤ ∑ G ∈ Imgᶜ, Pbox G * Real.log (Pbox G / Qbox G) := by
      refine Finset.sum_le_sum fun G _ => ?_
      have hp := hPbox_pos G
      have hq := hQbox_pos G
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have hinv : Real.log (Pbox G / Qbox G) = -Real.log (Qbox G / Pbox G) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hsimp : Pbox G * (Qbox G / Pbox G - 1) = Qbox G - Pbox G := by
        rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
      linarith only [hmul, hsimp]
    have h2 : -∑ G : Fin b → Fin K → Fin M, Qbox G ≤ ∑ G ∈ Imgᶜ, (Pbox G - Qbox G) := by
      rw [Finset.sum_sub_distrib]
      have hP_nn : 0 ≤ ∑ G ∈ Imgᶜ, Pbox G := Finset.sum_nonneg fun G _ => (hPbox_pos G).le
      have hQ_le : ∑ G ∈ Imgᶜ, Qbox G ≤ ∑ G : Fin b → Fin K → Fin M, Qbox G :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun G _ _ => (hQbox_pos G).le
      linarith only [hP_nn, hQ_le]
    linarith only [h1, h2, hQbox_sum_le1]
  -- Factor full-box KL via Fintype.prod_sum: = b * (∑ p1)^(b - 1) * KL1 M
  set ZM := ∑ g : Fin K → Fin M, p1 M g
  have hZM_nn : 0 ≤ ZM := Finset.sum_nonneg fun g _ => (hp1_pos M g).le
  have hZM_le1 : ZM ≤ 1 := by
    dsimp only [ZM]; rw [hp1_sum M]
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith only [ha_lt1]
    have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith only [ha0]
    exact pow_le_one₀
      (by have : ρ ^ M ≤ 1 := pow_le_one₀ hρ0 hρ1; linarith only [this])
      (by have : 0 ≤ ρ ^ M := pow_nonneg hρ0 M; linarith only [this])
  have hfull_box : ∑ G : Fin b → Fin K → Fin M, Pbox G * Real.log (Pbox G / Qbox G) =
      (b : ℝ) * ZM ^ (b - 1) * KL1 M := by
    have hlog_prod : ∀ G : Fin b → Fin K → Fin M,
        Real.log (Pbox G / Qbox G) = ∑ s : Fin b, Real.log (p1 M (G s) / q1 M (G s)) := by
      intro G
      dsimp only [Pbox, Qbox]
      rw [← Finset.prod_div_distrib]
      exact Real.log_prod fun s _ => (div_pos (hp1_pos M (G s)) (hq1_pos M (G s))).ne'
    simp_rw [hlog_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ s : Fin b,
        ∑ G : Fin b → Fin K → Fin M, Pbox G * Real.log (p1 M (G s) / q1 M (G s)) =
        ZM ^ (b - 1) * KL1 M := by
      intro s
      let F : Fin b → (Fin K → Fin M) → ℝ := fun t g =>
        if t = s then p1 M g * Real.log (p1 M g / q1 M g) else p1 M g
      have hterm : ∀ G : Fin b → Fin K → Fin M,
          Pbox G * Real.log (p1 M (G s) / q1 M (G s)) = ∏ t : Fin b, F t (G t) := by
        intro G
        dsimp only [Pbox]
        rw [← Finset.mul_prod_erase Finset.univ (fun t => p1 M (G t)) (Finset.mem_univ s),
          ← Finset.mul_prod_erase Finset.univ (fun t => F t (G t)) (Finset.mem_univ s)]
        have herase : ∏ t ∈ Finset.univ.erase s, F t (G t) =
            ∏ t ∈ Finset.univ.erase s, p1 M (G t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have hne : t ≠ s := (Finset.mem_erase.mp ht).1
          simp only [F, hne, ↓reduceIte]
        rw [herase]
        simp only [F, ↓reduceIte]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum F,
        ← Finset.mul_prod_erase Finset.univ (fun t => ∑ g, F t g) (Finset.mem_univ s)]
      have herase : ∏ t ∈ Finset.univ.erase s, ∑ g : Fin K → Fin M, F t g = ZM ^ (b - 1) := by
        have hcongr : ∀ t ∈ Finset.univ.erase s, ∑ g : Fin K → Fin M, F t g = ZM := by
          intro t ht
          have hne : t ≠ s := (Finset.mem_erase.mp ht).1
          simp only [F, hne, ↓reduceIte]
          rfl
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]
      rw [herase]
      simp only [F, ↓reduceIte]
      change KL1 M * ZM ^ (b - 1) = ZM ^ (b - 1) * KL1 M
      ring
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Combine ZM^(b-1) * KL1 M ≤ pureDiscreteKLBound a θ K + ε (using 0 ≤ pureDiscreteKLBound + ε)
  have hZM_pow_le1 : ZM ^ (b - 1) ≤ 1 := pow_le_one₀ hZM_nn hZM_le1
  have hZM_pow_nn : 0 ≤ ZM ^ (b - 1) := pow_nonneg hZM_nn (b - 1)
  have hprod_le : ZM ^ (b - 1) * KL1 M ≤ pureDiscreteKLBound a θ K + ε := by
    by_cases hKL1_nn : 0 ≤ KL1 M
    · calc ZM ^ (b - 1) * KL1 M ≤ 1 * KL1 M := mul_le_mul_of_nonneg_right hZM_pow_le1 hKL1_nn
        _ ≤ pureDiscreteKLBound a θ K + ε := by linarith only [hKL1_ub]
    · have hle0 : ZM ^ (b - 1) * KL1 M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZM_pow_nn (by linarith only [hKL1_nn])
      linarith only [hle0, hKL_nonneg, hε]
  rw [hsplit_box, hfull_box]
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hmul : (b : ℝ) * (ZM ^ (b - 1) * KL1 M) ≤ (b : ℝ) * (pureDiscreteKLBound a θ K + ε) :=
    mul_le_mul_of_nonneg_left hprod_le hb0
  linarith only [hcompl_ge, hmul]

end ShannonInvestigations.CubicDeletionRate
