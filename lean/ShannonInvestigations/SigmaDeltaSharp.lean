import ShannonInvestigations.Statements.SigmaDeltaSharpStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof: Sharp Invariants for Second-Order Sigma-Delta Sign Quantization

Proves all three public propositions from
`ShannonInvestigations.Statements.SigmaDeltaSharpStatement`:
- `quantize_mem_pm_one : QuantizeBinaryProp`
- `sigmaDelta_invariants : SigmaDeltaBoundsProp`
- `sigmaDelta_sharp_five_exists : SigmaDeltaSharpFiveProp`

The key invariant is the piecewise-linear Lyapunov function
`V(u, z) = |z| + P(max(σ(z) u, 0)) ≤ 5`, where
`P(v) = (v - 1/2)_+ + (v - 1)_+ + (v - 3/2)_+` accounts for the worst-case future climb of `|z|`
while `u` decays toward zero.
-/

namespace ShannonInvestigations.SigmaDeltaSharp

/-- Piecewise-linear future-climb potential `P(v) = (v - 1/2)_+ + (v - 1)_+ + (v - 3/2)_+`. -/
noncomputable def potential (v : ℝ) : ℝ :=
  max (v - 1 / 2) 0 + max (v - 1) 0 + max (v - 3 / 2) 0

/-- Inductive Lyapunov invariant: `|u| ≤ 2` and `|z| + P(max(σ(z) u, 0)) ≤ 5`. -/
def Invariant (st : State) : Prop :=
  |st.u| ≤ 2 ∧ |st.z| + potential (max (sigma st.z * st.u) 0) ≤ 5

private lemma potential_nonneg (v : ℝ) : 0 ≤ potential v := by
  unfold potential
  have h1 : (0 : ℝ) ≤ max (v - 1 / 2) 0 := le_max_right _ _
  have h2 : (0 : ℝ) ≤ max (v - 1) 0 := le_max_right _ _
  have h3 : (0 : ℝ) ≤ max (v - 3 / 2) 0 := le_max_right _ _
  linarith

private lemma potential_zero : potential 0 = 0 := by
  unfold potential
  norm_num

private lemma v_add_potential_le_five {v : ℝ} (hv : v ≤ 2) : v + potential v ≤ 5 := by
  unfold potential
  have h1 : max (v - 1 / 2) 0 ≤ 3 / 2 := max_le (by linarith) (by norm_num)
  have h2 : max (v - 1) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have h3 : max (v - 3 / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
  linarith

private lemma v_add_potential_le_potential {v v' : ℝ} (hv' : v' ≤ v - 1 / 2)
    (hv2 : v ≤ 2) : v' + potential v' ≤ potential v := by
  unfold potential
  have h0 : v' ≤ max (v - 1 / 2) 0 := le_trans hv' (le_max_left _ _)
  have h1 : max (v' - 1 / 2) 0 ≤ max (v - 1) 0 :=
    max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
  have h2 : max (v' - 1) 0 ≤ max (v - 3 / 2) 0 :=
    max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
  have h3 : max (v' - 3 / 2) 0 = 0 := max_eq_right (by linarith)
  linarith

theorem quantize_mem_pm_one (st : State) (f : ℝ) :
    quantize st f = 1 ∨ quantize st f = -1 := by
  unfold quantize sigma
  by_cases hz : 0 ≤ st.z
  · simp only [hz, ↓reduceIte]
    by_cases hc : (1 : ℝ) * (st.u - f) < -1
    · left; simp only [hc, ↓reduceIte]
    · right; simp only [hc, ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    by_cases hc : (-1 : ℝ) * (st.u - f) < -1
    · right; simp only [hc, ↓reduceIte]
    · left; simp only [hc, ↓reduceIte, neg_neg]

theorem invariant_init : Invariant ⟨0, 0⟩ := by
  unfold Invariant sigma
  simp [potential_zero]

/-- Core step preservation of the Lyapunov invariant `|u| ≤ 2 ∧ |z| + P(max(σ(z) u, 0)) ≤ 5`. -/
theorem invariant_step {st : State} {f : ℝ} (hinv : Invariant st) (hf : |f| ≤ 1 / 2) :
    Invariant (step st f) := by
  rcases hinv with ⟨hu_abs, hpot⟩
  have hu_lo : -2 ≤ st.u := (abs_le.mp hu_abs).1
  have hu_hi : st.u ≤ 2 := (abs_le.mp hu_abs).2
  have hf_lo : -(1 / 2) ≤ f := (abs_le.mp hf).1
  have hf_hi : f ≤ 1 / 2 := (abs_le.mp hf).2
  by_cases hz : 0 ≤ st.z
  · have hsig : sigma st.z = 1 := by simp [sigma, hz]
    have habs_z : |st.z| = st.z := abs_of_nonneg hz
    rw [hsig, one_mul, habs_z] at hpot
    by_cases hcond : st.u - f < -1
    · have hq : quantize st f = 1 := by simp only [quantize, hsig, one_mul, hcond, ↓reduceIte]
      have hu' : (step st f).u = st.u + 1 - f := by simp [step, hq]
      have hz' : (step st f).z = st.z + (st.u + 1 - f) := by simp [step, hq]
      have hu'_lo : -3 / 2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u < 0 := by linarith
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      by_cases hz'0 : 0 ≤ (step st f).z
      · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
        rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_right (le_of_lt hu'_hi), potential_zero]
        have hp0 : 0 ≤ potential (max st.u 0) := potential_nonneg _
        linarith
      · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
        rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
        have hmu : max (-1 * (step st f).u) 0 = -(step st f).u := by
          rw [neg_one_mul]; exact max_eq_left (by linarith)
        rw [hmu]
        have h5 : -(step st f).u + potential (-(step st f).u) ≤ 5 :=
          v_add_potential_le_five (by linarith)
        linarith
    · have hq : quantize st f = -1 := by simp only [quantize, hsig, one_mul, hcond, ↓reduceIte]
      have hu' : (step st f).u = st.u - 1 - f := by simp [step, hq]; ring
      have hz' : (step st f).z = st.z + (st.u - 1 - f) := by simp [step, hq]; ring
      have hu'_lo : -2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u ≤ 3 / 2 := by linarith
      refine ⟨abs_le.mpr ⟨hu'_lo, by linarith⟩, ?_⟩
      by_cases hu'0 : (step st f).u ≤ 0
      · by_cases hz'0 : 0 ≤ (step st f).z
        · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
          rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_right hu'0, potential_zero]
          have hp0 : 0 ≤ potential (max st.u 0) := potential_nonneg _
          linarith
        · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
          rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
          have hmu : max (-1 * (step st f).u) 0 = -(step st f).u := by
            rw [neg_one_mul]; exact max_eq_left (by linarith)
          rw [hmu]
          have h5 : -(step st f).u + potential (-(step st f).u) ≤ 5 :=
            v_add_potential_le_five (by linarith)
          linarith
      · have hu'_pos : 0 < (step st f).u := lt_of_not_ge hu'0
        have hz'_pos : 0 ≤ (step st f).z := by linarith
        have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'_pos]
        rw [hsig', one_mul, abs_of_nonneg hz'_pos, max_eq_left (le_of_lt hu'_pos)]
        have hmu : max st.u 0 = st.u := max_eq_left (by linarith)
        rw [hmu] at hpot
        have hstep := v_add_potential_le_potential (v := st.u) (v' := (step st f).u) (by linarith) hu_hi
        linarith
  · have hz_neg : st.z < 0 := lt_of_not_ge hz
    have hsig : sigma st.z = -1 := by simp [sigma, hz]
    have habs_z : |st.z| = -st.z := abs_of_neg hz_neg
    rw [hsig, habs_z] at hpot
    by_cases hcond : (-1 : ℝ) * (st.u - f) < -1
    · have hq : quantize st f = -1 := by simp only [quantize, hsig, hcond, ↓reduceIte]
      have hu' : (step st f).u = st.u - 1 - f := by simp [step, hq]; ring
      have hz' : (step st f).z = st.z + (st.u - 1 - f) := by simp [step, hq]; ring
      have hu'_lo : 0 < (step st f).u := by linarith
      have hu'_hi : (step st f).u ≤ 3 / 2 := by linarith
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      by_cases hz'0 : 0 ≤ (step st f).z
      · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
        rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_left (le_of_lt hu'_lo)]
        have h5 : (step st f).u + potential (step st f).u ≤ 5 :=
          v_add_potential_le_five (by linarith)
        linarith
      · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
        rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
        have hmu : max (-1 * (step st f).u) 0 = 0 := max_eq_right (by linarith)
        rw [hmu, potential_zero]
        have hp0 : 0 ≤ potential (max (-1 * st.u) 0) := potential_nonneg _
        linarith
    · have hq : quantize st f = 1 := by simp only [quantize, hsig, hcond, ↓reduceIte, neg_neg]
      have hu' : (step st f).u = st.u + 1 - f := by simp [step, hq]
      have hz' : (step st f).z = st.z + (st.u + 1 - f) := by simp [step, hq]
      have hu'_lo : -3 / 2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u ≤ 2 := by linarith
      refine ⟨abs_le.mpr ⟨by linarith, hu'_hi⟩, ?_⟩
      by_cases hu'0 : 0 ≤ (step st f).u
      · by_cases hz'0 : 0 ≤ (step st f).z
        · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
          rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_left hu'0]
          have h5 : (step st f).u + potential (step st f).u ≤ 5 :=
            v_add_potential_le_five hu'_hi
          linarith
        · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
          rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
          have hmu : max (-1 * (step st f).u) 0 = 0 := max_eq_right (by linarith)
          rw [hmu, potential_zero]
          have hp0 : 0 ≤ potential (max (-1 * st.u) 0) := potential_nonneg _
          linarith
      · have hu'_neg : (step st f).u < 0 := lt_of_not_ge hu'0
        have hz'_neg : (step st f).z < 0 := by linarith
        have hsig' : sigma (step st f).z = -1 := by simp [sigma, not_le.mpr hz'_neg]
        rw [hsig', abs_of_neg hz'_neg]
        have hmu' : max (-1 * (step st f).u) 0 = -(step st f).u := by
          rw [neg_one_mul]; exact max_eq_left (by linarith)
        have hmu : max (-1 * st.u) 0 = -st.u := by
          rw [neg_one_mul]; exact max_eq_left (by linarith)
        rw [hmu']
        rw [hmu] at hpot
        have hstep := v_add_potential_le_potential (v := -st.u) (v' := -(step st f).u)
          (by linarith) (by linarith)
        linarith

/-- Every run with `|f k| ≤ 1/2` satisfies the Lyapunov invariant at every step. -/
theorem run_invariant (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1 / 2) (k : ℕ) :
    Invariant (run f k) := by
  induction k with
  | zero => exact invariant_init
  | succ k ih => exact invariant_step ih (hf k)

/-- **Main Theorem:** For every real sequence `(f k)` with `|f k| ≤ 1/2`, the second-order
sigma-delta quantizer obeys `|u k| ≤ 2` and the sharp bound `|z k| ≤ 5` for all `k : ℕ`. -/
theorem sigmaDelta_invariants (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1 / 2) (k : ℕ) :
    |(run f k).u| ≤ 2 ∧ |(run f k).z| ≤ 5 := by
  have h := run_invariant f hf k
  refine ⟨h.1, ?_⟩
  have hp := potential_nonneg (max (sigma (run f k).z * (run f k).u) 0)
  linarith [h.2]

/-- Explicit 7-step worst-case input sequence `[-1/2, -1/2, 1/2, 1/2, 1/2, 1/2, 1/2]` attaining `z 7 = -5`. -/
noncomputable def worstInput : ℕ → ℝ
  | 0 => -1 / 2
  | 1 => -1 / 2
  | _ => 1 / 2

theorem worstInput_bounded (k : ℕ) : |worstInput k| ≤ 1 / 2 := by
  cases k with
  | zero => norm_num [worstInput]
  | succ k =>
    cases k with
    | zero => norm_num [worstInput]
    | succ k => norm_num [worstInput]

/-- **Sharpness Theorem:** The bound `|z k| ≤ 5` is exact: `worstInput` attains `z 7 = -5`. -/
theorem sigmaDelta_sharp_five :
    (run worstInput 7).u = -1 / 2 ∧ (run worstInput 7).z = -5 := by
  have h7 : run worstInput 7 = ⟨-1 / 2, -5⟩ := by
    simp only [run, step, quantize, sigma, worstInput]
    norm_num
  simp [h7]

/-- Public-statement witness for `QuantizeBinaryProp`. -/
theorem quantize_binary_verified : QuantizeBinaryProp :=
  fun st f => quantize_mem_pm_one st f

/-- Public-statement witness for `SigmaDeltaBoundsProp`. -/
theorem sigmaDelta_bounds_verified : SigmaDeltaBoundsProp :=
  fun f hf k => sigmaDelta_invariants f hf k

/-- Public-statement witness for `SigmaDeltaSharpFiveProp`. -/
theorem sigmaDelta_sharp_five_verified : SigmaDeltaSharpFiveProp :=
  ⟨worstInput, worstInput_bounded, sigmaDelta_sharp_five⟩

end ShannonInvestigations.SigmaDeltaSharp
