import ShannonInvestigations.Statements.SigmaDeltaParametricStatement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof: Exact Parametric Sharp Bound for Second-Order Sigma-Delta Quantization

Proves all four public propositions in
`ShannonInvestigations.Statements.SigmaDeltaParametricStatement`:
- `sigmaDelta_parametric_bounds_verified : SigmaDeltaParametricBoundsProp`
- `sigmaDelta_parametric_sharp_verified : SigmaDeltaParametricSharpProp`
- `sigmaDelta_phase_jump_verified : SigmaDeltaPhaseJumpProp`
- `sigmaDelta_unit_unbounded_verified : SigmaDeltaUnitUnboundedProp`

For any `0 < b < 1` with `h = 1 - b` and `D = ⌈2 / h⌉₊`, the inductive Lyapunov potential
`P(v) = ∑_{j=1}^{D-1} max(v - j h, 0)` satisfies:
1. `v + P(v) ≤ 2 + P(2) = sharpBound b` whenever `v ≤ 2`;
2. `v' + P(v') ≤ P(v)` whenever `v' ≤ v - h` and `v ≤ 2`.

Exact sharpness for every `0 < b ≤ 1` uses the universal 8-step setup prefix
`[4d, -5d, 0, 0, d, -d, d, 0]` (`d = b / 5`) reaching `(u_8, z_8) = (-2, -2)`, followed by
constant `b`.
-/

namespace ShannonInvestigations.SigmaDeltaParametric

open ShannonInvestigations.SigmaDeltaSharp

/-- Parametric future-climb potential `P_{h,D}(v) = ∑_{j=1}^{D-1} max(v - j h, 0)`. -/
noncomputable def potentialP (h : ℝ) (D : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 D, max (v - (j : ℝ) * h) 0

/-- Parametric Lyapunov invariant `|u| ≤ 2 ∧ |z| + P_{1-b, D(b)}(max(σ(z) u, 0)) ≤ B(b)`. -/
def InvariantP (b : ℝ) (st : State) : Prop :=
  |st.u| ≤ 2 ∧ |st.z| + potentialP (1 - b) (decaySteps b) (max (sigma st.z * st.u) 0) ≤ sharpBound b

private lemma decaySteps_ge_three {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    3 ≤ decaySteps b := by
  unfold decaySteps
  have hh0 : 0 < 1 - b := by linarith
  have h2 : (2 : ℝ) < 2 / (1 - b) := by
    rw [lt_div_iff₀ hh0]
    linarith
  have hlt : (2 : ℕ) < Nat.ceil (2 / (1 - b)) := by
    exact_mod_cast (lt_of_lt_of_le h2 (Nat.le_ceil _))
  omega

private lemma two_le_decaySteps_mul_h {b : ℝ} (hb1 : b < 1) :
    2 ≤ (decaySteps b : ℝ) * (1 - b) := by
  unfold decaySteps
  have hh0 : 0 < 1 - b := by linarith
  have hceil : 2 / (1 - b) ≤ (Nat.ceil (2 / (1 - b)) : ℝ) := Nat.le_ceil _
  exact (div_le_iff₀ hh0).mp hceil

private lemma decaySteps_sub_one_mul_h_lt_two {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ((decaySteps b - 1 : ℕ) : ℝ) * (1 - b) < 2 := by
  have hD3 : 3 ≤ decaySteps b := decaySteps_ge_three hb0 hb1
  have hDpos : 0 < decaySteps b := by omega
  have hh0 : 0 < 1 - b := by linarith
  have hlt : ((decaySteps b - 1 : ℕ) : ℝ) < 2 / (1 - b) := by
    unfold decaySteps
    have hsub : (Nat.ceil (2 / (1 - b)) - 1 : ℕ) < Nat.ceil (2 / (1 - b)) := by
      have : 0 < Nat.ceil (2 / (1 - b)) := hDpos
      omega
    exact (Nat.lt_ceil).mp hsub
  exact (lt_div_iff₀ hh0).mp hlt

private lemma potentialP_nonneg (h : ℝ) (D : ℕ) (v : ℝ) : 0 ≤ potentialP h D v := by
  unfold potentialP
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma potentialP_zero {h : ℝ} (hh : 0 ≤ h) (D : ℕ) : potentialP h D 0 = 0 := by
  unfold potentialP
  apply Finset.sum_eq_zero
  intro j _
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hmul : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg hj hh
  exact max_eq_right (by linarith)

private lemma potentialP_mono (h : ℝ) (D : ℕ) {v₁ v₂ : ℝ} (hle : v₁ ≤ v₂) :
    potentialP h D v₁ ≤ potentialP h D v₂ := by
  unfold potentialP
  apply Finset.sum_le_sum
  intro j _
  exact max_le_max_right 0 (by linarith)

private lemma two_add_potentialP_two {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    2 + potentialP (1 - b) (decaySteps b) 2 = sharpBound b := by
  have hD3 : 3 ≤ decaySteps b := decaySteps_ge_three hb0 hb1
  have hh0 : 0 < 1 - b := by linarith
  have hlast : ((decaySteps b - 1 : ℕ) : ℝ) * (1 - b) < 2 :=
    decaySteps_sub_one_mul_h_lt_two hb0 hb1
  unfold potentialP sharpBound
  have hIco : ∑ j ∈ Finset.Ico 1 (decaySteps b), max (2 - (j : ℝ) * (1 - b)) 0 =
      ∑ j ∈ Finset.Ico 1 (decaySteps b), (2 - (j : ℝ) * (1 - b)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < decaySteps b := (Finset.mem_Ico.mp hj).2
    have hjle : j ≤ decaySteps b - 1 := by omega
    have hjle' : (j : ℝ) ≤ ((decaySteps b - 1 : ℕ) : ℝ) := by exact_mod_cast hjle
    have hmul : (j : ℝ) * (1 - b) ≤ ((decaySteps b - 1 : ℕ) : ℝ) * (1 - b) :=
      mul_le_mul_of_nonneg_right hjle' (le_of_lt hh0)
    exact max_eq_left (by linarith)
  rw [hIco]
  have hsplit : Finset.range (decaySteps b) = insert 0 (Finset.Ico 1 (decaySteps b)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert]
  · simp
  · simp

private lemma v_add_potentialP_le_sharpBound {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {v : ℝ} (hv : v ≤ 2) :
    v + potentialP (1 - b) (decaySteps b) v ≤ sharpBound b := by
  have hm := potentialP_mono (1 - b) (decaySteps b) hv
  have h2 := two_add_potentialP_two hb0 hb1
  linarith

private lemma v_add_potentialP_le_potentialP {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {v v' : ℝ} (hv' : v' ≤ v - (1 - b)) (hv2 : v ≤ 2) :
    v' + potentialP (1 - b) (decaySteps b) v' ≤ potentialP (1 - b) (decaySteps b) v := by
  set h := 1 - b
  set D := decaySteps b
  have hD3 : 3 ≤ D := decaySteps_ge_three hb0 hb1
  have hDh : 2 ≤ (D : ℝ) * h := two_le_decaySteps_mul_h hb1
  unfold potentialP
  -- Split `Ico 1 D` on LHS as `Ico 1 (D - 1)` plus the last index `D - 1`
  have hsplitL : Finset.Ico 1 D = insert (D - 1) (Finset.Ico 1 (D - 1)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotL : D - 1 ∉ Finset.Ico 1 (D - 1) := by simp
  conv_lhs => rw [hsplitL, Finset.sum_insert hnotL]
  have hlast_zero : max (v' - ((D - 1 : ℕ) : ℝ) * h) 0 = 0 := by
    have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    rw [hcast]
    apply max_eq_right
    linarith
  rw [hlast_zero, zero_add]
  -- Split `Ico 1 D` on RHS as `1` plus `Ico 2 D`
  have hsplitR : Finset.Ico 1 D = insert 1 (Finset.Ico 2 D) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotR : 1 ∉ Finset.Ico 2 D := by simp
  conv_rhs => rw [hsplitR, Finset.sum_insert hnotR]
  have hfirst : v' ≤ max (v - (1 : ℕ) * h) 0 := by
    simp only [Nat.cast_one, one_mul]
    exact le_trans hv' (le_max_left _ _)
  -- Re-index `Ico 2 D` by `j ↦ j + 1` from `Ico 1 (D - 1)`
  have hshift : ∑ j ∈ Finset.Ico 1 (D - 1), max (v' - (j : ℝ) * h) 0 ≤
      ∑ j ∈ Finset.Ico 2 D, max (v - (j : ℝ) * h) 0 := by
    have hbij : ∑ j ∈ Finset.Ico 2 D, max (v - (j : ℝ) * h) 0 =
        ∑ j ∈ Finset.Ico 1 (D - 1), max (v - ((j + 1 : ℕ) : ℝ) * h) 0 := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico] at hk ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have : j - 1 + 1 = j := by omega
        rw [this]
    rw [hbij]
    apply Finset.sum_le_sum
    intro j _
    push_cast
    exact max_le_max_right 0 (by linarith)
  linarith

private lemma sharpBound_nonneg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 ≤ sharpBound b := by
  have h2 := two_add_potentialP_two hb0 hb1
  have hp := potentialP_nonneg (1 - b) (decaySteps b) 2
  linarith

theorem invariantP_init {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    InvariantP b ⟨0, 0⟩ := by
  unfold InvariantP sigma
  have hh : 0 ≤ 1 - b := by linarith
  simp [potentialP_zero hh, sharpBound_nonneg hb0 hb1]

/-- Core step preservation of the parametric Lyapunov invariant for any `0 < b < 1`. -/
theorem invariantP_step {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {st : State} {f : ℝ} (hinv : InvariantP b st) (hf : |f| ≤ b) :
    InvariantP b (step st f) := by
  rcases hinv with ⟨hu_abs, hpot⟩
  have hu_lo : -2 ≤ st.u := (abs_le.mp hu_abs).1
  have hu_hi : st.u ≤ 2 := (abs_le.mp hu_abs).2
  have hf_lo : -b ≤ f := (abs_le.mp hf).1
  have hf_hi : f ≤ b := (abs_le.mp hf).2
  have hh0 : 0 ≤ 1 - b := by linarith
  by_cases hz : 0 ≤ st.z
  · have hsig : sigma st.z = 1 := by simp [sigma, hz]
    have habs_z : |st.z| = st.z := abs_of_nonneg hz
    rw [hsig, one_mul, habs_z] at hpot
    by_cases hcond : st.u - f < -1
    · have hq : quantize st f = 1 := by simp only [quantize, hsig, one_mul, hcond, ↓reduceIte]
      have hu' : (step st f).u = st.u + 1 - f := by simp [step, hq]
      have hz' : (step st f).z = st.z + (st.u + 1 - f) := by simp [step, hq]
      have hu'_lo : -2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u < 0 := by linarith
      refine ⟨abs_le.mpr ⟨hu'_lo, by linarith⟩, ?_⟩
      by_cases hz'0 : 0 ≤ (step st f).z
      · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
        rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_right (le_of_lt hu'_hi), potentialP_zero hh0]
        have hp0 : 0 ≤ potentialP (1 - b) (decaySteps b) (max st.u 0) := potentialP_nonneg _ _ _
        linarith
      · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
        rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
        have hmu : max (-1 * (step st f).u) 0 = -(step st f).u := by
          rw [neg_one_mul]; exact max_eq_left (by linarith)
        rw [hmu]
        have hB := v_add_potentialP_le_sharpBound hb0 hb1 (v := -(step st f).u) (by linarith)
        linarith
    · have hq : quantize st f = -1 := by simp only [quantize, hsig, one_mul, hcond, ↓reduceIte]
      have hu' : (step st f).u = st.u - 1 - f := by simp [step, hq]; ring
      have hz' : (step st f).z = st.z + (st.u - 1 - f) := by simp [step, hq]; ring
      have hu'_lo : -2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u ≤ 2 := by linarith
      refine ⟨abs_le.mpr ⟨hu'_lo, hu'_hi⟩, ?_⟩
      by_cases hu'0 : (step st f).u ≤ 0
      · by_cases hz'0 : 0 ≤ (step st f).z
        · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
          rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_right hu'0, potentialP_zero hh0]
          have hp0 : 0 ≤ potentialP (1 - b) (decaySteps b) (max st.u 0) := potentialP_nonneg _ _ _
          linarith
        · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
          rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
          have hmu : max (-1 * (step st f).u) 0 = -(step st f).u := by
            rw [neg_one_mul]; exact max_eq_left (by linarith)
          rw [hmu]
          have hB := v_add_potentialP_le_sharpBound hb0 hb1 (v := -(step st f).u) (by linarith)
          linarith
      · have hu'_pos : 0 < (step st f).u := lt_of_not_ge hu'0
        have hz'_pos : 0 ≤ (step st f).z := by linarith
        have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'_pos]
        rw [hsig', one_mul, abs_of_nonneg hz'_pos, max_eq_left (le_of_lt hu'_pos)]
        have hmu : max st.u 0 = st.u := max_eq_left (by linarith)
        rw [hmu] at hpot
        have hstep := v_add_potentialP_le_potentialP hb0 hb1 (v := st.u) (v' := (step st f).u)
          (by linarith) hu_hi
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
      have hu'_hi : (step st f).u ≤ 2 := by linarith
      refine ⟨abs_le.mpr ⟨by linarith, hu'_hi⟩, ?_⟩
      by_cases hz'0 : 0 ≤ (step st f).z
      · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
        rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_left (le_of_lt hu'_lo)]
        have hB := v_add_potentialP_le_sharpBound hb0 hb1 (v := (step st f).u) hu'_hi
        linarith
      · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
        rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
        have hmu : max (-1 * (step st f).u) 0 = 0 := max_eq_right (by linarith)
        rw [hmu, potentialP_zero hh0]
        have hp0 : 0 ≤ potentialP (1 - b) (decaySteps b) (max (-1 * st.u) 0) :=
          potentialP_nonneg _ _ _
        linarith
    · have hq : quantize st f = 1 := by simp only [quantize, hsig, hcond, ↓reduceIte, neg_neg]
      have hu' : (step st f).u = st.u + 1 - f := by simp [step, hq]
      have hz' : (step st f).z = st.z + (st.u + 1 - f) := by simp [step, hq]
      have hu'_lo : -2 ≤ (step st f).u := by linarith
      have hu'_hi : (step st f).u ≤ 2 := by linarith
      refine ⟨abs_le.mpr ⟨hu'_lo, hu'_hi⟩, ?_⟩
      by_cases hu'0 : 0 ≤ (step st f).u
      · by_cases hz'0 : 0 ≤ (step st f).z
        · have hsig' : sigma (step st f).z = 1 := by simp [sigma, hz'0]
          rw [hsig', one_mul, abs_of_nonneg hz'0, max_eq_left hu'0]
          have hB := v_add_potentialP_le_sharpBound hb0 hb1 (v := (step st f).u) hu'_hi
          linarith
        · have hsig' : sigma (step st f).z = -1 := by simp [sigma, hz'0]
          rw [hsig', abs_of_neg (lt_of_not_ge hz'0)]
          have hmu : max (-1 * (step st f).u) 0 = 0 := max_eq_right (by linarith)
          rw [hmu, potentialP_zero hh0]
          have hp0 : 0 ≤ potentialP (1 - b) (decaySteps b) (max (-1 * st.u) 0) :=
            potentialP_nonneg _ _ _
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
        have hstep := v_add_potentialP_le_potentialP hb0 hb1
          (v := -st.u) (v' := -(step st f).u) (by linarith) (by linarith)
        linarith

/-- Universal parametric bounds `|u k| ≤ 2` and `|z k| ≤ sharpBound b` for every `0 < b < 1`. -/
theorem sigmaDelta_parametric_bounds_verified : SigmaDeltaParametricBoundsProp := by
  intro b hb0 hb1 f hf k
  have hinv : InvariantP b (run f k) := by
    induction k with
    | zero => exact invariantP_init hb0 hb1
    | succ k ih => exact invariantP_step hb0 hb1 ih (hf k)
  refine ⟨hinv.1, ?_⟩
  have hp := potentialP_nonneg (1 - b) (decaySteps b) (max (sigma (run f k).z * (run f k).u) 0)
  linarith [hinv.2]

/-- Universal extremal input sequence valid for every `0 < b ≤ 1`:
`[4d, -5d, 0, 0, d, -d, d, 0]` (`d = b / 5`) followed by constant `b`. -/
noncomputable def extremalInput (b : ℝ) : ℕ → ℝ
  | 0 => 4 * (b / 5)
  | 1 => -5 * (b / 5)
  | 2 => 0
  | 3 => 0
  | 4 => b / 5
  | 5 => -(b / 5)
  | 6 => b / 5
  | 7 => 0
  | _ + 8 => b

private lemma extremalInput_ge_eight (b : ℝ) (m : ℕ) : extremalInput b (8 + m) = b := by
  have : 8 + m = m + 8 := by omega
  rw [this]
  rfl

private lemma extremalInput_bounded {b : ℝ} (hb0 : 0 < b) (k : ℕ) :
    |extremalInput b k| ≤ b := by
  match k with
  | 0 => rw [extremalInput, abs_of_nonneg (by linarith)]; linarith
  | 1 => rw [extremalInput, abs_of_nonpos (by linarith)]; linarith
  | 2 => simp [extremalInput, le_of_lt hb0]
  | 3 => simp [extremalInput, le_of_lt hb0]
  | 4 => rw [extremalInput, abs_of_nonneg (by linarith)]; linarith
  | 5 => rw [extremalInput, abs_of_nonpos (by linarith)]; linarith
  | 6 => rw [extremalInput, abs_of_nonneg (by linarith)]; linarith
  | 7 => simp [extremalInput, le_of_lt hb0]
  | n + 8 =>
    change |b| ≤ b
    rw [abs_of_nonneg (le_of_lt hb0)]

private lemma extremal_step_eight {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    run (extremalInput b) 8 = ⟨-2, -2⟩ := by
  set d := b / 5 with hd_def
  have hd0 : 0 < d := by rw [hd_def]; linarith
  have hd1 : d ≤ 1 / 5 := by rw [hd_def]; linarith
  have h1 : run (extremalInput b) 1 = ⟨-1 - 4 * d, -1 - 4 * d⟩ := by
    simp only [run, step, quantize, sigma, extremalInput]
    have hc : ¬(1 : ℝ) * (0 - 4 * (b / 5)) < -1 := by linarith
    simp only [le_refl, ↓reduceIte, hc]
    congr 1 <;> rw [hd_def] <;> ring
  have h2 : run (extremalInput b) 2 = ⟨d, -1 - 3 * d⟩ := by
    change step (run (extremalInput b) 1) (extremalInput b 1) = _
    rw [h1]
    simp only [step, quantize, sigma, extremalInput]
    have hz : ¬(0 : ℝ) ≤ -1 - 4 * d := by linarith
    have hc : ¬(-1 : ℝ) * (-1 - 4 * d - -5 * (b / 5)) < -1 := by rw [hd_def]; linarith
    simp only [hz, ↓reduceIte, hc, neg_neg]
    congr 1 <;> rw [hd_def] <;> ring
  have h3 : run (extremalInput b) 3 = ⟨1 + d, -2 * d⟩ := by
    change step (run (extremalInput b) 2) (extremalInput b 2) = _
    rw [h2]
    simp only [step, quantize, sigma, extremalInput]
    have hz : ¬(0 : ℝ) ≤ -1 - 3 * d := by linarith
    have hc : ¬(-1 : ℝ) * (d - 0) < -1 := by linarith
    simp only [hz, ↓reduceIte, hc, neg_neg]
    congr 1 <;> ring
  have h4 : run (extremalInput b) 4 = ⟨d, -d⟩ := by
    change step (run (extremalInput b) 3) (extremalInput b 3) = _
    rw [h3]
    simp only [step, quantize, sigma, extremalInput]
    have hz : ¬(0 : ℝ) ≤ -2 * d := by linarith
    have hc : (-1 : ℝ) * (1 + d - 0) < -1 := by linarith
    simp only [hz, ↓reduceIte, hc]
    congr 1 <;> ring
  have h5 : run (extremalInput b) 5 = ⟨1, 1 - d⟩ := by
    change step (run (extremalInput b) 4) (extremalInput b 4) = _
    rw [h4]
    simp only [step, quantize, sigma, extremalInput]
    have hz : ¬(0 : ℝ) ≤ -d := by linarith
    have hc : ¬(-1 : ℝ) * (d - b / 5) < -1 := by rw [hd_def]; linarith
    simp only [hz, ↓reduceIte, hc, neg_neg]
    congr 1 <;> rw [hd_def] <;> ring
  have h6 : run (extremalInput b) 6 = ⟨d, 1⟩ := by
    change step (run (extremalInput b) 5) (extremalInput b 5) = _
    rw [h5]
    simp only [step, quantize, sigma, extremalInput]
    have hz : (0 : ℝ) ≤ 1 - d := by linarith
    have hc : ¬(1 : ℝ) * (1 - -(b / 5)) < -1 := by linarith
    simp only [hz, ↓reduceIte, hc]
    congr 1 <;> rw [hd_def] <;> ring
  have h7 : run (extremalInput b) 7 = ⟨-1, 0⟩ := by
    change step (run (extremalInput b) 6) (extremalInput b 6) = _
    rw [h6]
    simp only [step, quantize, sigma, extremalInput]
    have hz : (0 : ℝ) ≤ 1 := by norm_num
    have hc : ¬(1 : ℝ) * (d - b / 5) < -1 := by rw [hd_def]; linarith
    simp only [hz, ↓reduceIte, hc]
    congr 1 <;> rw [hd_def] <;> ring
  change step (run (extremalInput b) 7) (extremalInput b 7) = _
  rw [h7]
  simp only [step, quantize, sigma, extremalInput]
  have hz : (0 : ℝ) ≤ 0 := le_refl 0
  have hc : ¬(1 : ℝ) * (-1 - 0) < -1 := by norm_num
  simp only [hz, ↓reduceIte, hc]
  congr 1 <;> norm_num

private lemma extremal_tail {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (m : ℕ)
    (hm : m ≤ decaySteps b - 1) :
    run (extremalInput b) (8 + m) =
      ⟨-(2 - (m : ℝ) * (1 - b)), -(∑ j ∈ Finset.range (m + 1), (2 - (j : ℝ) * (1 - b)))⟩ := by
  have hD3 : 3 ≤ decaySteps b := decaySteps_ge_three hb0 hb1
  have hh0 : 0 < 1 - b := by linarith
  have hlast : ((decaySteps b - 1 : ℕ) : ℝ) * (1 - b) < 2 :=
    decaySteps_sub_one_mul_h_lt_two hb0 hb1
  induction m with
  | zero =>
    have h8 := extremal_step_eight hb0 (le_of_lt hb1)
    simp [h8]
  | succ m ih =>
    have hm_le : m ≤ decaySteps b - 1 := by omega
    have hprev := ih hm_le
    have hrun : run (extremalInput b) (8 + (m + 1)) =
        step (run (extremalInput b) (8 + m)) (extremalInput b (8 + m)) := rfl
    rw [hrun, hprev, extremalInput_ge_eight]
    -- Every summand in `range (m + 1)` is strictly positive, so `z < 0`
    have hsum_pos : 0 < ∑ j ∈ Finset.range (m + 1), (2 - (j : ℝ) * (1 - b)) := by
      have h0mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
      have hnonneg : ∀ j ∈ Finset.range (m + 1), 0 ≤ 2 - (j : ℝ) * (1 - b) := by
        intro j hj
        have hjlt : j ≤ decaySteps b - 1 := by
          have := Finset.mem_range.mp hj
          omega
        have hjr : (j : ℝ) ≤ ((decaySteps b - 1 : ℕ) : ℝ) := by exact_mod_cast hjlt
        have hmul := mul_le_mul_of_nonneg_right hjr (le_of_lt hh0)
        linarith
      have h0pos : (0 : ℝ) < 2 - ((0 : ℕ) : ℝ) * (1 - b) := by norm_num
      exact Finset.sum_pos' hnonneg ⟨0, h0mem, h0pos⟩
    have hm_r : (m : ℝ) ≤ ((decaySteps b - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
    have hterm_pos : 0 < 2 - (m : ℝ) * (1 - b) := by
      have hmul := mul_le_mul_of_nonneg_right hm_r (le_of_lt hh0)
      linarith
    simp only [step, quantize, sigma]
    have hz : ¬(0 : ℝ) ≤ -(∑ j ∈ Finset.range (m + 1), (2 - (j : ℝ) * (1 - b))) := by linarith
    have hc : ¬(-1 : ℝ) * (-(2 - (m : ℝ) * (1 - b)) - b) < -1 := by linarith
    simp only [hz, ↓reduceIte, hc, neg_neg]
    congr 1
    · push_cast; ring
    · rw [Finset.sum_range_succ (n := m + 1)]
      push_cast; ring

/-- Exact sharpness for every `0 < b < 1`: both `|u_8| = 2` and `z_{7 + D(b)} = -B(b)` are attained. -/
theorem sigmaDelta_parametric_sharp_verified : SigmaDeltaParametricSharpProp := by
  intro b hb0 hb1
  refine ⟨extremalInput b, extremalInput_bounded hb0, ?_, ?_⟩
  · rw [extremal_step_eight hb0 (le_of_lt hb1)]
    norm_num
  · have hD3 : 3 ≤ decaySteps b := decaySteps_ge_three hb0 hb1
    have hidx : 7 + decaySteps b = 8 + (decaySteps b - 1) := by omega
    rw [hidx, extremal_tail hb0 hb1 (decaySteps b - 1) (le_refl _)]
    have hsucc : decaySteps b - 1 + 1 = decaySteps b := by omega
    simp [sharpBound, hsucc]

private lemma zero_run_mod_four (k : ℕ) :
    run (fun _ => 0) k =
      match k % 4 with
      | 0 => ⟨0, 0⟩
      | 1 => ⟨-1, -1⟩
      | 2 => ⟨0, -1⟩
      | _ => ⟨1, 0⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have hstep : run (fun _ => 0) (k + 1) = step (run (fun _ => 0) k) 0 := rfl
    rw [hstep, ih]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      rw [h, h1]; simp [step, quantize, sigma]
    · have h1 : (k + 1) % 4 = 2 := by omega
      rw [h, h1]; simp [step, quantize, sigma]; norm_num
    · have h1 : (k + 1) % 4 = 3 := by omega
      rw [h, h1]; simp [step, quantize, sigma]; norm_num
    · have h1 : (k + 1) % 4 = 0 := by omega
      rw [h, h1]; simp [step, quantize, sigma]; norm_num

/-- Exact jump discontinuity at `b = 0`: `max |z_k| = 1` at `b = 0`, while `B(b) > 3` for all `b > 0`. -/
theorem sigmaDelta_phase_jump_verified : SigmaDeltaPhaseJumpProp := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [zero_run_mod_four k]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h] <;> norm_num
  · rw [zero_run_mod_four 1]
    norm_num
  · intro b hb0 hb1
    have hD3 : 3 ≤ decaySteps b := decaySteps_ge_three hb0 hb1
    have hh0 : 0 < 1 - b := by linarith
    have hlast : ((decaySteps b - 1 : ℕ) : ℝ) * (1 - b) < 2 :=
      decaySteps_sub_one_mul_h_lt_two hb0 hb1
    unfold sharpBound
    have hsub : Finset.range 3 ⊆ Finset.range (decaySteps b) := Finset.range_mono hD3
    have hnonneg : ∀ j ∈ Finset.range (decaySteps b), 0 ≤ 2 - (j : ℝ) * (1 - b) := by
      intro j hj
      have hjle : j ≤ decaySteps b - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hjr : (j : ℝ) ≤ ((decaySteps b - 1 : ℕ) : ℝ) := by exact_mod_cast hjle
      have hmul := mul_le_mul_of_nonneg_right hjr (le_of_lt hh0)
      linarith
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnonneg j hj
    have h3 : ∑ j ∈ Finset.range 3, (2 - (j : ℝ) * (1 - b)) = 3 + 3 * b := by
      simp [Finset.sum_range_succ]
      ring
    linarith

private lemma unit_tail (m : ℕ) :
    run (extremalInput 1) (8 + m) = ⟨-2, -2 * ((m : ℝ) + 1)⟩ := by
  induction m with
  | zero =>
    have h8 := extremal_step_eight (by norm_num : (0 : ℝ) < 1) (le_refl 1)
    simpa using h8
  | succ m ih =>
    have hrun : run (extremalInput 1) (8 + (m + 1)) =
        step (run (extremalInput 1) (8 + m)) (extremalInput 1 (8 + m)) := rfl
    rw [hrun, ih, extremalInput_ge_eight]
    simp only [step, quantize, sigma]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hz : ¬(0 : ℝ) ≤ -2 * ((m : ℝ) + 1) := by linarith
    have hc : ¬(-1 : ℝ) * (-2 - 1) < -1 := by norm_num
    simp only [hz, ↓reduceIte, hc, neg_neg]
    congr 1
    · norm_num
    · push_cast; ring

/-- Breakdown at `b = 1`: `extremalInput 1` stays at `u = -2` forever, driving `z → -∞`. -/
theorem sigmaDelta_unit_unbounded_verified : SigmaDeltaUnitUnboundedProp := by
  refine ⟨extremalInput 1, extremalInput_bounded (by norm_num), ?_⟩
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 0)
  refine ⟨8 + m, ?_⟩
  rw [unit_tail m]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hM : M < (m : ℝ) := lt_of_le_of_lt (le_max_left M 0) hm
  rw [abs_of_neg (by linarith)]
  linarith

end ShannonInvestigations.SigmaDeltaParametric
