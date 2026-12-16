import Mathlib.Basic.Real.Basic

/-!
# Public Statement: Sharp Invariants for Second-Order Sigma-Delta Sign Quantization

This standalone specification file contains **no proof internals**. It defines the deterministic
second-order sigma-delta quantizer taking any real sequence `f : ℕ → ℝ` with `|f k| ≤ 1/2` to
binary signs `w_k ∈ {-1, 1}` and states the three public propositions verified by
`ShannonInvestigations.SigmaDeltaSharp`:

1. `QuantizeBinaryProp`: every output `quantize st f` lies in `{-1, 1}`.
2. `SigmaDeltaBoundsProp`: for every bounded input (`|f k| ≤ 1/2`), the first and second
   cumulative error sums satisfy `|u k| ≤ 2` and `|z k| ≤ 5` for all `k : ℕ`.
3. `SigmaDeltaSharpFiveProp`: the bound `5` is exact — there exists a bounded input sequence
   reaching `|z 7| = 5` (specifically `u 7 = -1/2` and `z 7 = -5`).
-/

namespace ShannonInvestigations.SigmaDeltaSharp

/-- State of the second-order sigma-delta quantizer: first sum `u` and second sum `z`. -/
structure State where
  u : ℝ
  z : ℝ

/-- Sign selector `σ(z) = +1` if `z ≥ 0`, else `-1`. -/
noncomputable def sigma (z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else -1

/-- Binary sign output `w ∈ {-1, 1}` chosen at state `st` for input `f`. -/
noncomputable def quantize (st : State) (f : ℝ) : ℝ :=
  if sigma st.z * (st.u - f) < -1 then sigma st.z else -sigma st.z

/-- Single step of the second-order sigma-delta quantizer. -/
noncomputable def step (st : State) (f : ℝ) : State :=
  let u' := st.u + quantize st f - f
  ⟨u', st.z + u'⟩

/-- Multi-step execution starting from `(0, 0)`. -/
noncomputable def run (f : ℕ → ℝ) : ℕ → State
  | 0 => ⟨0, 0⟩
  | k + 1 => step (run f k) (f k)

/-- Every quantizer output is a binary sign in `{-1, 1}`. -/
def QuantizeBinaryProp : Prop :=
  ∀ (st : State) (f : ℝ), quantize st f = 1 ∨ quantize st f = -1

/-- Universal sharp bounds `|u k| ≤ 2` and `|z k| ≤ 5` for all bounded inputs `|f k| ≤ 1/2`. -/
def SigmaDeltaBoundsProp : Prop :=
  ∀ (f : ℕ → ℝ), (∀ k, |f k| ≤ 1 / 2) → ∀ k, |(run f k).u| ≤ 2 ∧ |(run f k).z| ≤ 5

/-- Exact sharpness: some bounded input sequence attains `u 7 = -1/2` and `z 7 = -5`. -/
def SigmaDeltaSharpFiveProp : Prop :=
  ∃ f : ℕ → ℝ, (∀ k, |f k| ≤ 1 / 2) ∧ (run f 7).u = -1 / 2 ∧ (run f 7).z = -5

end ShannonInvestigations.SigmaDeltaSharp
