import ShannonInvestigations.Statements.SigmaDeltaSharpStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Public Statement: Exact Parametric Sharp Bound for Second-Order Sigma-Delta Quantization

Generalizes `SigmaDeltaSharpStatement` to every real input budget `b ∈ [0, 1]`, reusing the exact
quantizer `State`, `sigma`, `quantize`, `step`, `run` from `SigmaDeltaSharpStatement`.

For `0 < b < 1`, set `h = 1 - b` and `D = ⌈2 / h⌉₊`. The exact worst-case second-sum ceiling is
`sharpBound b = ∑ j ∈ Finset.range D, (2 - j * (1 - b))`.

## Public Propositions
1. `SigmaDeltaParametricBoundsProp`: For every `0 < b < 1` and every sequence `f` with `|f k| ≤ b`,
   every iterate satisfies `|(run f k).u| ≤ 2` and `|(run f k).z| ≤ sharpBound b`.
2. `SigmaDeltaParametricSharpProp`: For every `0 < b < 1`, there exists an input `f` with
   `|f k| ≤ b` attaining `(run f (7 + ⌈2 / (1 - b)⌉₊)).z = -sharpBound b` (and `(run f 8).u = -2`).
3. `SigmaDeltaPhaseJumpProp`: At `b = 0` (`f ≡ 0`), the exact worst `|z k|` is `1` (period 4),
   whereas for every `0 < b < 1` we have `3 < sharpBound b`, establishing the jump discontinuity
   from `1` to right-limit `3` at `b = 0`.
4. `SigmaDeltaUnitUnboundedProp`: At `b = 1`, there exists a sequence `f` with `|f k| ≤ 1`
   whose second sum `|(run f k).z|` grows without bound.
-/

namespace ShannonInvestigations.SigmaDeltaParametric

open ShannonInvestigations.SigmaDeltaSharp

/-- Number of positive decay steps `D(b) = ⌈2 / (1 - b)⌉₊` for input budget `b ∈ (0, 1)`. -/
noncomputable def decaySteps (b : ℝ) : ℕ :=
  Nat.ceil (2 / (1 - b))

/-- Exact worst-case second-sum ceiling `B(b) = ∑_{j=0}^{D(b)-1} (2 - j (1 - b))`. -/
noncomputable def sharpBound (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (decaySteps b), (2 - (j : ℝ) * (1 - b))

/-- Universal sharp bounds `|u k| ≤ 2` and `|z k| ≤ B(b)` for every budget `0 < b < 1`. -/
def SigmaDeltaParametricBoundsProp : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 →
    ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ b) →
      ∀ k, |(run f k).u| ≤ 2 ∧ |(run f k).z| ≤ sharpBound b

/-- Exact sharpness for every budget `0 < b < 1`: both `|u| = 2` and `|z| = B(b)` are attained. -/
def SigmaDeltaParametricSharpProp : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 →
    ∃ f : ℕ → ℝ, (∀ k, |f k| ≤ b) ∧
      |(run f 8).u| = 2 ∧ (run f (7 + decaySteps b)).z = -sharpBound b

/-- Discontinuity at `b = 0`: zero input obeys exact max `|z k| = 1`, while `B(b) > 3` for all `b > 0`. -/
def SigmaDeltaPhaseJumpProp : Prop :=
  ((∀ k, |(run (fun _ => 0) k).z| ≤ 1) ∧ |(run (fun _ => 0) 1).z| = 1) ∧
  (∀ b : ℝ, 0 < b → b < 1 → 3 < sharpBound b)

/-- Breakdown at `b = 1`: bounded inputs `|f k| ≤ 1` can drive `|z k|` arbitrarily large. -/
def SigmaDeltaUnitUnboundedProp : Prop :=
  ∃ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) ∧ ∀ M : ℝ, ∃ k, M < |(run f k).z|

end ShannonInvestigations.SigmaDeltaParametric
