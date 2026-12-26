import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Public Statement: High-Deletion Limit and Quadratic Remainder for the Binary Deletion Channel

Standalone, proof-free specification of `SI-06`: the asymptotic mutual-information capacity
`C(p)` of the binary deletion channel (BDC) at survival probability `p ∈ [0, 1]`, Rahmati–Duman
monotonicity of `C(p) / p` and existence of the high-deletion slope `κ = lim_{p → 0⁺} C(p) / p`,
the sharpened duplication-loss bound (Zhang–Yang Lemma 12 tightened from `B = log₂(8e²)` to
`B = log₂(4e²)`), and the sharpened quadratic remainder theorem `C(p) = κp + O(p²)` (Theorem 11).

All finite-block quantities are defined directly over finite types via `Finset.sum` and base-2
logarithms (`Real.logb 2`), with zero measure-theoretic dependencies.

## Public Propositions
1. `BdcCapacityLimitProp` (`SI-06a`): For every `p ∈ [0, 1]`, the finite-block capacity
   `blockCap n p` is subadditive in `n`, `blockCap n p / n → bdcCapacity p` as `n → ∞`, and
   `0 ≤ bdcCapacity p ≤ p`.
2. `RahmatiDumanMonoAndKappaProp` (`SI-06b`): For `0 < s ≤ p ≤ 1`,
   `bdcCapacity s / s ≤ bdcCapacity p / p`, and the high-deletion limit
   `highDeletionKappa = sInf { bdcCapacity p / p | p ∈ (0, 1] }` lies in `[0, 1]` and satisfies
   `Tendsto (fun p => bdcCapacity p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds highDeletionKappa)`.
3. `DuplicationLossProp` (`SI-06c`): Sharpened Lemma 12 — for every `n ≥ 1`, `s ∈ (0, 1)`, and
   input distribution `P` on `Fin n → Bool`, duplicating every input bit before transmission
   through the BDC at survival probability `s` loses at most
   `n * s^2 * log₂(4e² + 2e² / (ns))` bits relative to the induced pair-survival BDC at
   survival probability `2s - s²`.
4. `HighDeletionQuadraticProp` (`SI-06d`): Sharpened Theorem 11 with `B = log₂(4e²)` — for every
   `p ∈ (0, 1)`,
   `0 ≤ C(p) - κp ≤ (κ + B)(-ln(1 - p) - p) ≤ (1 + B) p² / (2(1 - p))`,
   the finite-`p` lower bound `(C(p) - B(-ln(1 - p) - p)) / (-ln(1 - p)) ≤ κ` holds, and for all
   `p ∈ (0, 1/2]`, `C(p) - κp ≤ 6 p²`.
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators

/-- All binary strings of exact length `k`. -/
def wordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (wordsOfLen k).image (false :: ·) ∪ (wordsOfLen k).image (true :: ·)

/-- All binary strings of length at most `n`. -/
def wordsUpTo (n : ℕ) : Finset (List Bool) :=
  (Finset.range (n + 1)).biUnion wordsOfLen

/-- A finite real-valued probability distribution on a `Fintype`. -/
def IsDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Independent `Bernoulli(p)` retention-mask weight `∏ i, if m i then p else 1 - p`. -/
def maskWeight (p : ℝ) {n : ℕ} (m : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if m i then p else 1 - p

/-- Trace obtained by retaining the entries of `x` selected by mask `m`, in order. -/
def retain {n : ℕ} (x : Fin n → Bool) (m : Fin n → Bool) : List Bool :=
  ((List.finRange n).filter (fun i => m i)).map x

/-- Finite-block BDC transition probability `W_{n, p}(y | x)` at survival probability `p`. -/
def delKernel (n : ℕ) (p : ℝ) (x : Fin n → Bool) (y : List Bool) : ℝ :=
  ∑ m : Fin n → Bool, if retain x m = y then maskWeight p m else 0

/-- Shannon entropy summand `-x * log₂ x` (in bits; equals `0` at `x = 0` since `logb 2 0 = 0`). -/
noncomputable def hBit (x : ℝ) : ℝ :=
  -x * Real.logb 2 x

/-- Output marginal distribution `(P W_{n, p})(y)` induced by input law `P`. -/
def outputMarginal (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) (y : List Bool) : ℝ :=
  ∑ x : Fin n → Bool, P x * delKernel n p x y

/-- Exact finite-sum Shannon mutual information `I(P, W_{n, p}) = H(Y) - H(Y | X)` in bits. -/
noncomputable def mutualInfo (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ y ∈ wordsUpTo n, hBit (outputMarginal n p P y)) -
    ∑ x : Fin n → Bool, P x * ∑ y ∈ wordsUpTo n, hBit (delKernel n p x y)

/-- Finite-block maximum mutual information `M_n(p) = sup_P I(P, W_{n, p})`. -/
noncomputable def blockCap (n : ℕ) (p : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ P : (Fin n → Bool) → ℝ, IsDist P ∧ r = mutualInfo n p P }

/-- Asymptotic mutual-information capacity `C(p) = inf_{n ≥ 1} M_n(p) / n`. -/
noncomputable def bdcCapacity (p : ℝ) : ℝ :=
  sInf ((fun n : ℕ => blockCap n p / (n : ℝ)) '' Set.Ici 1)

/-- High-deletion slope `κ = inf_{p ∈ (0, 1]} C(p) / p` (proved to equal `lim_{p → 0⁺} C(p) / p`). -/
noncomputable def highDeletionKappa : ℝ :=
  sInf ((fun p : ℝ => bdcCapacity p / p) '' Set.Ioc 0 1)

/-- Repeat every bit of an `n`-bit word twice: `x_0 x_0 x_1 x_1 ⋯ x_{n-1} x_{n-1}`. -/
def doubleWord {n : ℕ} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => x ⟨i.1 / 2, by omega⟩

/-- Pushforward of an `n`-bit input law `P` along the bit-duplication map `doubleWord`. -/
def doubleDist {n : ℕ} (P : (Fin n → Bool) → ℝ) (w : Fin (2 * n) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if doubleWord x = w then P x else 0

/-- Sharpened duplication-loss constant `B = log₂(4e²)`. -/
noncomputable def sharpDupConst : ℝ :=
  Real.logb 2 (4 * Real.exp 2)

/-- Public claim SI-06a: subadditivity of `blockCap`, Fekete convergence `blockCap n p / n → C(p)`,
and basic bounds `0 ≤ C(p) ≤ p` for every `p ∈ [0, 1]`. -/
def BdcCapacityLimitProp : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (∀ n₁ n₂ : ℕ, blockCap (n₁ + n₂) p ≤ blockCap n₁ p + blockCap n₂ p) ∧
    Filter.Tendsto (fun n : ℕ => blockCap n p / (n : ℝ)) Filter.atTop (nhds (bdcCapacity p)) ∧
    0 ≤ bdcCapacity p ∧ bdcCapacity p ≤ p

/-- Public claim SI-06b: Rahmati–Duman monotonicity `C(s)/s ≤ C(p)/p` for `0 < s ≤ p ≤ 1` and
existence of the high-deletion limit `κ = lim_{p → 0⁺} C(p)/p = highDeletionKappa ∈ [0, 1]`. -/
def RahmatiDumanMonoAndKappaProp : Prop :=
  (∀ s p : ℝ, 0 < s → s ≤ p → p ≤ 1 → bdcCapacity s / s ≤ bdcCapacity p / p) ∧
  0 ≤ highDeletionKappa ∧ highDeletionKappa ≤ 1 ∧
  Filter.Tendsto (fun p : ℝ => bdcCapacity p / p)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds highDeletionKappa)

/-- Public claim SI-06c (Sharpened Lemma 12): finite-block duplication-loss bound with `4e²`. -/
def DuplicationLossProp : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (P : (Fin n → Bool) → ℝ), IsDist P →
      mutualInfo n (2 * s - s ^ 2) P - mutualInfo (2 * n) s (doubleDist P) ≤
        (n : ℝ) * s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s))

/-- Public claim SI-06d (Sharpened Theorem 11): quadratic high-deletion remainder with
`B = log₂(4e²)`, finite-`p` lower bound on `κ`, and sharpened `6p²` bound on `(0, 1/2]`. -/
def HighDeletionQuadraticProp : Prop :=
  (∀ p ∈ Set.Ioo (0 : ℝ) 1,
    0 ≤ bdcCapacity p - highDeletionKappa * p ∧
    bdcCapacity p - highDeletionKappa * p ≤
      (highDeletionKappa + sharpDupConst) * (-Real.log (1 - p) - p) ∧
    (highDeletionKappa + sharpDupConst) * (-Real.log (1 - p) - p) ≤
      (1 + sharpDupConst) * p ^ 2 / (2 * (1 - p)) ∧
    (bdcCapacity p - sharpDupConst * (-Real.log (1 - p) - p)) / (-Real.log (1 - p)) ≤
      highDeletionKappa) ∧
  (∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
    bdcCapacity p - highDeletionKappa * p ≤ 6 * p ^ 2)

end ShannonInvestigations.HighDeletionLimit
