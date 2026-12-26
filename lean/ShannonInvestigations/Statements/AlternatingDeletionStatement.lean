import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Public Statement: Alternating Signs Maximize Clipped Range After Independent Deletions

Standalone, proof-free specification of the finite extremal theorem for independent deletions of
deterministic `±1` sign words.

Given a sign word `w : List Bool` (`true` = `+1`, `false` = `-1`) of length `n`:
- Each letter is independently kept (weight `c`) or deleted (weight `a`), indexed by retention masks
  `mask : Fin w.length → Bool` with weight `∏ i, if mask i then c else a`.
- The retained walk has partial sums `retainedHeight w mask k` for `0 ≤ k ≤ w.length` and range
  `retainedRange w mask = max_k - min_k`.
- For strip width `m ≥ 1`, the expected number of admissible starts `E[(m - D_w)_+]` (`m` times the
  confinement probability when `a = 1 - r, c = r`) is the direct sum over all `2^n` masks:
  `expectedClippedRange m a c w = ∑ mask, maskWeight a c mask * ((m : ℤ) - retainedRange w mask).toNat`.

## Public Propositions
1. `MaskStripIdentityProp`: For all `m ≥ 1`, `a c : ℝ`, and `w : List Bool`, the direct sum over
   masks equals the `m × m` strip transfer-matrix total `stripSum m a c w = 1ᵀ K_w 1`.
2. `StrictFoldGainProp`: For all `m ≥ 2`, `a > 0`, `c > 0`, every word `w`, and every integer height
   `b` strictly between the original walk's minimum and maximum, folding `w` at `b` strictly increases
   `expectedClippedRange m a c`.
3. `AlternatingUniqueMaxProp`: For all `m ≥ 2`, `a > 0`, `c > 0`, and `n ≥ 1`, the alternating words
   are the unique maximizers of `expectedClippedRange m a c` among all words of length `n`.
4. `ExpectedRangeUniqueMinProp`: For every retention probability `0 < r < 1` and length `n ≥ 1`,
   the alternating words are the unique minimizers of the expected retained range `E[D_w]`.
-/

namespace ShannonInvestigations.AlternatingDeletion

/-- Numeric `±1` step associated to a boolean sign (`true` = `+1`, `false` = `-1`). -/
def signStep (s : Bool) : ℤ :=
  if s then 1 else -1

/-- Original (undeleted) walk height after `k` letters of `w`. -/
def origHeight (w : List Bool) (k : ℕ) : ℤ :=
  ((w.take k).map signStep).sum

/-- Folded word at integer level `b`: step `k` goes up iff `|P_{k+1} - b| > |P_k - b|`,
so the folded walk has heights `|P_k - b| - |P_0 - b|`. -/
def foldWord (w : List Bool) (b : ℤ) : List Bool :=
  List.ofFn fun k : Fin w.length =>
    decide (|origHeight w k.1 - b| < |origHeight w (k.1 + 1) - b|)

/-- A word alternates if no two adjacent letters are equal. -/
def IsAlternating (w : List Bool) : Prop :=
  ∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1]

/-- Retained walk height after `k` positions under deletion mask `mask`. -/
def retainedHeight (w : List Bool) (mask : Fin w.length → Bool) (k : Fin (w.length + 1)) : ℤ :=
  ∑ i : Fin w.length, if i.1 < k.1 ∧ mask i then signStep w[i] else 0

/-- Maximum height reached by the retained walk. -/
def retainedMax (w : List Bool) (mask : Fin w.length → Bool) : ℤ :=
  (Finset.univ.image (retainedHeight w mask)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Minimum height reached by the retained walk. -/
def retainedMin (w : List Bool) (mask : Fin w.length → Bool) : ℤ :=
  (Finset.univ.image (retainedHeight w mask)).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Range `D_w = max_k S_k - min_k S_k` of the retained walk. -/
def retainedRange (w : List Bool) (mask : Fin w.length → Bool) : ℤ :=
  retainedMax w mask - retainedMin w mask

/-- Product weight `a^{#deleted} c^{#kept}` of a retention mask. -/
def maskWeight (a c : ℝ) {n : ℕ} (mask : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if mask i then c else a

/-- Direct sum-over-masks definition of `L_m(a, c, w) = ∑_mask weight(mask) * (m - D(w, mask))_+`. -/
def expectedClippedRange (m : ℕ) (a c : ℝ) (w : List Bool) : ℝ :=
  ∑ mask : Fin w.length → Bool,
    maskWeight a c mask * (((m : ℤ) - retainedRange w mask).toNat : ℝ)

/-- Direct sum-over-masks expected retained range `E[D_w]` at retention probability `r`. -/
def expectedRange (r : ℝ) (w : List Bool) : ℝ :=
  ∑ mask : Fin w.length → Bool,
    maskWeight (1 - r) r mask * (retainedRange w mask : ℝ)

/-- Simple `m × m` real matrices represented as functions `Fin m → Fin m → ℝ`. -/
abbrev Mat (m : ℕ) := Fin m → Fin m → ℝ

/-- Matrix identity on `Fin m`. -/
def matId (m : ℕ) : Mat m :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication on `Fin m`. -/
def matMul {m : ℕ} (M N : Mat m) : Mat m :=
  fun i j => ∑ k : Fin m, M i k * N k j

/-- Single-step strip transfer matrix: `A = aI + cS` for `+1`, `B = aI + cSᵀ` for `-1`. -/
def stepMat (m : ℕ) (a c : ℝ) (s : Bool) : Mat m :=
  fun i j =>
    (if i = j then a else 0) +
    (if s then (if i.1 + 1 = j.1 then c else 0) else (if j.1 + 1 = i.1 then c else 0))

/-- Strip transfer matrix `K_w` multiplying step matrices in the order read. -/
def stripMat (m : ℕ) (a c : ℝ) : List Bool → Mat m
  | [] => matId m
  | s :: rest => matMul (stepMat m a c s) (stripMat m a c rest)

/-- Total strip sum `1ᵀ K_w 1`. -/
def stripSum (m : ℕ) (a c : ℝ) (w : List Bool) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, stripMat m a c w i j

/-- Public claim SI-05a: equality of the sum-over-masks and the strip transfer-matrix total. -/
def MaskStripIdentityProp : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (a c : ℝ) (w : List Bool),
    expectedClippedRange m a c w = stripSum m a c w

/-- Public claim SI-05b: folding at any strict interior height strictly increases `L_m`. -/
def StrictFoldGainProp : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (a c : ℝ), 0 < a → 0 < c → ∀ (w : List Bool) (b : ℤ),
    (∃ i ≤ w.length, origHeight w i < b) →
    (∃ j ≤ w.length, b < origHeight w j) →
    expectedClippedRange m a c w < expectedClippedRange m a c (foldWord w b)

/-- Public claim SI-05c: alternating words are the unique maximizers of `L_m` for every `m ≥ 2`. -/
def AlternatingUniqueMaxProp : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (a c : ℝ), 0 < a → 0 < c → ∀ (n : ℕ), 1 ≤ n →
    ∀ (w v : List Bool), w.length = n → v.length = n → IsAlternating v →
      expectedClippedRange m a c w ≤ expectedClippedRange m a c v ∧
      (expectedClippedRange m a c w = expectedClippedRange m a c v ↔ IsAlternating w)

/-- Public claim SI-05d: alternating words uniquely minimize the expected retained range `E[D_w]`. -/
def ExpectedRangeUniqueMinProp : Prop :=
  ∀ (r : ℝ), 0 < r → r < 1 → ∀ (n : ℕ), 1 ≤ n →
    ∀ (w v : List Bool), w.length = n → v.length = n → IsAlternating v →
      expectedRange r v ≤ expectedRange r w ∧
      (expectedRange r v = expectedRange r w ↔ IsAlternating w)

end ShannonInvestigations.AlternatingDeletion
