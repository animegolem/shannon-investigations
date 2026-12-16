import ShannonInvestigations.Statements.GridRoundingStatement

/-!
# Public Statement: Exact Sparse-Alphabet Causal Second-Order Sign Rounding

Standalone, proof-free specification in pure integer arithmetic (`ℤ`) covering **every** finite-order
input alphabet (both even and odd group order `T`, arbitrarily sparse and asymmetric interior points).

In increment notation scaled by `N = T / 2` (so all velocities `u`, positions `z`, and increments `k`
are integers even when `T` is odd):
- `T > 2 * h > 0` are natural numbers (`h = N (1 - b)`).
- An allowed increment alphabet `K : ℤ → Prop` satisfies `K k → h ≤ k ∧ k ≤ T - h`.
- At each step `n`, given `k = f n` with `K k`, a policy chooses `P f n ∈ {0, -T}` and updates
  `u_{n+1} = u_n + f n + P f n` (adding either `k` or `k - T`) and `z_{n+1} = z_n + u_{n+1}`.
- Generation (`GeneratesMod T K`) says every residue modulo `T` is a finite sum of increments in `K`
  (equivalently `gcd(T, K) = 1`).

## Public Propositions
1. `AlphaLinearOptimalProp`: For every `0 < h`, `2 * h < T`, and every alphabet `K` contained in
   `[h, T - h]`, the single pure-integer comparison
   `2 * (T - 2 * p) * z + (phi h r - p) * (2 * (u + k) - T) ≤ 0`
   defines a causal policy achieving `|u_n| ≤ T - p` and `|z_n| ≤ (p + phi h (T - p)) / 2`.
2. `AlphaRegionProp`: When `K` contains both extremes `h` and `T - h` and satisfies `GeneratesMod T K`,
   `AlphaFeasible T K A B ↔ alphaOptA T h ≤ A ∧ alphaOptB T h ≤ B` — with no interior inputs required
   in the exceptional even-`h` parity case (handled by odd-`T` parity flip and even-`T` initial swap).
-/

namespace ShannonInvestigations.AlphabetRounding

open ShannonInvestigations.GridRounding

abbrev AlphaSignal := ℕ → ℤ
abbrev AlphaPolicy := AlphaSignal → AlphaSignal

/-- Causality: action at step `n` depends only on inputs `0, ..., n`. -/
def AlphaCausal (P : AlphaPolicy) : Prop :=
  ∀ (f g : AlphaSignal) (n : ℕ), (∀ j ≤ n, f j = g j) → P f n = P g n

/-- Input admissibility: every increment belongs to the alphabet `K`. -/
def AlphaAdmissible (K : ℤ → Prop) (f : AlphaSignal) : Prop :=
  ∀ j, K (f j)

/-- First cumulative error in increment form: `u_{n+1} = u_n + f n + P f n`. -/
def alphaFirst (P : AlphaPolicy) (f : AlphaSignal) : ℕ → ℤ
  | 0 => 0
  | n + 1 => alphaFirst P f n + f n + P f n

/-- Second cumulative error: `z_{n+1} = z_n + u_{n+1}`. -/
def alphaSecond (P : AlphaPolicy) (f : AlphaSignal) : ℕ → ℤ
  | 0 => 0
  | n + 1 => alphaSecond P f n + alphaFirst P f (n + 1)

/-- Semigroup generation of `ℤ / Tℤ`: every residue mod `T` is a finite sum of elements of `K`. -/
def GeneratesMod (T : ℕ) (K : ℤ → Prop) : Prop :=
  ∀ r : ℤ, ∃ l : List ℤ, (∀ k ∈ l, K k) ∧ (T : ℤ) ∣ (l.sum - r)

/-- Exact optimal scaled first-sum bound `r = T - (⌊h/2⌋ + 1)`. -/
def alphaOptA (T h : ℕ) : ℤ :=
  (T : ℤ) - ((h / 2 + 1 : ℕ) : ℤ)

/-- Exact optimal scaled second-sum bound `B = ⌊(p + Φ_h(r)) / 2⌋`. -/
def alphaOptB (T h : ℕ) : ℤ :=
  let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  (p + phi h (alphaOptA T h)) / 2

/-- Feasibility of simultaneous integer bounds `(A, B)` for order `T` and alphabet `K`. -/
def AlphaFeasible (T : ℕ) (K : ℤ → Prop) (A B : ℤ) : Prop :=
  ∃ P : AlphaPolicy, AlphaCausal P ∧ ∀ f : AlphaSignal, AlphaAdmissible K f →
    ∀ n : ℕ, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B

/-- Explicit pure-integer linear selector attaining `(alphaOptA T h, alphaOptB T h)` for all `T`
(both odd and even). -/
def chooseAlphaLinear (T h : ℕ) (u z k : ℤ) : ℤ :=
  let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  let r : ℤ := alphaOptA T h
  if 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * (u + k) - (T : ℤ)) ≤ 0 then
    0
  else
    -(T : ℤ)

/-- Optimality of the explicit single-comparison selector for every alphabet `K ⊆ [h, T - h]`. -/
def AlphaLinearOptimalProp : Prop :=
  ∀ (T h : ℕ) (K : ℤ → Prop), 0 < h → 2 * h < T →
    (∀ k, K k → (h : ℤ) ≤ k ∧ k ≤ (T : ℤ) - (h : ℤ)) →
    ∃ P : AlphaPolicy, AlphaCausal P ∧
      (∀ (f : AlphaSignal) (n : ℕ),
        P f n = chooseAlphaLinear T h (alphaFirst P f n) (alphaSecond P f n) (f n)) ∧
      ∀ (f : AlphaSignal), AlphaAdmissible K f → ∀ n : ℕ,
        (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
        |alphaFirst P f n| ≤ alphaOptA T h ∧ |alphaSecond P f n| ≤ alphaOptB T h

/-- Complete simultaneous feasible region for every finite-order alphabet with symmetric extremes. -/
def AlphaRegionProp : Prop :=
  ∀ (T h : ℕ) (K : ℤ → Prop), 0 < h → 2 * h < T →
    (∀ k, K k → (h : ℤ) ≤ k ∧ k ≤ (T : ℤ) - (h : ℤ)) →
    K (h : ℤ) → K ((T : ℤ) - (h : ℤ)) → GeneratesMod T K →
    ∀ (A B : ℤ), AlphaFeasible T K A B ↔ alphaOptA T h ≤ A ∧ alphaOptB T h ≤ B

end ShannonInvestigations.AlphabetRounding
