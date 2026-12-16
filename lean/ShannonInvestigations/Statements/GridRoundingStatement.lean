import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Public Statement: Exact Finite-Grid Causal Second-Order Sign Rounding

Standalone, proof-free specification in pure integer arithmetic (`ℤ`).

Inputs lie on the scaled integer grid `x_k ∈ [-m, m]` with `1 ≤ m < N` (`N, m : ℕ`), and outputs
are binary scaled signs `w_k ∈ {-N, +N}`. Dividing all states, inputs, and outputs by `N` recovers
the rational grid `{j / N : |j| ≤ m}` with binary outputs `{-1, +1}`.

Set `h = N - m`, `p = h / 2 + 1` (integer floor division), `r = 2N - p`, and let `phi h v` be
the braking distance `∑_{j ≥ 0} max(v - j h, 0)`.

## Public Propositions
1. `GridRegionProp`: For every `1 ≤ m < N` and every `A B : ℤ`, a deterministic causal policy
   achieving `|u_n| ≤ A` and `|z_n| ≤ B` for all grid inputs exists **if and only if**
   `A ≥ r` and `B ≥ (p + phi h r) / 2` (exact integer floor).
2. `GridLinearOptimalProp`: For every `1 ≤ m < N`, the explicit integer linear comparison
   `2 (N - p) z + (phi h r - p) (u - x) ≤ 0` yields a causal policy simultaneously attaining
   the exact optimum `(r, (p + phi h r) / 2)`.
-/

namespace ShannonInvestigations.GridRounding

abbrev GridSignal := ℕ → ℤ
abbrev GridPolicy := GridSignal → GridSignal

/-- Causality: the action at step `n` depends only on inputs `0, ..., n`. -/
def GridCausal (P : GridPolicy) : Prop :=
  ∀ (f g : GridSignal) (n : ℕ), (∀ j ≤ n, f j = g j) → P f n = P g n

/-- Input admissibility on the scaled integer grid `[-m, m]`. -/
def GridAdmissible (m : ℕ) (f : GridSignal) : Prop :=
  ∀ j, |f j| ≤ (m : ℤ)

/-- First cumulative error `u_{n+1} = u_n + w_n - f_n`, starting from `0`. -/
def gridFirst (P : GridPolicy) (f : GridSignal) : ℕ → ℤ
  | 0 => 0
  | n + 1 => gridFirst P f n + P f n - f n

/-- Second cumulative error `z_{n+1} = z_n + u_{n+1}`, starting from `0`. -/
def gridSecond (P : GridPolicy) (f : GridSignal) : ℕ → ℤ
  | 0 => 0
  | n + 1 => gridSecond P f n + gridFirst P f (n + 1)

/-- Braking sum `Φ_h(v) = ∑_{j ≥ 0} max(v - j h, 0)` for step size `h : ℕ`. -/
def phi (h : ℕ) (v : ℤ) : ℤ :=
  if _hv : 0 < v then
    if _hh : 0 < h then
      v + phi h (v - (h : ℤ))
    else 0
  else 0
termination_by v.toNat
decreasing_by omega

/-- Exact optimal scaled first-sum bound `r = 2N - (⌊(N - m)/2⌋ + 1)`. -/
def gridOptA (N m : ℕ) : ℤ :=
  2 * (N : ℤ) - (((N - m) / 2 + 1 : ℕ) : ℤ)

/-- Exact optimal scaled second-sum bound `B = ⌊(p + Φ_{N-m}(r)) / 2⌋`. -/
def gridOptB (N m : ℕ) : ℤ :=
  let h := N - m
  let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  (p + phi h (gridOptA N m)) / 2

/-- Feasibility of simultaneous integer bounds `(A, B)` on the scaled grid `(N, m)`. -/
def GridFeasible (N m : ℕ) (A B : ℤ) : Prop :=
  ∃ P : GridPolicy, GridCausal P ∧ ∀ f : GridSignal, GridAdmissible m f →
    ∀ n : ℕ, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B

/-- Explicit integer linear selector attaining the exact optimal region `(gridOptA, gridOptB)`. -/
def chooseGridLinear (N m : ℕ) (u z x : ℤ) : ℤ :=
  let h := N - m
  let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  let r : ℤ := gridOptA N m
  if 2 * ((N : ℤ) - p) * z + (phi h r - p) * (u - x) ≤ 0 then (N : ℤ) else -(N : ℤ)

/-- Exact simultaneous feasible region for every scaled finite grid `1 ≤ m < N`. -/
def GridRegionProp : Prop :=
  ∀ (N m : ℕ), 1 ≤ m → m < N → ∀ (A B : ℤ),
    GridFeasible N m A B ↔ gridOptA N m ≤ A ∧ gridOptB N m ≤ B

/-- Optimality of the explicit single-comparison linear selector on every grid `1 ≤ m < N`. -/
def GridLinearOptimalProp : Prop :=
  ∀ (N m : ℕ), 1 ≤ m → m < N →
    ∃ P : GridPolicy, GridCausal P ∧
      (∀ (f : GridSignal) (n : ℕ),
        P f n = chooseGridLinear N m (gridFirst P f n) (gridSecond P f n) (f n)) ∧
      ∀ (f : GridSignal), GridAdmissible m f → ∀ n : ℕ,
        (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
        |gridFirst P f n| ≤ gridOptA N m ∧ |gridSecond P f n| ≤ gridOptB N m

end ShannonInvestigations.GridRounding
