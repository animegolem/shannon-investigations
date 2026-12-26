import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Public Statement: Cubic Deletion-Channel Rates for I.I.D. Inputs (`SI-07`)

Standalone, proof-free specification of `SI-07`:
1. Finite-block and asymptotic mutual-information rate `iidDelRate a PX W` (in nats) for an
   i.i.d. finite-alphabet input `X ~ PX` transmitted through a discrete memoryless channel `W`
   and an independent deletion channel with retention probability `a ∈ (0, 1)` (deletion
   probability `1 - a`), defined purely over finite sums with zero measure-theoretic dependencies.
2. `IidDelRateAndSunUpperProp` (`SI-07a`): subadditivity and Fekete convergence of `iidDelRate`,
   exact finite-horizon `χ²` collision identity, quenched-mask Jensen inequality, repaired
   Theorem C unique eigenroot `r₁ ∈ (1 - a, 1)` and exact discrete eigenfunction, variational
   recovery of `R_JP(a) < R_coll(a)`, and the end-to-end Sun Theorem 2(b) upper bound
   `iidDelRate a PX W ≤ -a * log (1 - zeta_c (chi2MI PX W) a) < (chi2MI PX W)^2 * a^3 / (4*(1-a))`.
3. `DiscreteSubQuarterEngineProp` (`SI-07b`): pure-discrete `ℓ²(ℤ)` sub-`1/4` analytic engine —
   exact quartic `log cosh` bound, exponential-tilt factorization, Theorem D exact discrete
   collision-remainder identity and universal pointwise rank-1 bound, 1-line NegBin spike bound,
   `ℓ²(ℤ)` block-mixture operator norm bound, `δ₀` telescoping bound, and uniform small-`a` /
   asymptotic closed-form witnesses (`< 249 / 1000 < 1 / 4`).
4. `EndToEndSubQuarterRateProp` (`SI-07c`): end-to-end strictly sub-`1/4` upper bound directly on
   the actual i.i.d. binary deletion channel, resolving Bowen Sun (`arXiv:2612.17815v1`) Open
   Problem 1, Part 2:
   `∀ a ∈ (0, 1/500], ∀ p ∈ [0, 1], iidDelRate a (bernDist p) idChannel ≤ (249/1000) * a^3 < (1/4) * a^3`.
5. `EndToEndCubicLowerProp` (`SI-07d`): Matched-Filter Donsker–Varadhan engine, dithered-grid
   variance and Chebyshev–Cauchy–Schwarz collision bounds, discrete `θ₃` Gibbs entropy bound,
   and the end-to-end all-`a` cubic lower bound `iidDelRate a PX W ≥ (γ / Kf)^4 * a^3 / 800`
   (in particular `iidDelRate a (bernDist (1/2)) idChannel ≥ a^3 / 800` for all `a ∈ (0, 1)`,
   a `2,500×` sharpening of Sun's `a^3 / (2 * 10^6)` bound).
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators

/-! ### Part 1: Finite-Alphabet DMC & I.I.D. Deletion-Channel Rate (in Nats) -/

/-- A finite real-valued probability distribution on a `Fintype`. -/
def IsProb {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x : α, P x = 1

/-- A finite discrete memoryless channel (row-stochastic transition kernel). -/
def IsStoch {α β : Type*} [Fintype α] [Fintype β] (W : α → β → ℝ) : Prop :=
  ∀ x : α, IsProb (W x)

/-- Output marginal distribution `(P_X W)(y)`. -/
def PY {α β : Type*} [Fintype α] [Fintype β] (PX : α → ℝ) (W : α → β → ℝ) (y : β) : ℝ :=
  ∑ x : α, PX x * W x y

/-- Bernoulli(`p`) input distribution on `Bool`. -/
def bernDist (p : ℝ) : Bool → ℝ :=
  fun b => if b then p else 1 - p

/-- Noiseless identity channel on a finite alphabet with decidable equality. -/
def idChannel {α : Type*} [DecidableEq α] : α → α → ℝ :=
  fun x y => if x = y then 1 else 0

/-- All strings of exact length `k` over a finite alphabet `β`. -/
def wordsOfLenAlpha {β : Type*} [Fintype β] [DecidableEq β] : ℕ → Finset (List β)
  | 0 => {[]}
  | k + 1 => (wordsOfLenAlpha k).biUnion fun w => Finset.univ.image (· :: w)

/-- All strings of length at most `n` over a finite alphabet `β`. -/
def wordsUpToAlpha {β : Type*} [Fintype β] [DecidableEq β] (n : ℕ) : Finset (List β) :=
  (Finset.range (n + 1)).biUnion wordsOfLenAlpha

/-- Independent `Bernoulli(a)` retention-mask weight `∏ i, if m i then a else 1 - a`. -/
def maskWeight (a : ℝ) {n : ℕ} (m : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if m i then a else 1 - a

/-- Subsequence of `x : Fin n → α` retained by mask `m`. -/
def retainAlpha {α : Type*} {n : ℕ} (x : Fin n → α) (m : Fin n → Bool) : List α :=
  ((List.finRange n).filter (fun i => m i)).map x

/-- Product DMC transition probability on equal-length lists (0 on mismatched lengths). -/
def wordTrans {α β : Type*} (W : α → β → ℝ) : List α → List β → ℝ
  | [], [] => 1
  | a :: as, b :: bs => W a b * wordTrans W as bs
  | _, _ => 0

/-- Finite-block transition kernel of `W` composed with the `Del_{1-a}` deletion channel. -/
def dmcDelKernel {α β : Type*} (n : ℕ) (a : ℝ) (W : α → β → ℝ)
    (x : Fin n → α) (y : List β) : ℝ :=
  ∑ m : Fin n → Bool, maskWeight a m * wordTrans W (retainAlpha x m) y

/-- Output marginal distribution of `n` i.i.d. `PX` inputs through `Del_{1-a} ∘ W`. -/
def iidOutputMarginal {α β : Type*} [Fintype α] (n : ℕ) (a : ℝ)
    (PX : α → ℝ) (W : α → β → ℝ) (y : List β) : ℝ :=
  ∑ x : Fin n → α, (∏ i : Fin n, PX (x i)) * dmcDelKernel n a W x y

/-- Natural-logarithm entropy summand `-x * ln x` (equals `0` at `x = 0` since `Real.log 0 = 0`). -/
noncomputable def hNat (x : ℝ) : ℝ :=
  -x * Real.log x

/-- Exact finite-block mutual information `I_nats(X^n; Y)` for i.i.d. `PX` through `Del_{1-a} ∘ W`. -/
noncomputable def iidDelMutualInfoNats {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (n : ℕ) (a : ℝ) (PX : α → ℝ) (W : α → β → ℝ) : ℝ :=
  (∑ y ∈ wordsUpToAlpha n, hNat (iidOutputMarginal n a PX W y)) -
    ∑ x : Fin n → α, (∏ i : Fin n, PX (x i)) *
      ∑ y ∈ wordsUpToAlpha n, hNat (dmcDelKernel n a W x y)

/-- Asymptotic i.i.d. deletion-channel information rate `R(PX, W; 1 - a)` in nats. -/
noncomputable def iidDelRate {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (a : ℝ) (PX : α → ℝ) (W : α → β → ℝ) : ℝ :=
  sInf ((fun n : ℕ => iidDelMutualInfoNats n a PX W / (n : ℝ)) '' Set.Ici 1)

/-! ### Part 2: `χ²`-Mutual Information, KL Divergence, Sun & JP Bounds, and Eigenfunction -/

/-- `χ²`-mutual information `I_{χ²}(PX, W)`. -/
noncomputable def chi2MI {α β : Type*} [Fintype α] [Fintype β]
    (PX : α → ℝ) (W : α → β → ℝ) : ℝ :=
  (∑ x : α, ∑ y : β, PX x * (W x y) ^ 2 / PY PX W y) - 1

/-- Finite KL divergence `KL_nats(P || Q)` in nats. -/
noncomputable def KL_nats {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if P ω = 0 then 0 else P ω * Real.log (P ω / Q ω)

/-- Binary entropy `h_nats(a) = -a ln a - (1 - a) ln(1 - a)`. -/
noncomputable def h_nats (a : ℝ) : ℝ :=
  -a * Real.log a - (1 - a) * Real.log (1 - a)

/-- Binary KL divergence `D_2(p || q)` in nats. -/
noncomputable def D2_nats (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Collision upper bound `R_coll(a) = a ln(1 + a² / (2 - a)²)` for binary channels (`I_{χ²} = 1`). -/
noncomputable def R_coll (a : ℝ) : ℝ :=
  a * Real.log (1 + a ^ 2 / (2 - a) ^ 2)

/-- Optimal root `x_JP(a)` in the Jin–Polyanskiy upper bound. -/
noncomputable def x_JP (a : ℝ) : ℝ :=
  (Real.sqrt (9 * a ^ 2 - 4 * a + 4) - 3 * a) / 2

/-- Jin–Polyanskiy upper bound `R_JP(a)` in nats. -/
noncomputable def R_JP (a : ℝ) : ℝ :=
  -2 * h_nats a - Real.log (x_JP a) -
    a * Real.log ((1 - x_JP a) ^ 2 / (2 * x_JP a * (1 + x_JP a)))

/-- Sun's Green's-function root `ζ_c(I_{χ²}, a)`. -/
noncomputable def zeta_c (I2 a : ℝ) : ℝ :=
  let vρ := 2 * (1 - a) / a ^ 2
  I2 ^ 2 / ((vρ + I2 ^ 2) + Real.sqrt (vρ ^ 2 + 2 * vρ * I2 ^ 2 + I2 ^ 2))

/-- Rationalized unique eigenroot `r₁ ∈ (1 - a, 1)` of Theorem C's discrete transfer operator. -/
noncomputable def eigRoot (I2 a : ℝ) : ℝ :=
  let ρ := 1 - a
  2 * ρ * (1 + I2) / (I2 * (1 + ρ ^ 2) + Real.sqrt (I2 ^ 2 * (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2))

/-- Exact discrete principal eigenvalue `Λ(I_{χ²}, a) = (1 - ζ_c(I_{χ²}, a))⁻¹`. -/
noncomputable def eigVal (I2 a : ℝ) : ℝ :=
  let ρ := 1 - a
  let r := eigRoot I2 a
  (a / (2 - a)) * r * (1 - ρ ^ 2) / ((r - ρ) * (1 - ρ * r))

/-! ### Part 3: Pure-Discrete `ℓ²(ℤ)` Block-Mixture Transfer Operators & Bounds -/

/-- Exact 1-step walk convolution kernel `P_{a, a*}(d, k)` on `ℤ`. -/
noncomputable def walkKernel (a aStar : ℝ) (d k : ℤ) : ℝ :=
  let ρ := 1 - a
  let ρs := 1 - aStar
  (a * aStar / (1 - ρ * ρs)) * (if k ≤ d then ρ ^ (d - k).natAbs else ρs ^ (k - d).natAbs)

/-- Iterated walk kernel `P_{a, a*}^K(d, k)` defined recursively via `tsum` over `ℤ`. -/
noncomputable def walkPow (a aStar : ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, d, k => if d = k then 1 else 0
  | K + 1, d, k => ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar K x k

/-- Iterated forward transfer operator `T^K(d, k)` with `T = B P` (`I_{χ²} = 1`). -/
noncomputable def transferPowBin (a aStar : ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, d, k => if d = k then 1 else 0
  | K + 1, d, k =>
      (if d = 0 then (2 : ℝ) else 1) *
        ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k

/-- Smooth collision remainder `F_K(d, k) = (P T^{K-1} - P^K)(d, k)` for `K ≥ 1` (`I_{χ²} = 1`). -/
noncomputable def collRemBin (a : ℝ) (K : ℕ) (d k : ℤ) : ℝ :=
  match K with
  | 0 => 0
  | K' + 1 =>
      (∑' x : ℤ, walkKernel a a d x * transferPowBin a a K' x k) - walkPow a a (K' + 1) d k

/-- Block-mixture transfer operator kernel `M_K(d, k) = (1/2)(T_+^K + T_-^K)(d, k)`. -/
noncomputable def blockMixKernel (a θ : ℝ) (K : ℕ) (d k : ℤ) : ℝ :=
  let ap := 1 - (1 - a) * Real.exp θ
  let am := 1 - (1 - a) * Real.exp (-θ)
  (1 / 2) * (transferPowBin a ap K d k + transferPowBin a am K d k)

/-- Explicit pure-discrete rank-2 scalar upper bound `U_K^{r2}(a, θ)` on `‖M_K‖_{ℓ² → ℓ²}`. -/
noncomputable def pureDiscreteOpBound (a θ : ℝ) (K : ℕ) : ℝ :=
  let ρ := 1 - a
  let ap := 1 - ρ * Real.exp θ
  let am := 1 - ρ * Real.exp (-θ)
  let ρtp := ρ * Real.exp (θ / 2)
  let ρtm := ρ * Real.exp (-θ / 2)
  let atp := 1 - ρtp
  let atm := 1 - ρtm
  let κp := a * ap / atp ^ 2
  let κm := a * am / atm ^ 2
  let rp := 2 * ρtp / (1 + ρtp ^ 2)
  let rm := 2 * ρtm / (1 + ρtm ^ 2)
  let Λp := 2 * (1 + ρtp ^ 2) / (2 - atp) ^ 2
  let Λm := 2 * (1 + ρtm ^ 2) / (2 - atm) ^ 2
  let αp := κp ^ K * Λp ^ K * (1 - rp ^ 2) / 4
  let αm := κm ^ K * Λm ^ K * (1 - rm ^ 2) / 4
  let αmax := max αp αm
  let N2 := 1 / (1 - rp ^ 2 * Real.exp (-θ)) + (rp ^ 2 * Real.exp θ) / (1 - rp ^ 2 * Real.exp θ)
  let N0 := (1 + rp ^ 2) / (1 - rp ^ 2)
  1 + Real.sqrt a + αmax * (N2 + N0) + αmax * Real.sqrt (2 * (N2 + N0))

/-- Explicit pure-discrete quartic KL upper bound `KL_quartic(a, K, θ)`. -/
noncomputable def pureDiscreteKLBound (a θ : ℝ) (K : ℕ) : ℝ :=
  let ρ := 1 - a
  let ψp := Real.log (a / (1 - ρ * Real.exp θ))
  let ψm := Real.log (a / (1 - ρ * Real.exp (-θ)))
  let μ := ρ / a
  let k2 := ρ / a ^ 2
  let k3 := ρ * (1 + ρ) / a ^ 3
  let k4 := ρ * (1 + 4 * ρ + ρ ^ 2) / a ^ 4
  let δ := ((K : ℝ) / 2) * (ψp - ψm - 2 * θ * μ)
  let EY2 := (K : ℝ) * k2
  let EY3 := (K : ℝ) * k3
  let EY4 := 3 * EY2 ^ 2 + (K : ℝ) * k4
  let EZ2 := θ ^ 2 * EY2 + δ ^ 2
  let EZ4 := θ ^ 4 * EY4 - 4 * θ ^ 3 * δ * EY3 + 6 * θ ^ 2 * δ ^ 2 * EY2 + δ ^ 4
  ((K : ℝ) / 2) * (ψp + ψm) - EZ2 / 2 + EZ4 / 12

/-! ### Part 4: Finite-Horizon Mask Law, Negative Binomial Convolution, and `θ₃` -/

/-- Joint law of `(X^M, Y^ℓ)` for mask distribution `P_mask` on `Fin ℓ → Fin M`. -/
def jointLaw {α β : Type*} [Fintype α] [Fintype β] {M ℓ : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (P_mask : (Fin ℓ → Fin M) → ℝ)
    (xy : (Fin M → α) × (Fin ℓ → β)) : ℝ :=
  (∏ i : Fin M, PX (xy.1 i)) * ∑ t : Fin ℓ → Fin M, P_mask t * ∏ j : Fin ℓ, W (xy.1 (t j)) (xy.2 j)

/-- Product reference law `P_X^{⊗ M} ⊗ P_Y^{⊗ ℓ}`. -/
def prodLaw {α β : Type*} [Fintype α] [Fintype β] {M ℓ : ℕ}
    (PX : α → ℝ) (W : α → β → ℝ) (xy : (Fin M → α) × (Fin ℓ → β)) : ℝ :=
  (∏ i : Fin M, PX (xy.1 i)) * (∏ j : Fin ℓ, PY PX W (xy.2 j))

/-- Marginal probability that the `j`-th output comes from input index `t`. -/
def margPos {M ℓ : ℕ} (P_mask : (Fin ℓ → Fin M) → ℝ) (t : Fin M) (j : Fin ℓ) : ℝ :=
  ∑ m : Fin ℓ → Fin M, if m j = t then P_mask m else 0

/-- Exact PMF of `R_unif + S_j` where `R_unif ~ Unif{0..h-1}` and `S_j ~ j + NegBin(j, a)`. -/
noncomputable def unifPlusNegBinPMF (h j : ℕ) (a : ℝ) (y : ℕ) : ℝ :=
  (1 / (h : ℝ)) * ∑ r : Fin h,
    if j + r.val ≤ y then
      ((Nat.choose (y - r.val - 1) (j - 1) : ℝ)) * a ^ j * (1 - a) ^ (y - j - r.val)
    else 0

/-- Discrete Jacobi theta function `θ₃(β) = ∑_{k ∈ ℤ} exp(-β k²)`. -/
noncomputable def theta3 (β : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-β * (k : ℝ) ^ 2)

/-! ### Part 5: Public Verified Propositions (`SI-07a` – `SI-07d`) -/

/-- Public claim `SI-07a`: subadditivity and Fekete convergence of `iidDelRate`, exact finite
`χ²` collision identity, quenched-mask Jensen inequality, repaired Theorem C eigenfunction,
variational recovery `R_JP < R_coll`, and the end-to-end Sun Theorem 2(b) rate upper bound. -/
def IidDelRateAndSunUpperProp : Prop :=
  (∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq β]
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ a ∈ Set.Icc (0 : ℝ) 1,
        (∀ n₁ n₂ : ℕ,
          iidDelMutualInfoNats (n₁ + n₂) a PX W ≤
            iidDelMutualInfoNats n₁ a PX W + iidDelMutualInfoNats n₂ a PX W) ∧
        Filter.Tendsto (fun n : ℕ => iidDelMutualInfoNats n a PX W / (n : ℝ))
          Filter.atTop (nhds (iidDelRate a PX W)) ∧
        0 ≤ iidDelRate a PX W ∧
        iidDelRate a PX W ≤ a * Real.log (Fintype.card β : ℝ)) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β]
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      0 ≤ chi2MI PX W) ∧
  (∀ (α : Type) [Fintype α] [DecidableEq α] (PX : α → ℝ), IsProb PX →
      chi2MI PX idChannel =
        ((Finset.univ.filter (fun x : α => PX x ≠ 0)).card : ℝ) - 1) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β] {N m : ℕ}
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ (t t' : Fin m → Fin N), StrictMono t → StrictMono t' →
        ∑ x : Fin N → α, ∑ y : Fin m → β,
          (∏ i : Fin N, PX (x i)) *
            (∏ j : Fin m, W (x (t j)) (y j) * W (x (t' j)) (y j) / PY PX W (y j)) =
          (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t j = t' j)).card) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β] {N m : ℕ}
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ (P_mask : (Fin m → Fin N) → ℝ), IsProb P_mask →
        (∀ t, P_mask t ≠ 0 → StrictMono t) →
        KL_nats (jointLaw PX W P_mask) (prodLaw PX W) ≤
          ∑ tstar : Fin m → Fin N, P_mask tstar *
            Real.log (∑ t : Fin m → Fin N, P_mask t *
              (1 + chi2MI PX W) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card)) ∧
  (∀ (I2 a : ℝ), 0 < a → a < 1 → 0 < I2 →
      let ρ := 1 - a
      let Q (r : ℝ) : ℝ := ρ * (1 - I2) * r ^ 2 + I2 * (1 + ρ ^ 2) * r - ρ * (1 + I2)
      ((ρ < eigRoot I2 a ∧ eigRoot I2 a < 1) ∧
        Q (eigRoot I2 a) = 0 ∧
        ∀ r : ℝ, ρ < r → r < 1 → Q r = 0 → r = eigRoot I2 a) ∧
      (∀ k : ℤ,
        ∑' d : ℤ, (a / (2 - a)) * ρ ^ (d - k).natAbs *
            (if d = 0 then 1 + I2 else (1 : ℝ)) * (eigRoot I2 a) ^ d.natAbs =
          eigVal I2 a * (eigRoot I2 a) ^ k.natAbs) ∧
      -a * Real.log (1 - zeta_c I2 a) < I2 ^ 2 * a ^ 3 / (4 * (1 - a))) ∧
  (∀ (a : ℝ), 0 < a → a < 1 →
      (∀ a' : ℝ, 0 < a' → a' < 1 →
        R_JP a ≤ a * Real.log (1 + a' ^ 2 / (2 - a') ^ 2) + 2 * D2_nats a a') ∧
      R_JP a < R_coll a) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq β]
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W → 0 < chi2MI PX W →
      ∀ (a : ℝ), 0 < a → a < 1 →
        iidDelRate a PX W ≤ -a * Real.log (1 - zeta_c (chi2MI PX W) a))

/-- Public claim `SI-07b`: pure-discrete `ℓ²(ℤ)` sub-`1/4` analytic engine (quartic `log cosh`,
exponential-tilt factorization, Theorem D exact collision-remainder identity and universal
pointwise rank-1 bound, NegBin spike bound, `ℓ²(ℤ)` block-mixture operator norm bound, `δ₀`
telescoping bound, uniform small-`a` bound `< 249/1000`, and asymptotic closed-form witness). -/
def DiscreteSubQuarterEngineProp : Prop :=
  (∀ z : ℝ, Real.log (Real.cosh z) ≥ z ^ 2 / 2 - z ^ 4 / 12) ∧
  (∀ (a θ : ℝ), 0 < a → a < 1 → (1 - a) * Real.exp θ < 1 → ∀ n : ℤ,
      let ρ := 1 - a
      let ρp := ρ * Real.exp θ
      let ap := 1 - ρp
      let ρt := ρ * Real.exp (θ / 2)
      let at_ := 1 - ρt
      Real.exp (θ * n / 2) * walkKernel a ap n 0 =
        (a * ap / at_ ^ 2) * walkKernel at_ at_ n 0) ∧
  (∀ (a : ℝ), 0 < a → a < 1 → ∀ (K : ℕ), 1 ≤ K → ∀ (d k : ℤ),
      let ρ := 1 - a
      let r := 2 * ρ / (1 + ρ ^ 2)
      let Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
      collRemBin a K d k =
        ((1 - r ^ 2) / 2) * Λ ^ K * r ^ (d.natAbs + k.natAbs) -
          (a ^ 2 / (1 + ρ ^ 2)) *
            ∑' m : ℕ, r ^ m * walkPow a a (K - 1) ((d.natAbs + k.natAbs : ℤ) - m) 0 ∧
      0 ≤ collRemBin a K d k ∧
      collRemBin a K d k ≤ ((1 - r ^ 2) / 2) * Λ ^ K * r ^ d.natAbs * r ^ k.natAbs) ∧
  (∀ (a : ℝ), 0 < a → a < 1 → ∀ (K n : ℕ), 1 ≤ K →
      ((Nat.choose (K + n - 1) (K - 1) : ℝ)) * a ^ K * (1 - a) ^ n ≤ a) ∧
  (∀ (a θ : ℝ) (K : ℕ), 0 < a → a < 1 → 0 < θ → (1 - a) * Real.exp θ < 1 →
      (2 * ((1 - a) * Real.exp (θ / 2)) / (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) *
        Real.exp (θ / 2) < 1 →
      1 ≤ K →
      (∀ (f g : ℤ → ℝ), Summable (fun d => (f d) ^ 2) → Summable (fun k => (g k) ^ 2) →
        |∑' d : ℤ, ∑' k : ℤ, f d * blockMixKernel a θ K d k * g k| ≤
          pureDiscreteOpBound a θ K *
            Real.sqrt (∑' d : ℤ, (f d) ^ 2) * Real.sqrt (∑' k : ℤ, (g k) ^ 2)) ∧
      (∀ (b : ℕ), 1 ≤ b →
        ∑' d : ℤ,
          (Nat.iterate (fun v d' => ∑' k : ℤ, blockMixKernel a θ K d' k * v k) b
            (fun d' => if d' = 0 then (1 : ℝ) else 0)) d ≤
          (b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b)) ∧
  (∀ (a : ℝ), 0 < a → a ≤ 1 / 500 →
      let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
      let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
      (a / (K : ℝ)) * Real.log (pureDiscreteOpBound a θ K) +
        (a / (K : ℝ)) * pureDiscreteKLBound a θ K ≤
        (249 / 1000 : ℝ) * a ^ 3) ∧
  (let c : ℝ := 41 / 2
   let β : ℝ := 3 / 20
   (1 / c) * Real.log (1 + ((2 - β ^ 2) / (2 * (1 - β ^ 2))) * Real.exp (c * (1 - β ^ 2) / 4)) +
     c * β ^ 4 / 4 < 249 / 1000)

/-- Public claim `SI-07c` (Theorem E — End-to-End Strictly Sub-`1/4` Rate Bound):
For every retention probability `a ∈ (0, 1/500]` and every `p ∈ [0, 1]`, the actual asymptotic
i.i.d. binary deletion-channel information rate obeys
`iidDelRate a (bernDist p) idChannel ≤ (249/1000) * a^3 < (1/4) * a^3`. -/
def EndToEndSubQuarterRateProp : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 / 500 →
    ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      iidDelRate a (bernDist p) idChannel ≤ (249 / 1000 : ℝ) * a ^ 3 ∧
      (249 / 1000 : ℝ) * a ^ 3 < (1 / 4 : ℝ) * a ^ 3

/-- Public claim `SI-07d`: Matched-Filter Donsker–Varadhan engine, dithered-grid variance,
Chebyshev–Cauchy–Schwarz collision bound, discrete `θ₃` Gibbs entropy bound, Tier 1 arithmetic
bound, and the end-to-end all-`a` cubic lower bound `iidDelRate a PX W ≥ (γ / Kf)^4 * a^3 / 800`
(including `iidDelRate a (bernDist (1/2)) idChannel ≥ a^3 / 800` for all `a ∈ (0, 1)`). -/
def EndToEndCubicLowerProp : Prop :=
  (∀ (α β : Type) [Fintype α] [Fintype β] {M : ℕ}
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ), 0 < Kf → 0 < γ →
        (∑ x : α, PX x * f x = 0) → (∀ x : α, |f x| ≤ Kf) →
        (∑ y : β, PY PX W y * g y = 0) → (∑ y : β, PY PX W y * (g y) ^ 2 = 1) →
        (∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ) →
        ∀ (p : Fin M → ℝ), IsProb p →
          let joint1 (xy : (Fin M → α) × β) : ℝ :=
            (∏ i : Fin M, PX (xy.1 i)) * ∑ t : Fin M, p t * W (xy.1 t) xy.2
          let prod1 (xy : (Fin M → α) × β) : ℝ :=
            (∏ i : Fin M, PX (xy.1 i)) * PY PX W xy.2
          KL_nats joint1 prod1 ≥ (γ / Kf) ^ 2 / 2 * ∑ t : Fin M, (p t) ^ 2) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β] {M ℓ : ℕ}
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ), 0 < Kf → 0 < γ →
        (∑ x : α, PX x * f x = 0) → (∀ x : α, |f x| ≤ Kf) →
        (∑ y : β, PY PX W y * g y = 0) → (∑ y : β, PY PX W y * (g y) ^ 2 = 1) →
        (∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ) →
        ∀ (P_mask : (Fin ℓ → Fin M) → ℝ), IsProb P_mask →
          (∀ t, P_mask t ≠ 0 → Function.Injective t) →
          (∀ y : Fin ℓ → β,
            ∑ x : Fin M → α, jointLaw PX W P_mask (x, y) = ∏ j : Fin ℓ, PY PX W (y j)) ∧
          KL_nats (jointLaw PX W P_mask) (prodLaw PX W) ≥
            (γ / Kf) ^ 2 / 2 * ∑ j : Fin ℓ, ∑ t : Fin M, (margPos P_mask t j) ^ 2) ∧
  (∀ (h t0 N : ℕ), 0 < h →
      (1 / (h : ℝ)) * ∑ θ : Fin h,
        ((((t0 + N + θ.val) / h : ℕ) : ℝ) - (((t0 + θ.val) / h : ℕ) : ℝ) -
          (N : ℝ) / (h : ℝ)) ^ 2 ≤ 1 / 4) ∧
  (∀ (h j : ℕ) (a lam : ℝ), 1 ≤ h → 1 ≤ j → 0 < a → a < 1 → 1 < lam →
      ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2 ≥
        (1 - 1 / lam ^ 2) ^ 2 / ((h : ℝ) + 2 * lam * Real.sqrt (j : ℝ) / a)) ∧
  (∀ (p : ℤ → ℝ), (∀ k, 0 ≤ p k) → (∑' k : ℤ, p k = 1) →
      ∀ (V β : ℝ), 0 < β → Summable (fun k : ℤ => (k : ℝ) ^ 2 * p k) →
        (∑' k : ℤ, (k : ℝ) ^ 2 * p k ≤ V) →
        (∑' k : ℤ, if p k = 0 then 0 else -p k * Real.log (p k)) ≤
          β * V + Real.log (theta3 β)) ∧
  (∀ (a κ : ℝ), 0 < a → a < 1 → 0 < κ → κ ≤ 1 →
      let ch : ℝ := 3 / 5
      let K0 : ℝ := 40
      let β : ℝ := 3 / 20
      let ℓ : ℕ := Nat.ceil ((K0 / (κ ^ 2 * a)) ^ 2)
      let h : ℕ := Nat.ceil (ch * Real.sqrt (ℓ : ℝ) / a)
      let segGain : ℝ :=
        (κ ^ 2 / 2) * ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2
      let segEnt : ℝ := β * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β)
      a * ((segGain - segEnt) / (ℓ : ℝ)) ≥ κ ^ 4 * a ^ 3 / 800) ∧
  (∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq β]
      (PX : α → ℝ) (W : α → β → ℝ), IsProb PX → IsStoch W →
      ∀ (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ), 0 < Kf → 0 < γ →
        (∑ x : α, PX x * f x = 0) → (∀ x : α, |f x| ≤ Kf) →
        (∑ y : β, PY PX W y * g y = 0) → (∑ y : β, PY PX W y * (g y) ^ 2 = 1) →
        (∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ) →
        ∀ (a : ℝ), 0 < a → a < 1 →
          iidDelRate a PX W ≥ (γ / Kf) ^ 4 * a ^ 3 / 800) ∧
  (∀ (a : ℝ), 0 < a → a < 1 →
      iidDelRate a (bernDist (1 / 2)) idChannel ≥ a ^ 3 / 800)

end ShannonInvestigations.CubicDeletionRate
