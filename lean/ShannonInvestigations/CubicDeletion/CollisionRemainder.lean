import ShannonInvestigations.Statements.CubicDeletionRateStatement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Nat.Choose.Sum

/-!
# Pure-Discrete `ℓ²(ℤ)` Collision Remainder and Theorem D (`SI-07b`, Part 1)

Establishes the pure-discrete `ℓ²(ℤ)` transfer-operator primitives required for the
strictly sub-`1/4` upper-bound engine (`DiscreteSubQuarterEngineProp`):
1. `ℤ`-indexed infinite-sum helpers, Schur's test, and `ℓ²(ℤ)` Cauchy–Schwarz.
2. Exact properties and summability of `walkKernel`, `walkPow`, and `transferPowBin`,
   including the 1-line NegBin/walk spike bound `walkPow a aStar K d k ≤ a` (`K ≥ 1`)
   and `negbin_pmf_le_a`.
3. Exact binary eigenfunction `(P B r^|·|)(d) = Λ r^|d|`.
4. Global quartic `log cosh` lower bound `ln_cosh_quartic_lower`.
5. Exact exponential-tilt factorization (`exact_exp_tilt_factorization`) and `K`-step
   conjugation identities for `walkPow` and `transferPowBin`.
6. **Theorem D (Binary, pure algebraic induction, zero integrals):**
   `discrete_collision_remainder_identity_binary` and `discrete_collision_remainder_le_binary`.
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators
open Filter Set

/-! ### Part 1: `ℤ` Infinite-Sum Helpers, Geometric Sums, Cauchy–Schwarz, and Schur's Test -/

/-- Equivalence splitting `ℤ` into nonnegative integers (`Sum.inl n ↦ n`) and
negative integers (`Sum.inr n ↦ -(n + 1)`). -/
def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  invFun z :=
    if 0 ≤ z then Sum.inl z.toNat else Sum.inr ((-z - 1).toNat)
  left_inv s := by
    cases s with
    | inl n => simp
    | inr n =>
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
      congr 1
      omega
  right_inv z := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      omega
    · simp only [hz, ↓reduceIte]
      omega

lemma summable_int_iff (f : ℤ → ℝ) :
    Summable f ↔
      Summable (fun n : ℕ => f (n : ℤ)) ∧ Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) := by
  constructor
  · intro hf
    refine ⟨hf.comp_injective Nat.cast_injective, hf.comp_injective ?_⟩
    intro a b hab
    dsimp only at hab
    omega
  · rintro ⟨hp, hn⟩
    exact intSplitEquiv.summable_iff.mp (Summable.sum _ hp hn)

lemma tsum_int_split (f : ℤ → ℝ)
    (hp : Summable (fun n : ℕ => f (n : ℤ)))
    (hn : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) :
    ∑' z : ℤ, f z = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  rw [← intSplitEquiv.tsum_eq]
  exact (hp.hasSum.sum hn.hasSum).tsum_eq

lemma tsum_int_split_zero (f : ℤ → ℝ) (hf : Summable f) :
    ∑' z : ℤ, f z =
      f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have ⟨hp, hn⟩ := (summable_int_iff f).mp hf
  rw [tsum_int_split f hp hn, hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero]

lemma tsum_int_add_right (f : ℤ → ℝ) (c : ℤ) :
    ∑' x : ℤ, f (x + c) = ∑' x : ℤ, f x :=
  (Equiv.addRight c).tsum_eq f

lemma tsum_int_sub_right (f : ℤ → ℝ) (c : ℤ) :
    ∑' x : ℤ, f (x - c) = ∑' x : ℤ, f x :=
  (Equiv.subRight c).tsum_eq f

lemma tsum_int_sub_left (f : ℤ → ℝ) (c : ℤ) :
    ∑' x : ℤ, f (c - x) = ∑' x : ℤ, f x :=
  (Equiv.subLeft c).tsum_eq f

lemma tsum_int_neg (f : ℤ → ℝ) :
    ∑' x : ℤ, f (-x) = ∑' x : ℤ, f x :=
  (Equiv.neg ℤ).tsum_eq f

lemma summable_int_add_right_iff (f : ℤ → ℝ) (c : ℤ) :
    Summable (fun x : ℤ => f (x + c)) ↔ Summable f :=
  (Equiv.addRight c).summable_iff

lemma summable_int_sub_right_iff (f : ℤ → ℝ) (c : ℤ) :
    Summable (fun x : ℤ => f (x - c)) ↔ Summable f :=
  (Equiv.subRight c).summable_iff

lemma summable_int_sub_left_iff (f : ℤ → ℝ) (c : ℤ) :
    Summable (fun x : ℤ => f (c - x)) ↔ Summable f :=
  (Equiv.subLeft c).summable_iff

lemma summable_int_neg_iff (f : ℤ → ℝ) :
    Summable (fun x : ℤ => f (-x)) ↔ Summable f :=
  (Equiv.neg ℤ).summable_iff

lemma abs_tsum_le_tsum_abs {ι : Type*} {f : ι → ℝ} (hf : Summable (fun i => |f i|)) :
    |∑' i : ι, f i| ≤ ∑' i : ι, |f i| := by
  have hnorm : Summable (fun i => ‖f i‖) := by
    refine hf.congr fun i => ?_
    exact (Real.norm_eq_abs (f i)).symm
  have h := norm_tsum_le_tsum_norm hnorm
  rw [Real.norm_eq_abs] at h
  have heq : (fun i => ‖f i‖) = fun i => |f i| := funext fun i => Real.norm_eq_abs (f i)
  rwa [heq] at h

lemma summable_prod_swap {α β : Type*} {f : α → β → ℝ}
    (h : Summable (fun p : α × β => f p.1 p.2)) :
    Summable (fun p : β × α => f p.2 p.1) := by
  have := (Equiv.prodComm β α).summable_iff (f := fun p : α × β => f p.1 p.2)
  exact this.mpr h

lemma tsum_prod_swap {α β : Type*} (f : α → β → ℝ) :
    ∑' p : β × α, f p.2 p.1 = ∑' p : α × β, f p.1 p.2 :=
  (Equiv.prodComm β α).tsum_eq (fun p : α × β => f p.1 p.2)

lemma summable_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ (n + 1)) := by
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_left r
  refine h.congr fun n => ?_
  ring

lemma tsum_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
  have h : (fun n : ℕ => r ^ (n + 1)) = fun n : ℕ => r * r ^ n := by
    ext n; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

lemma summable_geom_int {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => r ^ k.natAbs) := by
  rw [summable_int_iff]
  constructor
  · exact (summable_geometric_of_lt_one hr0 hr1).congr fun n => by rw [Int.natAbs_natCast]
  · exact (summable_geom_succ hr0 hr1).congr fun n => by
      have : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [this]

lemma tsum_geom_int {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℤ, r ^ k.natAbs = (1 + r) / (1 - r) := by
  have hp : Summable (fun n : ℕ => r ^ (n : ℤ).natAbs) :=
    (summable_geometric_of_lt_one hr0 hr1).congr fun n => by rw [Int.natAbs_natCast]
  have hn : Summable (fun n : ℕ => r ^ (-((n + 1 : ℕ) : ℤ)).natAbs) :=
    (summable_geom_succ hr0 hr1).congr fun n => by
      have : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [this]
  rw [tsum_int_split (fun k : ℤ => r ^ k.natAbs) hp hn]
  have h1 : (∑' n : ℕ, r ^ (n : ℤ).natAbs) = (1 - r)⁻¹ := by
    have heq : (fun n : ℕ => r ^ (n : ℤ).natAbs) = fun n => r ^ n := by
      ext n; rw [Int.natAbs_natCast]
    rw [heq, tsum_geometric_of_lt_one hr0 hr1]
  have h2 : (∑' n : ℕ, r ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = r / (1 - r) := by
    have heq : (fun n : ℕ => r ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = fun n => r ^ (n + 1) := by
      ext n
      have h : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [h]
    rw [heq, tsum_geom_succ hr0 hr1]
  rw [h1, h2]
  have hne : 1 - r ≠ 0 := by linarith
  field_simp [hne]

lemma summable_weighted_geom_int {r θ : ℝ}
    (h1 : r ^ 2 * Real.exp (-θ) < 1) (h2 : r ^ 2 * Real.exp θ < 1) :
    Summable (fun k : ℤ => r ^ (2 * k.natAbs) * Real.exp (-(θ * (k : ℝ)))) := by
  rw [summable_int_iff]
  have hq1_0 : 0 ≤ r ^ 2 * Real.exp (-θ) := by positivity
  have hq2_0 : 0 ≤ r ^ 2 * Real.exp θ := by positivity
  constructor
  · refine (summable_geometric_of_lt_one hq1_0 h1).congr fun n => ?_
    rw [Int.natAbs_natCast, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  · refine (summable_geom_succ hq2_0 h2).congr fun n => ?_
    have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    rw [habs, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring

lemma tsum_weighted_geom_int {r θ : ℝ}
    (h1 : r ^ 2 * Real.exp (-θ) < 1) (h2 : r ^ 2 * Real.exp θ < 1) :
    ∑' k : ℤ, r ^ (2 * k.natAbs) * Real.exp (-(θ * (k : ℝ))) =
      1 / (1 - r ^ 2 * Real.exp (-θ)) +
        (r ^ 2 * Real.exp θ) / (1 - r ^ 2 * Real.exp θ) := by
  have hq1_0 : 0 ≤ r ^ 2 * Real.exp (-θ) := by positivity
  have hq2_0 : 0 ≤ r ^ 2 * Real.exp θ := by positivity
  have hs := (summable_int_iff _).mp (summable_weighted_geom_int h1 h2)
  rw [tsum_int_split (fun k : ℤ => r ^ (2 * k.natAbs) * Real.exp (-(θ * (k : ℝ)))) hs.1 hs.2]
  have hp : (∑' n : ℕ, r ^ (2 * (n : ℤ).natAbs) * Real.exp (-(θ * ((n : ℤ) : ℝ)))) =
      1 / (1 - r ^ 2 * Real.exp (-θ)) := by
    have heq : (fun n : ℕ => r ^ (2 * (n : ℤ).natAbs) * Real.exp (-(θ * ((n : ℤ) : ℝ)))) =
        fun n : ℕ => (r ^ 2 * Real.exp (-θ)) ^ n := by
      ext n
      rw [Int.natAbs_natCast, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    rw [heq, tsum_geometric_of_lt_one hq1_0 h1, one_div]
  have hn : (∑' n : ℕ, r ^ (2 * (-((n + 1 : ℕ) : ℤ)).natAbs) *
        Real.exp (-(θ * (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)))) =
      (r ^ 2 * Real.exp θ) / (1 - r ^ 2 * Real.exp θ) := by
    have heq : (fun n : ℕ => r ^ (2 * (-((n + 1 : ℕ) : ℤ)).natAbs) *
          Real.exp (-(θ * (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)))) =
        fun n : ℕ => (r ^ 2 * Real.exp θ) ^ (n + 1) := by
      ext n
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [habs, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    rw [heq, tsum_geom_succ hq2_0 h2]
  rw [hp, hn]

/-- Product-summability helper for nonnegative functions on `α × β`. -/
lemma summable_uncurry_of_nonneg {α β : Type*} {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b)
    (hrow : ∀ a, Summable (fun b => f a b))
    (houter : Summable (fun a => ∑' b, f a b)) :
    Summable (Function.uncurry f) := by
  change Summable (fun p : α × β => f p.1 p.2)
  rw [summable_prod_of_nonneg (fun p => hf0 p.1 p.2)]
  exact ⟨hrow, houter⟩

lemma tsum_comm_of_nonneg {α β : Type*} {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b)
    (hrow : ∀ a, Summable (fun b => f a b))
    (houter : Summable (fun a => ∑' b, f a b)) :
    ∑' a, ∑' b, f a b = ∑' b, ∑' a, f a b :=
  (summable_uncurry_of_nonneg hf0 hrow houter).tsum_comm.symm

/-- Elementary `ℓ²` inner-product summability and Cauchy–Schwarz inequality on any type `ι`. -/
lemma l2_mul_abs_summable {ι : Type*} {u v : ι → ℝ}
    (hu : Summable (fun i => (u i) ^ 2)) (hv : Summable (fun i => (v i) ^ 2)) :
    Summable (fun i => |u i * v i|) := by
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
    ((hu.add hv).mul_left (1 / 2 : ℝ))
  have hsq : 0 ≤ (|u i| - |v i|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  nlinarith [sq_abs (u i), sq_abs (v i)]

lemma l2_mul_summable {ι : Type*} {u v : ι → ℝ}
    (hu : Summable (fun i => (u i) ^ 2)) (hv : Summable (fun i => (v i) ^ 2)) :
    Summable (fun i => u i * v i) :=
  (l2_mul_abs_summable hu hv).of_abs

lemma l2_cauchy_schwarz {ι : Type*} {u v : ι → ℝ}
    (hu : Summable (fun i => (u i) ^ 2)) (hv : Summable (fun i => (v i) ^ 2)) :
    ∑' i, |u i * v i| ≤ Real.sqrt (∑' i, (u i) ^ 2) * Real.sqrt (∑' i, (v i) ^ 2) := by
  set U := ∑' i, (u i) ^ 2
  set V := ∑' i, (v i) ^ 2
  have hU0 : 0 ≤ U := tsum_nonneg fun i => sq_nonneg (u i)
  have hV0 : 0 ≤ V := tsum_nonneg fun i => sq_nonneg (v i)
  have habs := l2_mul_abs_summable hu hv
  have hbound : ∀ t : ℝ, 0 < t → ∑' i, |u i * v i| ≤ (t / 2) * U + (1 / (2 * t)) * V := by
    intro t ht
    have hsum_rhs : Summable (fun i => (t / 2) * (u i) ^ 2 + (1 / (2 * t)) * (v i) ^ 2) :=
      (hu.mul_left (t / 2)).add (hv.mul_left (1 / (2 * t)))
    calc ∑' i, |u i * v i|
        ≤ ∑' i, ((t / 2) * (u i) ^ 2 + (1 / (2 * t)) * (v i) ^ 2) := by
          refine habs.tsum_le_tsum (fun i => ?_) hsum_rhs
          have hsq : 0 ≤ (t * |u i| - |v i|) ^ 2 := sq_nonneg _
          rw [abs_mul]
          have h1 : 2 * t * (|u i| * |v i|) ≤ t ^ 2 * (u i) ^ 2 + (v i) ^ 2 := by
            nlinarith [sq_abs (u i), sq_abs (v i)]
          have h2 : |u i| * |v i| ≤ (t ^ 2 * (u i) ^ 2 + (v i) ^ 2) / (2 * t) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc |u i| * |v i|
              ≤ (t ^ 2 * (u i) ^ 2 + (v i) ^ 2) / (2 * t) := h2
            _ = (t / 2) * (u i) ^ 2 + (1 / (2 * t)) * (v i) ^ 2 := by
              field_simp [ht.ne']
      _ = (t / 2) * U + (1 / (2 * t)) * V := by
          rw [Summable.tsum_add (hu.mul_left _) (hv.mul_left _), tsum_mul_left, tsum_mul_left]
  by_cases hUpos : U = 0
  · have hzero : ∀ i, u i = 0 := by
      intro i
      have hle : (u i) ^ 2 ≤ U := by
        simpa using hu.sum_le_tsum {i} (fun j _ => sq_nonneg (u j))
      rw [hUpos] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [hzero, hUpos]
  · by_cases hVpos : V = 0
    · have hzero : ∀ i, v i = 0 := by
        intro i
        have hle : (v i) ^ 2 ≤ V := by
          simpa using hv.sum_le_tsum {i} (fun j _ => sq_nonneg (v j))
        rw [hVpos] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hzero, hVpos]
    · have hUgt : 0 < U := lt_of_le_of_ne hU0 (Ne.symm hUpos)
      have hVgt : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hVpos)
      set t := Real.sqrt V / Real.sqrt U
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hVgt) (Real.sqrt_pos.mpr hUgt)
      have h := hbound t ht
      have hsqU : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU0
      have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV0
      have hU_ne : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hUgt).ne'
      have hV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hVgt).ne'
      have hsimp : (t / 2) * U + (1 / (2 * t)) * V = Real.sqrt U * Real.sqrt V := by
        simp only [t]
        field_simp [hU_ne, hV_ne]
        nlinarith [hsqU, hsqV]
      linarith

lemma l2_inner_abs_le {ι : Type*} {u v : ι → ℝ}
    (hu : Summable (fun i => (u i) ^ 2)) (hv : Summable (fun i => (v i) ^ 2)) :
    |∑' i, u i * v i| ≤ Real.sqrt (∑' i, (u i) ^ 2) * Real.sqrt (∑' i, (v i) ^ 2) :=
  (abs_tsum_le_tsum_abs (l2_mul_abs_summable hu hv)).trans (l2_cauchy_schwarz hu hv)

/-- Schur's test for a nonnegative kernel `M : ℤ → ℤ → ℝ` with uniformly bounded row and column sums. -/
lemma schur_test_abs_summable {M : ℤ → ℤ → ℝ} {R C : ℝ}
    (hM0 : ∀ d k, 0 ≤ M d k)
    (hrow_s : ∀ d, Summable (fun k => M d k))
    (hrow : ∀ d, ∑' k, M d k ≤ R)
    (hcol_s : ∀ k, Summable (fun d => M d k))
    (hcol : ∀ k, ∑' d, M d k ≤ C)
    {f g : ℤ → ℝ}
    (hf : Summable (fun d => (f d) ^ 2)) (hg : Summable (fun k => (g k) ^ 2)) :
    Summable (fun p : ℤ × ℤ => |f p.1 * M p.1 p.2 * g p.2|) := by
  have h1 : Summable (fun p : ℤ × ℤ => (f p.1) ^ 2 * M p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (hM0 p.1 p.2))]
    refine ⟨fun d => (hrow_s d).mul_left ((f d) ^ 2), ?_⟩
    refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hM0 d k))
      (fun d => ?_) (hf.mul_left R)
    dsimp only
    rw [tsum_mul_left]
    calc (f d) ^ 2 * ∑' k, M d k ≤ (f d) ^ 2 * R :=
          mul_le_mul_of_nonneg_left (hrow d) (sq_nonneg _)
      _ = R * (f d) ^ 2 := mul_comm _ _
  have h2_swap : Summable (fun p : ℤ × ℤ => M p.2 p.1 * (g p.1) ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (hM0 p.2 p.1) (sq_nonneg _))]
    refine ⟨fun k => (hcol_s k).mul_right ((g k) ^ 2), ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun d => mul_nonneg (hM0 d k) (sq_nonneg _))
      (fun k => ?_) (hg.mul_left C)
    dsimp only
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)
  have h2 : Summable (fun p : ℤ × ℤ => M p.1 p.2 * (g p.2) ^ 2) :=
    summable_prod_swap (f := fun k d => M d k * (g k) ^ 2) h2_swap
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  have hM := hM0 p.1 p.2
  have hsq : 0 ≤ (|f p.1| - |g p.2|) ^ 2 := sq_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hM]
  have hfg : |f p.1| * |g p.2| ≤ (1 / 2 : ℝ) * ((f p.1) ^ 2 + (g p.2) ^ 2) := by
    nlinarith [sq_abs (f p.1), sq_abs (g p.2)]
  have := mul_le_mul_of_nonneg_right hfg hM
  linarith

lemma schur_test_kernel {M : ℤ → ℤ → ℝ} {R C : ℝ}
    (hM0 : ∀ d k, 0 ≤ M d k)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hrow_s : ∀ d, Summable (fun k => M d k))
    (hrow : ∀ d, ∑' k, M d k ≤ R)
    (hcol_s : ∀ k, Summable (fun d => M d k))
    (hcol : ∀ k, ∑' d, M d k ≤ C)
    {f g : ℤ → ℝ}
    (hf : Summable (fun d => (f d) ^ 2)) (hg : Summable (fun k => (g k) ^ 2)) :
    ∑' d : ℤ, ∑' k : ℤ, |f d| * M d k * |g k| ≤
      Real.sqrt (R * C) * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by
  have habs_p := schur_test_abs_summable hM0 hrow_s hrow hcol_s hcol hf hg
  have habs_p' : Summable (fun p : ℤ × ℤ => |f p.1| * M p.1 p.2 * |g p.2|) := by
    refine habs_p.congr fun p => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hM0 p.1 p.2)]
  set F := ∑' d, (f d) ^ 2
  set G := ∑' k, (g k) ^ 2
  have hF0 : 0 ≤ F := tsum_nonneg fun d => sq_nonneg _
  have hG0 : 0 ≤ G := tsum_nonneg fun k => sq_nonneg _
  have h1 : Summable (fun p : ℤ × ℤ => (f p.1) ^ 2 * M p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (hM0 p.1 p.2))]
    refine ⟨fun d => (hrow_s d).mul_left ((f d) ^ 2), ?_⟩
    refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hM0 d k))
      (fun d => ?_) (hf.mul_left R)
    dsimp only
    rw [tsum_mul_left]
    nlinarith [hrow d, sq_nonneg (f d)]
  have h2_swap : Summable (fun p : ℤ × ℤ => M p.2 p.1 * (g p.1) ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (hM0 p.2 p.1) (sq_nonneg _))]
    refine ⟨fun k => (hcol_s k).mul_right ((g k) ^ 2), ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun d => mul_nonneg (hM0 d k) (sq_nonneg _))
      (fun k => ?_) (hg.mul_left C)
    dsimp only
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)
  have h2 : Summable (fun p : ℤ × ℤ => M p.1 p.2 * (g p.2) ^ 2) :=
    summable_prod_swap (f := fun k d => M d k * (g k) ^ 2) h2_swap
  have h1_sum : ∑' p : ℤ × ℤ, (f p.1) ^ 2 * M p.1 p.2 ≤ R * F := by
    rw [h1.tsum_prod]
    calc ∑' d : ℤ, ∑' k : ℤ, (f d) ^ 2 * M d k
        = ∑' d : ℤ, (f d) ^ 2 * ∑' k : ℤ, M d k := by
          congr 1; ext d; exact tsum_mul_left
      _ ≤ ∑' d : ℤ, R * (f d) ^ 2 := by
          refine Summable.tsum_le_tsum (fun d => ?_) ?_ (hf.mul_left R)
          · nlinarith [hrow d, sq_nonneg (f d)]
          · exact Summable.of_nonneg_of_le
              (fun d => mul_nonneg (sq_nonneg _) (tsum_nonneg fun k => hM0 d k))
              (fun d => by nlinarith [hrow d, sq_nonneg (f d)]) (hf.mul_left R)
      _ = R * F := tsum_mul_left
  have h2_sum : ∑' p : ℤ × ℤ, M p.1 p.2 * (g p.2) ^ 2 ≤ C * G := by
    rw [tsum_prod_swap (f := fun k d => M d k * (g k) ^ 2), h2_swap.tsum_prod]
    calc ∑' k : ℤ, ∑' d : ℤ, M d k * (g k) ^ 2
        = ∑' k : ℤ, (∑' d : ℤ, M d k) * (g k) ^ 2 := by
          congr 1; ext k; exact tsum_mul_right
      _ ≤ ∑' k : ℤ, C * (g k) ^ 2 := by
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hg.mul_left C)
          · exact mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)
          · exact Summable.of_nonneg_of_le
              (fun k => mul_nonneg (tsum_nonneg fun d => hM0 d k) (sq_nonneg _))
              (fun k => mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)) (hg.mul_left C)
      _ = C * G := tsum_mul_left
  have hparam : ∀ t : ℝ, 0 < t →
      ∑' d : ℤ, ∑' k : ℤ, |f d| * M d k * |g k| ≤ (t / 2) * (R * F) + (1 / (2 * t)) * (C * G) := by
    intro t ht
    rw [← habs_p'.tsum_prod]
    have hsum_rhs := (h1.mul_left (t / 2)).add (h2.mul_left (1 / (2 * t)))
    calc ∑' p : ℤ × ℤ, |f p.1| * M p.1 p.2 * |g p.2|
        ≤ ∑' p : ℤ × ℤ, ((t / 2) * ((f p.1) ^ 2 * M p.1 p.2) +
            (1 / (2 * t)) * (M p.1 p.2 * (g p.2) ^ 2)) := by
          refine habs_p'.tsum_le_tsum (fun p => ?_) hsum_rhs
          have hM := hM0 p.1 p.2
          have hsq : 0 ≤ (t * |f p.1| - |g p.2|) ^ 2 := sq_nonneg _
          have hfg : |f p.1| * |g p.2| ≤ (t / 2) * (f p.1) ^ 2 + (1 / (2 * t)) * (g p.2) ^ 2 := by
            have hlt : 2 * t * (|f p.1| * |g p.2|) ≤ t ^ 2 * (f p.1) ^ 2 + (g p.2) ^ 2 := by
              nlinarith [sq_abs (f p.1), sq_abs (g p.2)]
            have hdiv : |f p.1| * |g p.2| ≤ (t ^ 2 * (f p.1) ^ 2 + (g p.2) ^ 2) / (2 * t) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            calc |f p.1| * |g p.2|
                ≤ (t ^ 2 * (f p.1) ^ 2 + (g p.2) ^ 2) / (2 * t) := hdiv
              _ = (t / 2) * (f p.1) ^ 2 + (1 / (2 * t)) * (g p.2) ^ 2 := by field_simp [ht.ne']
          have := mul_le_mul_of_nonneg_right hfg hM
          linarith
      _ = (t / 2) * (∑' p : ℤ × ℤ, (f p.1) ^ 2 * M p.1 p.2) +
            (1 / (2 * t)) * (∑' p : ℤ × ℤ, M p.1 p.2 * (g p.2) ^ 2) := by
          rw [Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ (t / 2) * (R * F) + (1 / (2 * t)) * (C * G) := by
          gcongr
  set A := R * F
  set B := C * G
  have hA0 : 0 ≤ A := mul_nonneg hR0 hF0
  have hB0 : 0 ≤ B := mul_nonneg hC0 hG0
  have hsqrt : Real.sqrt A * Real.sqrt B = Real.sqrt (R * C) * Real.sqrt F * Real.sqrt G := by
    rw [Real.sqrt_mul hR0 F, Real.sqrt_mul hC0 G, Real.sqrt_mul hR0 C]
    ring
  rw [← hsqrt]
  by_cases hA : A = 0
  · rw [hA, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set S := ∑' d : ℤ, ∑' k : ℤ, |f d| * M d k * |g k|
    have hS : 0 < S := hlt
    have h := hparam ((B + 1) / S) (by positivity)
    rw [hA, mul_zero, zero_add] at h
    have h1' : (1 / (2 * ((B + 1) / S))) * B = S * B / (2 * (B + 1)) := by
      field_simp [hS.ne', (show B + 1 ≠ 0 by linarith)]
    rw [h1'] at h
    have h2' : S * B / (2 * (B + 1)) < S := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · by_cases hB : B = 0
    · rw [hB, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set S := ∑' d : ℤ, ∑' k : ℤ, |f d| * M d k * |g k|
      have hS : 0 < S := hlt
      have h := hparam (S / (A + 1)) (by positivity)
      rw [hB, mul_zero, add_zero] at h
      have h2' : (S / (A + 1) / 2) * A < S := by
        have hpos : (0 : ℝ) < 2 * (A + 1) := by linarith
        have heq : (S / (A + 1) / 2) * A = S * A / (2 * (A + 1)) := by field_simp
        rw [heq, div_lt_iff₀ hpos]
        nlinarith
      linarith
    · have hAgt : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBgt : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      set t := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBgt) (Real.sqrt_pos.mpr hAgt)
      have h := hparam t ht
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0
      have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAgt).ne'
      have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBgt).ne'
      have hsimp : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
        simp only [t]
        field_simp [hA_ne, hB_ne]
        nlinarith [hsqA, hsqB]
      linarith

lemma schur_test_bilinear {M : ℤ → ℤ → ℝ} {R C : ℝ}
    (hM0 : ∀ d k, 0 ≤ M d k)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hrow_s : ∀ d, Summable (fun k => M d k))
    (hrow : ∀ d, ∑' k, M d k ≤ R)
    (hcol_s : ∀ k, Summable (fun d => M d k))
    (hcol : ∀ k, ∑' d, M d k ≤ C)
    {f g : ℤ → ℝ}
    (hf : Summable (fun d => (f d) ^ 2)) (hg : Summable (fun k => (g k) ^ 2)) :
    |∑' d : ℤ, ∑' k : ℤ, f d * M d k * g k| ≤
      Real.sqrt (R * C) * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by
  have habs_p := schur_test_abs_summable hM0 hrow_s hrow hcol_s hcol hf hg
  have habs_p' : Summable (fun p : ℤ × ℤ => |f p.1| * M p.1 p.2 * |g p.2|) :=
    habs_p.congr fun p => by rw [abs_mul, abs_mul, abs_of_nonneg (hM0 p.1 p.2)]
  have hprod_split := (summable_prod_of_nonneg (fun p : ℤ × ℤ =>
    mul_nonneg (mul_nonneg (abs_nonneg (f p.1)) (hM0 p.1 p.2)) (abs_nonneg (g p.2)))).mp habs_p'
  have hrow_abs : ∀ d : ℤ, Summable (fun k : ℤ => |f d * M d k * g k|) := fun d =>
    (hprod_split.1 d).congr fun k => by rw [abs_mul, abs_mul, abs_of_nonneg (hM0 d k)]
  have houter_abs : Summable (fun d : ℤ => |∑' k : ℤ, f d * M d k * g k|) := by
    refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => ?_) hprod_split.2
    calc |∑' k, f d * M d k * g k|
        ≤ ∑' k, |f d * M d k * g k| := abs_tsum_le_tsum_abs (hrow_abs d)
      _ = ∑' k, |f d| * M d k * |g k| := by
          congr 1; ext k; rw [abs_mul, abs_mul, abs_of_nonneg (hM0 d k)]
  calc |∑' d : ℤ, ∑' k : ℤ, f d * M d k * g k|
      ≤ ∑' d : ℤ, |∑' k : ℤ, f d * M d k * g k| := abs_tsum_le_tsum_abs houter_abs
    _ ≤ ∑' d : ℤ, ∑' k : ℤ, |f d| * M d k * |g k| := by
        refine houter_abs.tsum_le_tsum (fun d => ?_) hprod_split.2
        calc |∑' k, f d * M d k * g k|
            ≤ ∑' k, |f d * M d k * g k| := abs_tsum_le_tsum_abs (hrow_abs d)
          _ = ∑' k, |f d| * M d k * |g k| := by
              congr 1; ext k; rw [abs_mul, abs_mul, abs_of_nonneg (hM0 d k)]
    _ ≤ Real.sqrt (R * C) * Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) :=
        schur_test_kernel hM0 hR0 hC0 hrow_s hrow hcol_s hcol hf hg

/-! ### Part 2: `walkKernel`, `walkPow`, `transferPowBin`, and Spike Bounds -/

lemma walkKernel_pos {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (d k : ℤ) :
    0 < walkKernel a aStar d k := by
  unfold walkKernel
  have hρ : 0 < 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hρs : 0 < 1 - aStar := by linarith
  have hρs1 : 1 - aStar < 1 := by linarith
  have hden : 0 < 1 - (1 - a) * (1 - aStar) := by nlinarith
  have hpow : 0 < (if k ≤ d then (1 - a) ^ (d - k).natAbs else (1 - aStar) ^ (k - d).natAbs) := by
    split_ifs <;> positivity
  exact mul_pos (div_pos (mul_pos ha0 hs0) hden) hpow

lemma walkKernel_nonneg {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (d k : ℤ) :
    0 ≤ walkKernel a aStar d k :=
  (walkKernel_pos ha0 ha1 hs0 hs1 d k).le

lemma walkKernel_shift (a aStar : ℝ) (d k : ℤ) :
    walkKernel a aStar d k = walkKernel a aStar (d - k) 0 := by
  unfold walkKernel
  have hcond : (k ≤ d) ↔ ((0 : ℤ) ≤ d - k) := by omega
  have habs1 : (d - k).natAbs = (d - k - 0).natAbs := by simp
  have habs2 : (k - d).natAbs = (0 - (d - k)).natAbs := by
    congr 1; ring
  simp only [hcond, habs1, habs2]

lemma walkKernel_transpose (a aStar : ℝ) (d k : ℤ) :
    walkKernel a aStar d k = walkKernel aStar a k d := by
  unfold walkKernel
  dsimp only
  have hpref : a * aStar / (1 - (1 - a) * (1 - aStar)) =
      aStar * a / (1 - (1 - aStar) * (1 - a)) := by ring
  rw [hpref]
  congr 1
  by_cases h : k < d
  · have h1 : k ≤ d := h.le
    have h2 : ¬ d ≤ k := not_le.mpr h
    simp [h1, h2]
  · by_cases heq : k = d
    · subst heq; simp
    · have h1 : ¬ k ≤ d := fun hle => h (lt_of_le_of_ne hle heq)
      have h2 : d ≤ k := le_of_not_ge h1
      simp [h1, h2]

lemma walkKernel_symm (a : ℝ) (d k : ℤ) :
    walkKernel a a d k = walkKernel a a k d :=
  walkKernel_transpose a a d k

lemma walkKernel_diag_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d k : ℤ) :
    walkKernel a a d k = (a / (2 - a)) * (1 - a) ^ (d - k).natAbs := by
  unfold walkKernel
  dsimp only
  have hden : 1 - (1 - a) * (1 - a) = a * (2 - a) := by ring
  have h2a : (2 - a : ℝ) ≠ 0 := by linarith
  have hpref : a * a / (1 - (1 - a) * (1 - a)) = a / (2 - a) := by
    rw [hden]; field_simp [ha0.ne', h2a]
  rw [hpref]
  congr 1
  split_ifs with h
  · rfl
  · congr 1
    rw [← Int.natAbs_neg]
    congr 1; ring

lemma walkKernel_neg_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d k : ℤ) :
    walkKernel a a (-d) (-k) = walkKernel a a d k := by
  rw [walkKernel_diag_formula ha0 ha1, walkKernel_diag_formula ha0 ha1]
  congr 2
  rw [← Int.natAbs_neg]
  congr 1; ring

lemma walkKernel_le_a {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (d k : ℤ) :
    walkKernel a aStar d k ≤ a := by
  unfold walkKernel
  dsimp only
  have hρ0 : 0 ≤ 1 - a := by linarith
  have hρ1 : 1 - a ≤ 1 := by linarith
  have hρs0 : 0 ≤ 1 - aStar := by linarith
  have hρs1 : 1 - aStar ≤ 1 := by linarith
  have hden : 0 < 1 - (1 - a) * (1 - aStar) := by nlinarith
  have hpow : (if k ≤ d then (1 - a) ^ (d - k).natAbs else (1 - aStar) ^ (k - d).natAbs) ≤ 1 := by
    split_ifs
    · exact pow_le_one₀ hρ0 hρ1
    · exact pow_le_one₀ hρs0 hρs1
  have hpref : a * aStar / (1 - (1 - a) * (1 - aStar)) ≤ a := by
    rw [div_le_iff₀ hden]
    have hdiff : a * (1 - (1 - a) * (1 - aStar)) - a * aStar = a ^ 2 * (1 - aStar) := by ring
    have hnn : 0 ≤ a ^ 2 * (1 - aStar) := by positivity
    linarith
  calc a * aStar / (1 - (1 - a) * (1 - aStar)) *
        (if k ≤ d then (1 - a) ^ (d - k).natAbs else (1 - aStar) ^ (k - d).natAbs)
      ≤ a * aStar / (1 - (1 - a) * (1 - aStar)) * 1 :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (mul_nonneg ha0.le hs0.le) hden.le)
    _ ≤ a := by linarith

lemma walkKernel_summable_right {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (d : ℤ) :
    Summable (fun k : ℤ => walkKernel a aStar d k) := by
  have hshift : (fun k : ℤ => walkKernel a aStar d k) =
      fun k : ℤ => walkKernel a aStar (d - k) 0 := funext (walkKernel_shift a aStar d)
  rw [hshift, summable_int_sub_left_iff (fun y => walkKernel a aStar y 0) d, summable_int_iff]
  have hρ0 : 0 ≤ 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hρs0 : 0 ≤ 1 - aStar := by linarith
  have hρs1 : 1 - aStar < 1 := by linarith
  constructor
  · have h : (fun n : ℕ => walkKernel a aStar (n : ℤ) 0) =
        fun n : ℕ => (a * aStar / (1 - (1 - a) * (1 - aStar))) * (1 - a) ^ n := by
      ext n
      unfold walkKernel; dsimp only
      simp
    rw [h]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  · have h : (fun n : ℕ => walkKernel a aStar (-((n + 1 : ℕ) : ℤ)) 0) =
        fun n : ℕ => (a * aStar / (1 - (1 - a) * (1 - aStar))) * (1 - aStar) ^ (n + 1) := by
      ext n
      unfold walkKernel; dsimp only
      have hneg : ¬ ((0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ)) := by omega
      have habs : ((0 : ℤ) - -((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      simp only [hneg, ↓reduceIte, habs]
    rw [h]
    exact (summable_geom_succ hρs0 hρs1).mul_left _

lemma walkKernel_row_sum {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (d : ℤ) :
    ∑' k : ℤ, walkKernel a aStar d k = 1 := by
  have hshift : (fun k : ℤ => walkKernel a aStar d k) =
      fun k : ℤ => walkKernel a aStar (d - k) 0 := funext (walkKernel_shift a aStar d)
  rw [hshift, tsum_int_sub_left (fun y => walkKernel a aStar y 0) d]
  have hs := (summable_int_iff (fun y => walkKernel a aStar y 0)).mp (by
    have := walkKernel_summable_right ha0 ha1 hs0 hs1 0
    have heq : (fun k : ℤ => walkKernel a aStar 0 k) =
        fun k : ℤ => walkKernel a aStar (-k) 0 := by
      ext k; rw [walkKernel_shift]; simp
    rw [heq, summable_int_neg_iff (fun y => walkKernel a aStar y 0)] at this
    exact this)
  rw [tsum_int_split (fun y => walkKernel a aStar y 0) hs.1 hs.2]
  have hρ0 : 0 ≤ 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hρs0 : 0 ≤ 1 - aStar := by linarith
  have hρs1 : 1 - aStar < 1 := by linarith
  have hp : (∑' n : ℕ, walkKernel a aStar (n : ℤ) 0) =
      (a * aStar / (1 - (1 - a) * (1 - aStar))) * (1 - (1 - a))⁻¹ := by
    have h : (fun n : ℕ => walkKernel a aStar (n : ℤ) 0) =
        fun n : ℕ => (a * aStar / (1 - (1 - a) * (1 - aStar))) * (1 - a) ^ n := by
      ext n; unfold walkKernel; dsimp only; simp
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
  have hn : (∑' n : ℕ, walkKernel a aStar (-((n + 1 : ℕ) : ℤ)) 0) =
      (a * aStar / (1 - (1 - a) * (1 - aStar))) * ((1 - aStar) / (1 - (1 - aStar))) := by
    have h : (fun n : ℕ => walkKernel a aStar (-((n + 1 : ℕ) : ℤ)) 0) =
        fun n : ℕ => (a * aStar / (1 - (1 - a) * (1 - aStar))) * (1 - aStar) ^ (n + 1) := by
      ext n; unfold walkKernel; dsimp only
      have hneg : ¬ ((0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ)) := by omega
      have habs : ((0 : ℤ) - -((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      simp only [hneg, ↓reduceIte, habs]
    rw [h, tsum_mul_left, tsum_geom_succ hρs0 hρs1]
  rw [hp, hn]
  have hden : (1 - (1 - a) * (1 - aStar) : ℝ) ≠ 0 := by nlinarith
  field_simp [ha0.ne', hs0.ne', hden]
  ring

lemma walkKernel_summable_left {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (k : ℤ) :
    Summable (fun d : ℤ => walkKernel a aStar d k) := by
  have heq : (fun d : ℤ => walkKernel a aStar d k) = fun d : ℤ => walkKernel aStar a k d :=
    funext fun d => walkKernel_transpose a aStar d k
  rw [heq]
  exact walkKernel_summable_right hs0 hs1 ha0 ha1 k

lemma walkKernel_col_sum {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (k : ℤ) :
    ∑' d : ℤ, walkKernel a aStar d k = 1 := by
  have heq : (fun d : ℤ => walkKernel a aStar d k) = fun d : ℤ => walkKernel aStar a k d :=
    funext fun d => walkKernel_transpose a aStar d k
  rw [heq]
  exact walkKernel_row_sum hs0 hs1 ha0 ha1 k

lemma walkPow_nonneg_le_one {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (K : ℕ) (d k : ℤ), 0 ≤ walkPow a aStar K d k ∧ walkPow a aStar K d k ≤ 1
  | 0, d, k => by
    simp only [walkPow]
    split_ifs <;> norm_num
  | K + 1, d, k => by
    simp only [walkPow]
    have hih := walkPow_nonneg_le_one ha0 ha1 hs0 hs1 K
    have hs : Summable (fun x : ℤ => walkKernel a aStar d x * walkPow a aStar K x k) := by
      refine Summable.of_nonneg_of_le
        (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x) (hih x k).1)
        (fun x => ?_) (walkKernel_summable_right ha0 ha1 hs0 hs1 d)
      calc walkKernel a aStar d x * walkPow a aStar K x k
          ≤ walkKernel a aStar d x * 1 :=
            mul_le_mul_of_nonneg_left (hih x k).2 (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
        _ = walkKernel a aStar d x := mul_one _
    refine ⟨tsum_nonneg fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x) (hih x k).1, ?_⟩
    calc ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar K x k
        ≤ ∑' x : ℤ, walkKernel a aStar d x :=
          hs.tsum_le_tsum (fun x => by
            calc walkKernel a aStar d x * walkPow a aStar K x k
                ≤ walkKernel a aStar d x * 1 :=
                  mul_le_mul_of_nonneg_left (hih x k).2 (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
              _ = walkKernel a aStar d x := mul_one _)
            (walkKernel_summable_right ha0 ha1 hs0 hs1 d)
      _ = 1 := walkKernel_row_sum ha0 ha1 hs0 hs1 d

lemma walkPow_nonneg {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d k : ℤ) :
    0 ≤ walkPow a aStar K d k :=
  (walkPow_nonneg_le_one ha0 ha1 hs0 hs1 K d k).1

lemma walkPow_le_one {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d k : ℤ) :
    walkPow a aStar K d k ≤ 1 :=
  (walkPow_nonneg_le_one ha0 ha1 hs0 hs1 K d k).2

lemma walkPow_one (a aStar : ℝ) (d k : ℤ) :
    walkPow a aStar 1 d k = walkKernel a aStar d k := by
  simp only [walkPow]
  have h : (fun x : ℤ => walkKernel a aStar d x * (if x = k then (1 : ℝ) else 0)) =
      fun x : ℤ => if x = k then walkKernel a aStar d x else 0 := by
    ext x; split_ifs <;> simp
  rw [h, tsum_ite_eq]

lemma walkPow_le_a {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (K : ℕ), 1 ≤ K → ∀ (d k : ℤ), walkPow a aStar K d k ≤ a
  | 0, hK, _, _ => by omega
  | 1, _, d, k => by
    rw [walkPow_one]
    exact walkKernel_le_a ha0 ha1 hs0 hs1 d k
  | K + 2, _, d, k => by
    have hih := walkPow_le_a ha0 ha1 hs0 hs1 (K + 1) (by omega)
    simp only [walkPow]
    have hbound : ∀ x : ℤ, walkKernel a aStar d x * walkPow a aStar (K + 1) x k ≤
        walkKernel a aStar d x * a := fun x =>
      mul_le_mul_of_nonneg_left (hih x k) (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
    have hs : Summable (fun x : ℤ => walkKernel a aStar d x * walkPow a aStar (K + 1) x k) :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
          (walkPow_nonneg ha0 ha1 hs0 hs1 (K + 1) x k))
        hbound ((walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_right a)
    calc ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar (K + 1) x k
        ≤ ∑' x : ℤ, walkKernel a aStar d x * a :=
          hs.tsum_le_tsum hbound ((walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_right a)
      _ = (∑' x : ℤ, walkKernel a aStar d x) * a := tsum_mul_right
      _ = a := by rw [walkKernel_row_sum ha0 ha1 hs0 hs1 d, one_mul]

lemma walkPow_shift (a aStar : ℝ) :
    ∀ (K : ℕ) (d k : ℤ), walkPow a aStar K d k = walkPow a aStar K (d - k) 0
  | 0, d, k => by
    simp only [walkPow]
    have h : (d = k) ↔ (d - k = 0) := sub_eq_zero.symm
    simp [h]
  | K + 1, d, k => by
    simp only [walkPow]
    calc ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar K x k
        = ∑' x : ℤ, walkKernel a aStar (d - x) 0 * walkPow a aStar K (x - k) 0 := by
          congr 1; ext x
          rw [walkKernel_shift a aStar d x, walkPow_shift a aStar K x k]
      _ = ∑' y : ℤ, walkKernel a aStar (d - (y + k)) 0 * walkPow a aStar K (y + k - k) 0 :=
          (tsum_int_add_right _ k).symm
      _ = ∑' y : ℤ, walkKernel a aStar (d - k) y * walkPow a aStar K y 0 := by
          congr 1; ext y
          rw [walkKernel_shift a aStar (d - k) y]
          have h1 : d - (y + k) = d - k - y := by ring
          have h2 : y + k - k = y := by ring
          rw [h1, h2]

lemma walkPow_row_summable_and_sum {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (K : ℕ) (d : ℤ),
      Summable (fun k : ℤ => walkPow a aStar K d k) ∧ ∑' k : ℤ, walkPow a aStar K d k = 1
  | 0, d => by
    simp only [walkPow]
    have h : (fun k : ℤ => if d = k then (1 : ℝ) else 0) = fun k => if k = d then 1 else 0 := by
      ext k; simp [eq_comm]
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {d}) (fun k hk => by simp_all), tsum_ite_eq d _⟩
  | K + 1, d => by
    have hih := walkPow_row_summable_and_sum ha0 ha1 hs0 hs1 K
    have hprod : Summable (fun p : ℤ × ℤ => walkKernel a aStar d p.1 * walkPow a aStar K p.1 p.2) := by
      rw [summable_prod_of_nonneg (fun p =>
        mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d p.1) (walkPow_nonneg ha0 ha1 hs0 hs1 K p.1 p.2))]
      refine ⟨fun x => (hih x).1.mul_left (walkKernel a aStar d x), ?_⟩
      have heq : (fun x : ℤ => ∑' k : ℤ, walkKernel a aStar d x * walkPow a aStar K x k) =
          fun x : ℤ => walkKernel a aStar d x := by
        ext x; rw [tsum_mul_left, (hih x).2, mul_one]
      rw [heq]
      exact walkKernel_summable_right ha0 ha1 hs0 hs1 d
    have hprod_swap : Summable (fun p : ℤ × ℤ => walkKernel a aStar d p.2 * walkPow a aStar K p.2 p.1) :=
      summable_prod_swap (f := fun x k => walkKernel a aStar d x * walkPow a aStar K x k) hprod
    have hrow_s := ((summable_prod_of_nonneg (fun p : ℤ × ℤ =>
      mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d p.2) (walkPow_nonneg ha0 ha1 hs0 hs1 K p.2 p.1))).mp
        hprod_swap).2
    refine ⟨hrow_s, ?_⟩
    simp only [walkPow]
    rw [← hprod_swap.tsum_prod, tsum_prod_swap (f := fun x k => walkKernel a aStar d x * walkPow a aStar K x k),
      hprod.tsum_prod]
    calc ∑' x : ℤ, ∑' k : ℤ, walkKernel a aStar d x * walkPow a aStar K x k
        = ∑' x : ℤ, walkKernel a aStar d x * ∑' k : ℤ, walkPow a aStar K x k := by
          congr 1; ext x; exact tsum_mul_left
      _ = ∑' x : ℤ, walkKernel a aStar d x := by
          congr 1; ext x; rw [(hih x).2, mul_one]
      _ = 1 := walkKernel_row_sum ha0 ha1 hs0 hs1 d

lemma walkPow_summable_right {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d : ℤ) :
    Summable (fun k : ℤ => walkPow a aStar K d k) :=
  (walkPow_row_summable_and_sum ha0 ha1 hs0 hs1 K d).1

lemma walkPow_row_sum {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d : ℤ) :
    ∑' k : ℤ, walkPow a aStar K d k = 1 :=
  (walkPow_row_summable_and_sum ha0 ha1 hs0 hs1 K d).2

lemma walkPow_summable_left {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (k : ℤ) :
    Summable (fun d : ℤ => walkPow a aStar K d k) := by
  have h1 := walkPow_summable_right ha0 ha1 hs0 hs1 K 0
  have h2 : (fun x : ℤ => walkPow a aStar K 0 x) = fun x => walkPow a aStar K (-x) 0 := by
    ext x; rw [walkPow_shift]; simp
  rw [h2, summable_int_neg_iff (fun y => walkPow a aStar K y 0)] at h1
  have h3 : (fun d : ℤ => walkPow a aStar K d k) = fun d => walkPow a aStar K (d - k) 0 := by
    ext d; exact walkPow_shift a aStar K d k
  rw [h3, summable_int_sub_right_iff (fun y => walkPow a aStar K y 0) k]
  exact h1

lemma walkPow_col_sum {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (k : ℤ) :
    ∑' d : ℤ, walkPow a aStar K d k = 1 := by
  have h1 := walkPow_row_sum ha0 ha1 hs0 hs1 K 0
  have h2 : (fun x : ℤ => walkPow a aStar K 0 x) = fun x => walkPow a aStar K (-x) 0 := by
    ext x; rw [walkPow_shift]; simp
  rw [h2, tsum_int_neg (fun y => walkPow a aStar K y 0)] at h1
  have h3 : (fun d : ℤ => walkPow a aStar K d k) = fun d => walkPow a aStar K (d - k) 0 := by
    ext d; exact walkPow_shift a aStar K d k
  rw [h3, tsum_int_sub_right (fun y => walkPow a aStar K y 0) k]
  exact h1

lemma walkPow_neg_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ (K : ℕ) (d k : ℤ), walkPow a a K (-d) (-k) = walkPow a a K d k
  | 0, d, k => by
    simp only [walkPow]
    have h : (-d = -k) ↔ (d = k) := neg_inj
    simp [h]
  | K + 1, d, k => by
    simp only [walkPow]
    calc ∑' x : ℤ, walkKernel a a (-d) x * walkPow a a K x (-k)
        = ∑' y : ℤ, walkKernel a a (-d) (-y) * walkPow a a K (-y) (-k) :=
          (tsum_int_neg _).symm
      _ = ∑' y : ℤ, walkKernel a a d y * walkPow a a K y k := by
          congr 1; ext y
          rw [walkKernel_neg_symm ha0 ha1 d y, walkPow_neg_symm ha0 ha1 K y k]

lemma walkPow_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K : ℕ) (d k : ℤ) :
    walkPow a a K d k = walkPow a a K k d := by
  calc walkPow a a K d k
      = walkPow a a K (d - k) 0 := walkPow_shift a a K d k
    _ = walkPow a a K (-(d - k)) (-0) := (walkPow_neg_symm ha0 ha1 K (d - k) 0).symm
    _ = walkPow a a K (k - d) 0 := by congr 1; ring
    _ = walkPow a a K k d := (walkPow_shift a a K k d).symm

lemma walkPow_l2_bound {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) {f g : ℤ → ℝ}
    (hf : Summable (fun d => (f d) ^ 2)) (hg : Summable (fun k => (g k) ^ 2)) :
    |∑' d : ℤ, ∑' k : ℤ, f d * walkPow a aStar K d k * g k| ≤
      Real.sqrt (∑' d, (f d) ^ 2) * Real.sqrt (∑' k, (g k) ^ 2) := by
  have h := schur_test_bilinear
    (walkPow_nonneg ha0 ha1 hs0 hs1 K) zero_le_one zero_le_one
    (walkPow_summable_right ha0 ha1 hs0 hs1 K)
    (fun d => (walkPow_row_sum ha0 ha1 hs0 hs1 K d).le)
    (walkPow_summable_left ha0 ha1 hs0 hs1 K)
    (fun k => (walkPow_col_sum ha0 ha1 hs0 hs1 K k).le)
    hf hg
  simpa using h

lemma walkPow_sq_summable_and_le_a {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) {K : ℕ} (hK : 1 ≤ K) (d : ℤ) :
    Summable (fun k : ℤ => (walkPow a aStar K d k) ^ 2) ∧
      ∑' k : ℤ, (walkPow a aStar K d k) ^ 2 ≤ a := by
  have hbound : ∀ k : ℤ, (walkPow a aStar K d k) ^ 2 ≤ a * walkPow a aStar K d k := by
    intro k
    have h0 := walkPow_nonneg ha0 ha1 hs0 hs1 K d k
    have ha := walkPow_le_a ha0 ha1 hs0 hs1 K hK d k
    nlinarith
  have hs_rhs := (walkPow_summable_right ha0 ha1 hs0 hs1 K d).mul_left a
  have hs : Summable (fun k : ℤ => (walkPow a aStar K d k) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hbound hs_rhs
  refine ⟨hs, ?_⟩
  calc ∑' k : ℤ, (walkPow a aStar K d k) ^ 2
      ≤ ∑' k : ℤ, a * walkPow a aStar K d k := hs.tsum_le_tsum hbound hs_rhs
    _ = a * ∑' k : ℤ, walkPow a aStar K d k := tsum_mul_left
    _ = a := by rw [walkPow_row_sum ha0 ha1 hs0 hs1 K d, mul_one]

lemma transferPowBin_nonneg_and_le {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (K : ℕ) (d k : ℤ),
      0 ≤ transferPowBin a aStar K d k ∧ transferPowBin a aStar K d k ≤ (2 : ℝ) ^ K
  | 0, d, k => by
    simp only [transferPowBin, pow_zero]
    split_ifs <;> norm_num
  | K + 1, d, k => by
    simp only [transferPowBin]
    have hih := transferPowBin_nonneg_and_le ha0 ha1 hs0 hs1 K
    have hB0 : 0 ≤ (if d = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
    have hB2 : (if d = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
    have hbound : ∀ x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k ≤
        walkKernel a aStar d x * (2 : ℝ) ^ K := fun x =>
      mul_le_mul_of_nonneg_left (hih x k).2 (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
    have hs : Summable (fun x : ℤ => walkKernel a aStar d x * transferPowBin a aStar K x k) :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x) (hih x k).1)
        hbound ((walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_right _)
    have hsum0 : 0 ≤ ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k :=
      tsum_nonneg fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x) (hih x k).1
    have hsum_le : ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k ≤ (2 : ℝ) ^ K := by
      calc ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k
          ≤ ∑' x : ℤ, walkKernel a aStar d x * (2 : ℝ) ^ K :=
            hs.tsum_le_tsum hbound ((walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_right _)
        _ = (∑' x : ℤ, walkKernel a aStar d x) * (2 : ℝ) ^ K := tsum_mul_right
        _ = (2 : ℝ) ^ K := by rw [walkKernel_row_sum ha0 ha1 hs0 hs1 d, one_mul]
    refine ⟨mul_nonneg hB0 hsum0, ?_⟩
    calc (if d = 0 then (2 : ℝ) else 1) *
          ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k
        ≤ 2 * (2 : ℝ) ^ K := mul_le_mul hB2 hsum_le hsum0 (by norm_num)
      _ = (2 : ℝ) ^ (K + 1) := by ring

lemma transferPowBin_nonneg {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d k : ℤ) :
    0 ≤ transferPowBin a aStar K d k :=
  (transferPowBin_nonneg_and_le ha0 ha1 hs0 hs1 K d k).1

lemma walkKernel_mul_transferPowBin_summable {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) (K : ℕ) (d k : ℤ) :
    Summable (fun x : ℤ => walkKernel a aStar d x * transferPowBin a aStar K x k) := by
  have h := transferPowBin_nonneg_and_le ha0 ha1 hs0 hs1 K
  exact Summable.of_nonneg_of_le
    (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x) (h x k).1)
    (fun x => mul_le_mul_of_nonneg_left (h x k).2 (walkKernel_nonneg ha0 ha1 hs0 hs1 d x))
    ((walkKernel_summable_right ha0 ha1 hs0 hs1 d).mul_right _)

lemma walkPow_le_transferPowBin {a aStar : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs0 : 0 < aStar) (hs1 : aStar < 1) :
    ∀ (K : ℕ) (d k : ℤ), walkPow a aStar K d k ≤ transferPowBin a aStar K d k
  | 0, d, k => le_rfl
  | K + 1, d, k => by
    simp only [walkPow, transferPowBin]
    have hih := walkPow_le_transferPowBin ha0 ha1 hs0 hs1 K
    have hs1_s : Summable (fun x : ℤ => walkKernel a aStar d x * walkPow a aStar K x k) :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
          (walkPow_nonneg ha0 ha1 hs0 hs1 K x k))
        (fun x => by
          calc walkKernel a aStar d x * walkPow a aStar K x k
              ≤ walkKernel a aStar d x * 1 :=
                mul_le_mul_of_nonneg_left (walkPow_le_one ha0 ha1 hs0 hs1 K x k)
                  (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
            _ = walkKernel a aStar d x := mul_one _)
        (walkKernel_summable_right ha0 ha1 hs0 hs1 d)
    have hs2_s := walkKernel_mul_transferPowBin_summable ha0 ha1 hs0 hs1 K d k
    have hsum_le : ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar K x k ≤
        ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k :=
      hs1_s.tsum_le_tsum
        (fun x => mul_le_mul_of_nonneg_left (hih x k) (walkKernel_nonneg ha0 ha1 hs0 hs1 d x))
        hs2_s
    have hB1 : (1 : ℝ) ≤ if d = 0 then (2 : ℝ) else 1 := by split_ifs <;> norm_num
    have hsum0 : 0 ≤ ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k :=
      tsum_nonneg fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 hs0 hs1 d x)
        (transferPowBin_nonneg ha0 ha1 hs0 hs1 K x k)
    calc ∑' x : ℤ, walkKernel a aStar d x * walkPow a aStar K x k
        ≤ 1 * ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k := by linarith
      _ ≤ (if d = 0 then (2 : ℝ) else 1) *
            ∑' x : ℤ, walkKernel a aStar d x * transferPowBin a aStar K x k :=
          mul_le_mul_of_nonneg_right hB1 hsum0

/-- Exact 1-line NegBin PMF bound `C(K + n - 1, K - 1) * a^K * (1 - a)^n ≤ a` for `K ≥ 1`. -/
theorem negbin_pmf_le_a (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (K n : ℕ) (hK : 1 ≤ K) :
    ((Nat.choose (K + n - 1) (K - 1) : ℝ)) * a ^ K * (1 - a) ^ n ≤ a := by
  set m := K + n - 1
  set j := K - 1
  have hjm : j ≤ m := by omega
  have hmj : m - j = n := by omega
  have hKeq : K = j + 1 := by omega
  have hbin : ∑ i ∈ Finset.range (m + 1),
      a ^ i * (1 - a) ^ (m - i) * (Nat.choose m i : ℝ) = 1 := by
    have h := add_pow a (1 - a) m
    have h1 : (a + (1 - a)) ^ m = 1 := by simp [add_sub_cancel]
    rw [h1] at h
    exact h.symm
  have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hterm_le : a ^ j * (1 - a) ^ (m - j) * (Nat.choose m j : ℝ) ≤ 1 := by
    calc a ^ j * (1 - a) ^ (m - j) * (Nat.choose m j : ℝ)
        ≤ ∑ i ∈ Finset.range (m + 1), a ^ i * (1 - a) ^ (m - i) * (Nat.choose m i : ℝ) :=
          Finset.single_le_sum (f := fun i => a ^ i * (1 - a) ^ (m - i) * (Nat.choose m i : ℝ))
            (fun i _ => by
              have h1a : 0 ≤ 1 - a := by linarith
              positivity)
            hmem
      _ = 1 := hbin
  rw [hmj] at hterm_le
  have hmul : a * (a ^ j * (1 - a) ^ n * (Nat.choose m j : ℝ)) ≤ a * 1 :=
    mul_le_mul_of_nonneg_left hterm_le ha0.le
  have hlhs : ((Nat.choose m j : ℝ)) * a ^ K * (1 - a) ^ n =
      a * (a ^ j * (1 - a) ^ n * (Nat.choose m j : ℝ)) := by
    rw [hKeq, pow_succ]; ring
  linarith

/-! ### Part 3: Exact Binary Eigenfunction `(P B r^|·|)(d) = Λ r^|d|` -/

lemma finset_geom_mix_sum (ρ r : ℝ) :
    ∀ m : ℕ, (r - ρ) * ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) * r ^ (j + 1) = r * (r ^ m - ρ ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have hsub : ∀ j ∈ Finset.range m,
        ρ ^ (m + 1 - 1 - j) * r ^ (j + 1) = ρ * (ρ ^ (m - 1 - j) * r ^ (j + 1)) := by
      intro j hj
      have hlt : j < m := Finset.mem_range.mp hj
      have heq : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [heq, pow_succ]
      ring
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast, pow_zero, one_mul]
    have hih := finset_geom_mix_sum ρ r m
    calc (r - ρ) * (ρ * ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) * r ^ (j + 1) + r ^ (m + 1))
        = ρ * ((r - ρ) * ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) * r ^ (j + 1)) +
            (r - ρ) * r ^ (m + 1) := by ring
      _ = ρ * (r * (r ^ m - ρ ^ m)) + (r - ρ) * r ^ (m + 1) := by rw [hih]
      _ = r * (r ^ (m + 1) - ρ ^ (m + 1)) := by ring

lemma finset_geom_mix_sum_rev (ρ r : ℝ) :
    ∀ m : ℕ, (r - ρ) * ∑ j ∈ Finset.range m, ρ ^ (j + 1) * r ^ (m - 1 - j) = ρ * (r ^ m - ρ ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have hsub : ∀ j ∈ Finset.range m,
        ρ ^ (j + 1) * r ^ (m + 1 - 1 - j) = r * (ρ ^ (j + 1) * r ^ (m - 1 - j)) := by
      intro j hj
      have hlt : j < m := Finset.mem_range.mp hj
      have heq : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [heq, pow_succ]
      ring
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast, pow_zero, mul_one]
    have hih := finset_geom_mix_sum_rev ρ r m
    calc (r - ρ) * (r * ∑ j ∈ Finset.range m, ρ ^ (j + 1) * r ^ (m - 1 - j) + ρ ^ (m + 1))
        = r * ((r - ρ) * ∑ j ∈ Finset.range m, ρ ^ (j + 1) * r ^ (m - 1 - j)) +
            (r - ρ) * ρ ^ (m + 1) := by ring
      _ = r * (ρ * (r ^ m - ρ ^ m)) + (r - ρ) * ρ ^ (m + 1) := by rw [hih]
      _ = ρ * (r ^ (m + 1) - ρ ^ (m + 1)) := by ring

lemma bin_eigRoot_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ρ := 1 - a
    let r := 2 * ρ / (1 + ρ ^ 2)
    0 < ρ ∧ ρ < r ∧ r < 1 := by
  dsimp only
  have hρ0 : 0 < 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hden : 0 < 1 + (1 - a) ^ 2 := by positivity
  refine ⟨hρ0, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_one hden]; nlinarith

lemma bin_eig_algebraic_ids {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let ρ := 1 - a
    let r := 2 * ρ / (1 + ρ ^ 2)
    let Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
    1 - r ^ 2 = a ^ 2 * (2 - a) ^ 2 / (1 + ρ ^ 2) ^ 2 ∧
    1 - ρ * r = (1 - ρ ^ 2) / (1 + ρ ^ 2) ∧
    r - ρ = ρ * (1 - ρ ^ 2) / (1 + ρ ^ 2) ∧
    ((1 - r ^ 2) / 2) * Λ = a ^ 2 / (1 + ρ ^ 2) := by
  dsimp only
  have hden : (1 + (1 - a) ^ 2 : ℝ) ≠ 0 := by positivity
  have h2a : (2 - a : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hden, h2a]; ring)

lemma binary_eigenfunction_identity {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d : ℤ) :
    let ρ := 1 - a
    let r := 2 * ρ / (1 + ρ ^ 2)
    let Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
    ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs =
      Λ * r ^ d.natAbs := by
  dsimp only
  set ρ := 1 - a
  set r := 2 * ρ / (1 + ρ ^ 2)
  set Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
  have ⟨hρ0, hρr, hr1⟩ := bin_eigRoot_bounds ha0 ha1
  have hr0 : 0 < r := hρ0.trans hρr
  have hρ1 : ρ < 1 := by linarith
  -- Reduce to d ≥ 0 by symmetry x ↦ -x
  suffices hnat : ∀ m : ℕ,
      ∑' x : ℤ, walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs =
        Λ * r ^ m by
    by_cases hd : 0 ≤ d
    · have hdeq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have h := hnat d.natAbs
      conv_lhs => rw [← hdeq]
      exact h
    · have hneg : 0 ≤ -d := by omega
      have hdeq : (d.natAbs : ℤ) = -d := by omega
      have h := hnat d.natAbs
      rw [hdeq] at h
      calc ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs
          = ∑' y : ℤ, walkKernel a a d (-y) * (if -y = 0 then (2 : ℝ) else 1) * r ^ (-y).natAbs :=
            (tsum_int_neg _).symm
        _ = ∑' y : ℤ, walkKernel a a (-d) y * (if y = 0 then (2 : ℝ) else 1) * r ^ y.natAbs := by
            congr 1; ext y
            have hwk : walkKernel a a d (-y) = walkKernel a a (-d) y := by
              simpa using walkKernel_neg_symm ha0 ha1 (-d) y
            rw [hwk]
            simp only [neg_eq_zero, Int.natAbs_neg]
        _ = Λ * r ^ d.natAbs := h
  intro m
  have hf_sum : Summable (fun x : ℤ =>
      walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs) := by
    refine Summable.of_nonneg_of_le
      (fun x => by
        have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x
        have hB : 0 ≤ (if x = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
        positivity)
      (fun x => ?_) ((walkKernel_summable_right ha0 ha1 ha0 ha1 (m : ℤ)).mul_right 2)
    have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x
    have hB : (if x = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
    have hrp : r ^ x.natAbs ≤ 1 := pow_le_one₀ hr0.le hr1.le
    calc walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs
        ≤ walkKernel a a (m : ℤ) x * 2 * 1 := by
          gcongr
      _ = walkKernel a a (m : ℤ) x * 2 := mul_one _
  rw [tsum_int_split_zero _ hf_sum]
  -- Evaluate the 3 pieces: x = 0, x = -(n+1), and x = n+1 (split into n < m and n ≥ m)
  have hterm0 : walkKernel a a (m : ℤ) 0 * (if (0 : ℤ) = 0 then (2 : ℝ) else 1) * r ^ (0 : ℤ).natAbs =
      (a / (2 - a)) * (2 * ρ ^ m) := by
    rw [walkKernel_diag_formula ha0 ha1]; simp; ring
  have hneg_sum : ∑' n : ℕ, walkKernel a a (m : ℤ) (-((n + 1 : ℕ) : ℤ)) *
        (if (-((n + 1 : ℕ) : ℤ)) = 0 then (2 : ℝ) else 1) * r ^ (-((n + 1 : ℕ) : ℤ)).natAbs =
      (a / (2 - a)) * (ρ ^ m * (ρ * r / (1 - ρ * r))) := by
    have heq : (fun n : ℕ => walkKernel a a (m : ℤ) (-((n + 1 : ℕ) : ℤ)) *
          (if (-((n + 1 : ℕ) : ℤ)) = 0 then (2 : ℝ) else 1) * r ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
        fun n : ℕ => ((a / (2 - a)) * ρ ^ m) * (ρ * r) ^ (n + 1) := by
      ext n
      rw [walkKernel_diag_formula ha0 ha1]
      have hne : (-((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have habs : ((m : ℤ) - -((n + 1 : ℕ) : ℤ)).natAbs = m + (n + 1) := by omega
      simp only [hne, ↓reduceIte, mul_one, habs, Int.natAbs_neg, Int.natAbs_natCast]
      rw [pow_add, mul_pow]
      ring
    rw [heq, tsum_mul_left, tsum_geom_succ (by positivity) (by nlinarith)]
    ring
  have hpos_sum : ∑' n : ℕ, walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
        (if ((n + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) * r ^ ((n + 1 : ℕ) : ℤ).natAbs =
      (a / (2 - a)) * (r * (r ^ m - ρ ^ m) / (r - ρ) + r ^ m * (ρ * r / (1 - ρ * r))) := by
    have hpos_summable : Summable (fun n : ℕ =>
        walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
          (if ((n + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) * r ^ ((n + 1 : ℕ) : ℤ).natAbs) := by
      have hp := ((summable_int_iff _).mp hf_sum).1
      exact (summable_nat_add_iff 1).mpr hp
    rw [← hpos_summable.sum_add_tsum_nat_add m]
    have hfin : ∑ j ∈ Finset.range m,
        walkKernel a a (m : ℤ) ((j + 1 : ℕ) : ℤ) *
          (if ((j + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) * r ^ ((j + 1 : ℕ) : ℤ).natAbs =
        (a / (2 - a)) * (r * (r ^ m - ρ ^ m) / (r - ρ)) := by
      have hcongr : ∀ j ∈ Finset.range m,
          walkKernel a a (m : ℤ) ((j + 1 : ℕ) : ℤ) *
            (if ((j + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) * r ^ ((j + 1 : ℕ) : ℤ).natAbs =
          (a / (2 - a)) * (ρ ^ (m - 1 - j) * r ^ (j + 1)) := by
        intro j hj
        have hlt : j < m := Finset.mem_range.mp hj
        rw [walkKernel_diag_formula ha0 ha1]
        have hne : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have habs : ((m : ℤ) - ((j + 1 : ℕ) : ℤ)).natAbs = m - 1 - j := by omega
        simp only [hne, ↓reduceIte, mul_one, habs, Int.natAbs_natCast]
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
      congr 1
      have hne : r - ρ ≠ 0 := by linarith
      rw [eq_div_iff hne, mul_comm]
      exact finset_geom_mix_sum ρ r m
    have htail : ∑' n : ℕ,
        walkKernel a a (m : ℤ) ((n + m + 1 : ℕ) : ℤ) *
          (if ((n + m + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) *
            r ^ ((n + m + 1 : ℕ) : ℤ).natAbs =
        (a / (2 - a)) * (r ^ m * (ρ * r / (1 - ρ * r))) := by
      have heq : (fun n : ℕ =>
          walkKernel a a (m : ℤ) ((n + m + 1 : ℕ) : ℤ) *
            (if ((n + m + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) *
              r ^ ((n + m + 1 : ℕ) : ℤ).natAbs) =
          fun n : ℕ => ((a / (2 - a)) * r ^ m) * (ρ * r) ^ (n + 1) := by
        ext n
        rw [walkKernel_diag_formula ha0 ha1]
        have hne : ((n + m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have habs : ((m : ℤ) - ((n + m + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
        simp only [hne, ↓reduceIte, mul_one, habs, Int.natAbs_natCast]
        have hpow : r ^ (n + m + 1) = r ^ m * r ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        rw [hpow, mul_pow]
        ring
      rw [heq, tsum_mul_left, tsum_geom_succ (by positivity) (by nlinarith)]
      ring
    rw [hfin, htail]
    ring
  rw [hterm0, hpos_sum, hneg_sum]
  have ⟨_, h1mr, hrmr, _⟩ := bin_eig_algebraic_ids ha0 ha1
  have h1mρ2_eq : 1 - ρ ^ 2 = a * (2 - a) := by dsimp only [ρ]; ring
  have h1pρ2 : (1 + ρ ^ 2 : ℝ) ≠ 0 := by positivity
  have h2a : (2 - a : ℝ) ≠ 0 := by linarith
  rw [h1mr, hrmr, h1mρ2_eq]
  dsimp only [r, Λ, ρ]
  field_simp [ha0.ne', h1pρ2, h2a, hρ0.ne']
  ring

/-! ### Part 4: Global Quartic `log cosh` Lower Bound -/

theorem ln_cosh_quartic_lower (z : ℝ) :
    Real.log (Real.cosh z) ≥ z ^ 2 / 2 - z ^ 4 / 12 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 - x ^ 4 / 12 ≤ Real.log (Real.cosh x) by
    rcases le_total 0 z with hz | hz
    · exact hnonneg z hz
    · have h := hnonneg (-z) (by linarith)
      have h2 : (-z) ^ 2 = z ^ 2 := by ring
      have h4 : (-z) ^ 4 = z ^ 4 := by ring
      rw [Real.cosh_neg, h2, h4] at h
      exact h
  intro x hx
  -- Step 1: sinh t ≤ t * cosh t for all t ≥ 0
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let q : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
    have hq_deriv : ∀ s : ℝ, HasDerivAt q (s * Real.sinh s) s := by
      intro s
      have h1 := (hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)
      have h2 := h1.sub (Real.hasDerivAt_sinh s)
      convert h2 using 1
      ring
    have hq_mono : MonotoneOn q (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s _ => (hq_deriv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hq_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hq_deriv s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0)
    have hle := hq_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [q, zero_mul, Real.sinh_zero, sub_self] at hle
    linarith
  -- Step 2: h'(t) = sinh t / cosh t - t + t^3 / 3 is ≥ 0 on [0, x]
  let h' : ℝ → ℝ := fun t => Real.sinh t / Real.cosh t - t + t ^ 3 / 3
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (t ^ 2 - (Real.sinh t / Real.cosh t) ^ 2) t := by
    intro t
    have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
    have h1 := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc_pos.ne'
    have h2 := h1.sub (hasDerivAt_id' t)
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1
      ring
    convert h2.add h3 using 1
    have hcs := Real.cosh_sq_sub_sinh_sq t
    field_simp [hc_pos.ne']
    nlinarith [hcs]
  have hh'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h' t := by
    intro t ht
    have hmono : MonotoneOn h' (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s _ => (hh'_deriv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hh'_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hh'_deriv s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hc_pos : 0 < Real.cosh s := Real.cosh_pos s
        have hth0 : 0 ≤ Real.sinh s / Real.cosh s :=
          div_nonneg (Real.sinh_nonneg_iff.mpr hs0) hc_pos.le
        have hth_le : Real.sinh s / Real.cosh s ≤ s := by
          rw [div_le_iff₀ hc_pos]
          exact hsinh_le s hs0
        nlinarith
    have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [h', Real.sinh_zero, zero_div, sub_self, zero_pow (by norm_num : 3 ≠ 0), add_zero] at hle
    exact hle
  -- Step 3: h(t) = log(cosh t) - t^2/2 + t^4/12 has derivative h'(t) ≥ 0 on [0, x]
  let h : ℝ → ℝ := fun t => Real.log (Real.cosh t) - t ^ 2 / 2 + t ^ 4 / 12
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
    have h1 : HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t := by
      have hc : HasDerivAt (fun s => Real.log (Real.cosh s)) ((Real.cosh t)⁻¹ * Real.sinh t) t :=
        (Real.hasDerivAt_log hc_pos.ne').comp t (Real.hasDerivAt_cosh t)
      rwa [← div_eq_inv_mul] at hc
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => s ^ 4 / 12) (t ^ 3 / 3) t := by
      convert (hasDerivAt_pow 4 t).div_const (12 : ℝ) using 1; ring
    exact (h1.sub h2).add h3
  have hh_mono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun s _ => (hh_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hh_deriv s).deriv]
      exact hh'_nonneg s (interior_subset hs).1
  have hle := hh_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [h, Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_self, add_zero] at hle
  linarith

/-! ### Part 5: Exact Exponential-Tilt Factorization & `K`-Step Conjugation -/

lemma tilted_param_bounds {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) :
    let ρ := 1 - a
    let ρp := ρ * Real.exp θ
    let ap := 1 - ρp
    let ρt := ρ * Real.exp (θ / 2)
    let at_ := 1 - ρt
    0 < ap ∧ ap < 1 ∧ 0 < ρt ∧ ρt < 1 ∧ 0 < at_ ∧ at_ < 1 := by
  dsimp only
  have hρ0 : 0 < 1 - a := by linarith
  have hρ1 : 1 - a < 1 := by linarith
  have hρp0 : 0 < (1 - a) * Real.exp θ := by positivity
  have hρt0 : 0 < (1 - a) * Real.exp (θ / 2) := by positivity
  have hsq : ((1 - a) * Real.exp (θ / 2)) ^ 2 = (1 - a) * ((1 - a) * Real.exp θ) := by
    have he : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((1 - a) * Real.exp (θ / 2)) ^ 2
        = (1 - a) ^ 2 * (Real.exp (θ / 2) * Real.exp (θ / 2)) := by ring
      _ = (1 - a) ^ 2 * Real.exp θ := by rw [he]
      _ = (1 - a) * ((1 - a) * Real.exp θ) := by ring
  have hρt1 : (1 - a) * Real.exp (θ / 2) < 1 := by
    nlinarith [hsq, mul_lt_mul'' hρ1 hrp hρ0.le hρp0.le]
  exact ⟨by linarith, by linarith, hρt0, hρt1, by linarith, by linarith⟩

theorem exact_exp_tilt_factorization (a θ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) (n : ℤ) :
    let ρ := 1 - a
    let ρp := ρ * Real.exp θ
    let ap := 1 - ρp
    let ρt := ρ * Real.exp (θ / 2)
    let at_ := 1 - ρt
    Real.exp (θ * n / 2) * walkKernel a ap n 0 =
      (a * ap / at_ ^ 2) * walkKernel at_ at_ n 0 := by
  dsimp only
  set ρ := 1 - a
  set ρp := ρ * Real.exp θ
  set ap := 1 - ρp
  set ρt := ρ * Real.exp (θ / 2)
  set at_ := 1 - ρt
  have ⟨hap0, hap1, hρt0, hρt1, hat0, hat1⟩ := tilted_param_bounds ha0 ha1 hrp
  have hρt_sq : ρt * ρt = ρ * ρp := by
    simp only [ρt, ρp]
    have he : Real.exp (θ / 2) * Real.exp (θ / 2) = Real.exp θ := by
      rw [← Real.exp_add]; congr 1; ring
    calc ρ * Real.exp (θ / 2) * (ρ * Real.exp (θ / 2))
        = ρ * ρ * (Real.exp (θ / 2) * Real.exp (θ / 2)) := by ring
      _ = ρ * ρ * Real.exp θ := by rw [he]
      _ = ρ * (ρ * Real.exp θ) := by ring
  have hden1 : 1 - (1 - a) * (1 - ap) = 1 - ρt ^ 2 := by
    have : 1 - ap = ρp := by ring
    rw [this]; nlinarith [hρt_sq]
  have hden2 : 1 - (1 - at_) * (1 - at_) = 1 - ρt ^ 2 := by
    have : 1 - at_ = ρt := by ring
    rw [this]; ring
  have hden_ne : (1 - ρt ^ 2 : ℝ) ≠ 0 := by nlinarith
  unfold walkKernel
  dsimp only
  rw [hden1, hden2]
  have hat_ne : at_ ≠ 0 := by
    dsimp only [at_, ρt, ρ]
    exact hat0.ne'
  have hpref : (a * ap / at_ ^ 2) * (at_ * at_ / (1 - ρt ^ 2)) =
      a * ap / (1 - ρt ^ 2) := by
    field_simp [hat_ne, hden_ne]
  rw [← mul_assoc (a * ap / at_ ^ 2), hpref, mul_left_comm]
  congr 1
  by_cases hn : (0 : ℤ) ≤ n
  · have hcast : ((n.natAbs : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
    simp only [hn, ↓reduceIte, sub_zero]
    have h1 : (1 - at_) = ρt := by ring
    rw [h1]
    calc Real.exp (θ * (n : ℝ) / 2) * (1 - a) ^ n.natAbs
        = Real.exp ((n.natAbs : ℕ) * (θ / 2)) * ρ ^ n.natAbs := by
          rw [hcast]; congr 2; ring
      _ = (Real.exp (θ / 2)) ^ n.natAbs * ρ ^ n.natAbs := by rw [Real.exp_nat_mul]
      _ = (ρ * Real.exp (θ / 2)) ^ n.natAbs := by rw [mul_pow]; ring
      _ = ρt ^ n.natAbs := rfl
  · have hlt : n < 0 := lt_of_not_ge hn
    have hcast : (((-n).natAbs : ℕ) : ℝ) = -(n : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega), Int.cast_neg]
    simp only [hn, ↓reduceIte, zero_sub]
    have h1 : 1 - ap = ρp := by ring
    have h2 : 1 - at_ = ρt := by ring
    rw [h1, h2]
    have heq : Real.exp (-(θ / 2)) * ρp = ρt := by
      simp only [ρp, ρt]
      have : Real.exp (-(θ / 2)) * Real.exp θ = Real.exp (θ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    calc Real.exp (θ * (n : ℝ) / 2) * ρp ^ (-n).natAbs
        = Real.exp (((-n).natAbs : ℕ) * (-(θ / 2))) * ρp ^ (-n).natAbs := by
          rw [hcast]; congr 2; ring
      _ = (Real.exp (-(θ / 2))) ^ (-n).natAbs * ρp ^ (-n).natAbs := by rw [Real.exp_nat_mul]
      _ = (Real.exp (-(θ / 2)) * ρp) ^ (-n).natAbs := (mul_pow _ _ _).symm
      _ = ρt ^ (-n).natAbs := by rw [heq]

lemma walkKernel_exp_tilt {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) (d k : ℤ) :
    let ρ := 1 - a
    let ap := 1 - ρ * Real.exp θ
    let at_ := 1 - ρ * Real.exp (θ / 2)
    let κ := a * ap / at_ ^ 2
    walkKernel a ap d k =
      κ * Real.exp (-(θ * (d : ℝ) / 2)) * walkKernel at_ at_ d k * Real.exp (θ * (k : ℝ) / 2) := by
  dsimp only
  set ap := 1 - (1 - a) * Real.exp θ
  set at_ := 1 - (1 - a) * Real.exp (θ / 2)
  set κ := a * ap / at_ ^ 2
  have h := exact_exp_tilt_factorization a θ ha0 ha1 hrp (d - k)
  dsimp only at h
  rw [walkKernel_shift a ap d k, walkKernel_shift at_ at_ d k]
  have hexp_mul : Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2) *
      Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : -(θ * (d : ℝ) / 2) + θ * (k : ℝ) / 2 + θ * ((d - k : ℤ) : ℝ) / 2 = 0 := by
      push_cast; ring
    rw [h0, Real.exp_zero]
  have hpos : 0 < Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) := Real.exp_pos _
  have hmul : Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) * walkKernel a ap (d - k) 0 =
      Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) *
        (κ * Real.exp (-(θ * (d : ℝ) / 2)) * walkKernel at_ at_ (d - k) 0 *
          Real.exp (θ * (k : ℝ) / 2)) := by
    calc Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) * walkKernel a ap (d - k) 0
        = κ * walkKernel at_ at_ (d - k) 0 := h
      _ = κ * walkKernel at_ at_ (d - k) 0 * 1 := (mul_one _).symm
      _ = κ * walkKernel at_ at_ (d - k) 0 *
            (Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2) *
              Real.exp (θ * ((d - k : ℤ) : ℝ) / 2)) := by rw [hexp_mul]
      _ = Real.exp (θ * ((d - k : ℤ) : ℝ) / 2) *
            (κ * Real.exp (-(θ * (d : ℝ) / 2)) * walkKernel at_ at_ (d - k) 0 *
              Real.exp (θ * (k : ℝ) / 2)) := by ring
  exact mul_left_cancel₀ hpos.ne' hmul

lemma walkPow_exp_tilt {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) :
    ∀ (K : ℕ) (d k : ℤ),
      let ρ := 1 - a
      let ap := 1 - ρ * Real.exp θ
      let at_ := 1 - ρ * Real.exp (θ / 2)
      let κ := a * ap / at_ ^ 2
      walkPow a ap K d k =
        κ ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * walkPow at_ at_ K d k *
          Real.exp (θ * (k : ℝ) / 2)
  | 0, d, k => by
    dsimp only [walkPow]
    by_cases h : d = k
    · subst h
      simp only [↓reduceIte, pow_zero, one_mul, mul_one]
      rw [← Real.exp_add]
      simp
    · simp [h]
  | K + 1, d, k => by
    dsimp only [walkPow]
    set ap := 1 - (1 - a) * Real.exp θ
    set at_ := 1 - (1 - a) * Real.exp (θ / 2)
    set κ := a * ap / at_ ^ 2
    have hih := walkPow_exp_tilt ha0 ha1 hrp K
    have hterm : ∀ x : ℤ,
        walkKernel a ap d x * walkPow a ap K x k =
          (κ ^ (K + 1) * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
            (walkKernel at_ at_ d x * walkPow at_ at_ K x k) := by
      intro x
      rw [walkKernel_exp_tilt ha0 ha1 hrp d x, hih x k]
      have hcancel : Real.exp (θ * (x : ℝ) / 2) * Real.exp (-(θ * (x : ℝ) / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc κ * Real.exp (-(θ * (d : ℝ) / 2)) * walkKernel at_ at_ d x *
            Real.exp (θ * (x : ℝ) / 2) *
            (κ ^ K * Real.exp (-(θ * (x : ℝ) / 2)) * walkPow at_ at_ K x k *
              Real.exp (θ * (k : ℝ) / 2))
          = (κ * κ ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
              (Real.exp (θ * (x : ℝ) / 2) * Real.exp (-(θ * (x : ℝ) / 2))) *
              (walkKernel at_ at_ d x * walkPow at_ at_ K x k) := by ring
        _ = (κ ^ (K + 1) * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
              (walkKernel at_ at_ d x * walkPow at_ at_ K x k) := by
            rw [hcancel, mul_one, pow_succ']
    simp_rw [hterm]
    rw [tsum_mul_left]
    ring

lemma transferPowBin_exp_tilt {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrp : (1 - a) * Real.exp θ < 1) :
    ∀ (K : ℕ) (d k : ℤ),
      let ρ := 1 - a
      let ap := 1 - ρ * Real.exp θ
      let at_ := 1 - ρ * Real.exp (θ / 2)
      let κ := a * ap / at_ ^ 2
      transferPowBin a ap K d k =
        κ ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * transferPowBin at_ at_ K d k *
          Real.exp (θ * (k : ℝ) / 2)
  | 0, d, k => by
    dsimp only [transferPowBin]
    by_cases h : d = k
    · subst h
      simp only [↓reduceIte, pow_zero, one_mul, mul_one]
      rw [← Real.exp_add]
      simp
    · simp [h]
  | K + 1, d, k => by
    dsimp only [transferPowBin]
    set ap := 1 - (1 - a) * Real.exp θ
    set at_ := 1 - (1 - a) * Real.exp (θ / 2)
    set κ := a * ap / at_ ^ 2
    have hih := transferPowBin_exp_tilt ha0 ha1 hrp K
    have hterm : ∀ x : ℤ,
        walkKernel a ap d x * transferPowBin a ap K x k =
          (κ ^ (K + 1) * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
            (walkKernel at_ at_ d x * transferPowBin at_ at_ K x k) := by
      intro x
      rw [walkKernel_exp_tilt ha0 ha1 hrp d x, hih x k]
      have hcancel : Real.exp (θ * (x : ℝ) / 2) * Real.exp (-(θ * (x : ℝ) / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc κ * Real.exp (-(θ * (d : ℝ) / 2)) * walkKernel at_ at_ d x *
            Real.exp (θ * (x : ℝ) / 2) *
            (κ ^ K * Real.exp (-(θ * (x : ℝ) / 2)) * transferPowBin at_ at_ K x k *
              Real.exp (θ * (k : ℝ) / 2))
          = (κ * κ ^ K * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
              (Real.exp (θ * (x : ℝ) / 2) * Real.exp (-(θ * (x : ℝ) / 2))) *
              (walkKernel at_ at_ d x * transferPowBin at_ at_ K x k) := by ring
        _ = (κ ^ (K + 1) * Real.exp (-(θ * (d : ℝ) / 2)) * Real.exp (θ * (k : ℝ) / 2)) *
              (walkKernel at_ at_ d x * transferPowBin at_ at_ K x k) := by
            rw [hcancel, mul_one, pow_succ']
    simp_rw [hterm]
    rw [tsum_mul_left]
    ring

/-! ### Part 6: Theorem D (Binary, Pure Algebraic Induction — Zero Integrals) -/

/-- Auxiliary binary causal kernel `c_bin a m = (a^2 / (1 + ρ^2)) * r^m` for `m ≥ 0`, `0` for `m < 0`. -/
noncomputable def cBin (a : ℝ) (m : ℤ) : ℝ :=
  let ρ := 1 - a
  let r := 2 * ρ / (1 + ρ ^ 2)
  if 0 ≤ m then (a ^ 2 / (1 + ρ ^ 2)) * r ^ m.natAbs else 0

/-- Auxiliary convolution remainder `S_bin a K' s = ∑_{m=0}^∞ (a^2 / (1 + ρ^2)) r^m P^{K'}(s - m, 0)`. -/
noncomputable def sBin (a : ℝ) (K' : ℕ) (s : ℤ) : ℝ :=
  let ρ := 1 - a
  let r := 2 * ρ / (1 + ρ ^ 2)
  (a ^ 2 / (1 + ρ ^ 2)) * ∑' m : ℕ, r ^ m * walkPow a a K' (s - m) 0

lemma cBin_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℤ) :
    0 ≤ cBin a m := by
  unfold cBin
  have ⟨hρ0, hρr, _⟩ := bin_eigRoot_bounds ha0 ha1
  split_ifs
  · positivity
  · exact le_rfl

lemma cBin_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℤ) :
    cBin a m ≤ a ^ 2 / (1 + (1 - a) ^ 2) := by
  unfold cBin
  have ⟨hρ0, hρr, hr1⟩ := bin_eigRoot_bounds ha0 ha1
  have hr0 : 0 ≤ 2 * (1 - a) / (1 + (1 - a) ^ 2) := (hρ0.trans hρr).le
  split_ifs
  · have hpow : (2 * (1 - a) / (1 + (1 - a) ^ 2)) ^ m.natAbs ≤ 1 := pow_le_one₀ hr0 hr1.le
    calc a ^ 2 / (1 + (1 - a) ^ 2) * (2 * (1 - a) / (1 + (1 - a) ^ 2)) ^ m.natAbs
        ≤ a ^ 2 / (1 + (1 - a) ^ 2) * 1 := by gcongr
      _ = a ^ 2 / (1 + (1 - a) ^ 2) := mul_one _
  · positivity

lemma cBin_summable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Summable (fun m : ℤ => cBin a m) := by
  rw [summable_int_iff]
  have ⟨hρ0, hρr, hr1⟩ := bin_eigRoot_bounds ha0 ha1
  have hr0 : 0 ≤ 2 * (1 - a) / (1 + (1 - a) ^ 2) := (hρ0.trans hρr).le
  constructor
  · have heq : (fun n : ℕ => cBin a (n : ℤ)) =
        fun n : ℕ => (a ^ 2 / (1 + (1 - a) ^ 2)) * (2 * (1 - a) / (1 + (1 - a) ^ 2)) ^ n := by
      ext n; unfold cBin; simp
    rw [heq]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  · have heq : (fun n : ℕ => cBin a (-((n + 1 : ℕ) : ℤ))) = fun _ => 0 := by
      ext n; unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
    rw [heq]
    exact summable_zero

lemma sBin_eq_tsum_int {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K' : ℕ) (s : ℤ) :
    sBin a K' s = ∑' m : ℤ, cBin a m * walkPow a a K' (s - m) 0 := by
  have hs_int : Summable (fun m : ℤ => cBin a m * walkPow a a K' (s - m) 0) :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (cBin_nonneg ha0 ha1 m) (walkPow_nonneg ha0 ha1 ha0 ha1 K' (s - m) 0))
      (fun m => by
        calc cBin a m * walkPow a a K' (s - m) 0
            ≤ cBin a m * 1 := mul_le_mul_of_nonneg_left
              (walkPow_le_one ha0 ha1 ha0 ha1 K' (s - m) 0) (cBin_nonneg ha0 ha1 m)
          _ = cBin a m := mul_one _)
      (cBin_summable ha0 ha1)
  have hsplit := (summable_int_iff (fun m : ℤ => cBin a m * walkPow a a K' (s - m) 0)).mp hs_int
  rw [tsum_int_split (fun m : ℤ => cBin a m * walkPow a a K' (s - m) 0) hsplit.1 hsplit.2]
  have hneg : ∑' n : ℕ, cBin a (-((n + 1 : ℕ) : ℤ)) *
      walkPow a a K' (s - -((n + 1 : ℕ) : ℤ)) 0 = 0 := by
    have heq : (fun n : ℕ => cBin a (-((n + 1 : ℕ) : ℤ)) *
        walkPow a a K' (s - -((n + 1 : ℕ) : ℤ)) 0) = fun _ => 0 := by
      ext n; unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte, zero_mul]
    rw [heq, tsum_zero]
  rw [hneg, add_zero]
  unfold sBin
  dsimp only
  rw [← tsum_mul_left]
  congr 1; ext n
  unfold cBin; dsimp only
  simp [mul_assoc]

lemma sBin_eq_tsum_conv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K' : ℕ) (s : ℤ) :
    sBin a K' s = ∑' n : ℤ, cBin a (s - n) * walkPow a a K' n 0 := by
  rw [sBin_eq_tsum_int ha0 ha1 K' s]
  calc ∑' m : ℤ, cBin a m * walkPow a a K' (s - m) 0
      = ∑' n : ℤ, cBin a (s - n) * walkPow a a K' (s - (s - n)) 0 :=
        (tsum_int_sub_left (fun m => cBin a m * walkPow a a K' (s - m) 0) s).symm
    _ = ∑' n : ℤ, cBin a (s - n) * walkPow a a K' n 0 := by
        congr 1; ext n; congr 2; ring

lemma sBin_nonneg_and_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K' : ℕ) (s : ℤ) :
    0 ≤ sBin a K' s ∧ sBin a K' s ≤ a ^ 2 / (1 + (1 - a) ^ 2) := by
  rw [sBin_eq_tsum_conv ha0 ha1 K' s]
  set C := a ^ 2 / (1 + (1 - a) ^ 2)
  have hs : Summable (fun n : ℤ => cBin a (s - n) * walkPow a a K' n 0) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (cBin_nonneg ha0 ha1 (s - n)) (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
      (fun n => mul_le_mul_of_nonneg_right (cBin_le ha0 ha1 (s - n))
        (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
      ((walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left C)
  refine ⟨tsum_nonneg fun n => mul_nonneg (cBin_nonneg ha0 ha1 (s - n))
    (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0), ?_⟩
  calc ∑' n : ℤ, cBin a (s - n) * walkPow a a K' n 0
      ≤ ∑' n : ℤ, C * walkPow a a K' n 0 :=
        hs.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (cBin_le ha0 ha1 (s - n))
          (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
          ((walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left C)
    _ = C * ∑' n : ℤ, walkPow a a K' n 0 := tsum_mul_left
    _ = C := by rw [walkPow_col_sum ha0 ha1 ha0 ha1 K' 0, mul_one]

/-- Step 1 of Theorem D: exact 1-step kernel identity for `cBin`. -/
lemma cBin_step_identity {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : ℤ) :
    cBin a y + ∑' j : ℕ, (1 - a) ^ (j + 1) * (cBin a (y + (j + 1)) - cBin a (y - (j + 1))) =
      walkKernel a a y 0 := by
  set ρ := 1 - a
  set r := 2 * ρ / (1 + ρ ^ 2)
  set C := a ^ 2 / (1 + ρ ^ 2)
  have ⟨hρ0, hρr, hr1⟩ := bin_eigRoot_bounds ha0 ha1
  have hr0 : 0 < r := hρ0.trans hρr
  have hρ1 : ρ < 1 := by linarith
  have ⟨_, h1mr, hrmr, _⟩ := bin_eig_algebraic_ids ha0 ha1
  have h1mρ2_eq : 1 - ρ ^ 2 = a * (2 - a) := by dsimp only [ρ]; ring
  have h1pρ2 : (1 + ρ ^ 2 : ℝ) ≠ 0 := by positivity
  have h2a : (2 - a : ℝ) ≠ 0 := by linarith
  have hrmr_ne : r - ρ ≠ 0 := by linarith
  by_cases hy : 0 ≤ y
  · -- Case y = q ≥ 0
    set q := y.natAbs
    have hyq : y = (q : ℤ) := (Int.natAbs_of_nonneg hy).symm
    rw [hyq]
    have hc_y : cBin a (q : ℤ) = C * r ^ q := by unfold cBin; dsimp only; simp [C, r, ρ]
    have hs1 : Summable (fun j : ℕ => ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1))) := by
      have heq : (fun j : ℕ => ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1))) =
          fun j : ℕ => (C * r ^ q) * (ρ * r) ^ (j + 1) := by
        ext j
        unfold cBin; dsimp only
        have hnn : (0 : ℤ) ≤ (q : ℤ) + ((j : ℤ) + 1) := by omega
        have habs : ((q : ℤ) + ((j : ℤ) + 1)).natAbs = q + (j + 1) := by omega
        simp only [hnn, ↓reduceIte, habs]
        rw [pow_add, mul_pow]; ring
      rw [heq]
      exact (summable_geom_succ (by positivity) (by nlinarith)).mul_left _
    have hs2 : Summable (fun j : ℕ => ρ ^ (j + 1) * cBin a ((q : ℤ) - (j + 1))) := by
      refine summable_of_ne_finset_zero (s := Finset.range q) fun j hj => ?_
      have hge : q ≤ j := by
        rw [Finset.mem_range] at hj; omega
      unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ (q : ℤ) - ((j : ℤ) + 1) := by omega
      simp only [hneg, ↓reduceIte, mul_zero]
    have hsplit : ∑' j : ℕ, ρ ^ (j + 1) * (cBin a ((q : ℤ) + (j + 1)) - cBin a ((q : ℤ) - (j + 1))) =
        (∑' j : ℕ, ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1))) -
          ∑' j : ℕ, ρ ^ (j + 1) * cBin a ((q : ℤ) - (j + 1)) := by
      have heq : (fun j : ℕ => ρ ^ (j + 1) * (cBin a ((q : ℤ) + (j + 1)) - cBin a ((q : ℤ) - (j + 1)))) =
          fun j : ℕ => ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1)) -
            ρ ^ (j + 1) * cBin a ((q : ℤ) - (j + 1)) := by
        ext j; ring
      rw [heq]
      exact hs1.tsum_sub hs2
    have hval1 : ∑' j : ℕ, ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1)) =
        C * r ^ q * (ρ * r / (1 - ρ * r)) := by
      have heq : (fun j : ℕ => ρ ^ (j + 1) * cBin a ((q : ℤ) + (j + 1))) =
          fun j : ℕ => (C * r ^ q) * (ρ * r) ^ (j + 1) := by
        ext j; unfold cBin; dsimp only
        have hnn : (0 : ℤ) ≤ (q : ℤ) + ((j : ℤ) + 1) := by omega
        have habs : ((q : ℤ) + ((j : ℤ) + 1)).natAbs = q + (j + 1) := by omega
        simp only [hnn, ↓reduceIte, habs]
        rw [pow_add, mul_pow]; ring
      rw [heq, tsum_mul_left, tsum_geom_succ (by positivity) (by nlinarith)]
    have hval2 : ∑' j : ℕ, ρ ^ (j + 1) * cBin a ((q : ℤ) - (j + 1)) =
        C * (ρ * (r ^ q - ρ ^ q) / (r - ρ)) := by
      rw [tsum_eq_sum (s := Finset.range q) (fun j hj => by
        rw [Finset.mem_range] at hj
        unfold cBin; dsimp only
        have hneg : ¬ (0 : ℤ) ≤ (q : ℤ) - ((j : ℤ) + 1) := by omega
        simp only [hneg, ↓reduceIte, mul_zero])]
      have hcongr : ∀ j ∈ Finset.range q,
          ρ ^ (j + 1) * cBin a ((q : ℤ) - (j + 1)) = C * (ρ ^ (j + 1) * r ^ (q - 1 - j)) := by
        intro j hj
        have hlt : j < q := Finset.mem_range.mp hj
        unfold cBin; dsimp only
        have hnn : (0 : ℤ) ≤ (q : ℤ) - ((j : ℤ) + 1) := by omega
        have habs : ((q : ℤ) - ((j : ℤ) + 1)).natAbs = q - 1 - j := by omega
        simp only [hnn, ↓reduceIte, habs]
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
      congr 1
      rw [eq_div_iff hrmr_ne, mul_comm]
      exact finset_geom_mix_sum_rev ρ r q
    rw [hc_y, hsplit, hval1, hval2, walkKernel_diag_formula ha0 ha1]
    simp only [sub_zero, Int.natAbs_natCast]
    rw [h1mr, hrmr, h1mρ2_eq]
    dsimp only [C, r, ρ]
    field_simp [ha0.ne', h1pρ2, h2a, hρ0.ne']
    ring
  · -- Case y = -(q + 1) < 0
    set q := (-y - 1).natAbs
    have hyq : y = -((q + 1 : ℕ) : ℤ) := by omega
    rw [hyq]
    have hc_y : cBin a (-((q + 1 : ℕ) : ℤ)) = 0 := by
      unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ -((q + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
    have hsub0 : ∀ j : ℕ, cBin a (-((q + 1 : ℕ) : ℤ) - (j + 1)) = 0 := by
      intro j; unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ -((q + 1 : ℕ) : ℤ) - ((j : ℤ) + 1) := by omega
      simp only [hneg, ↓reduceIte]
    simp_rw [hsub0, sub_zero]
    rw [hc_y, zero_add]
    have hs_pos : Summable (fun j : ℕ => ρ ^ (j + 1) * cBin a (-((q + 1 : ℕ) : ℤ) + (j + 1))) := by
      refine Summable.of_nonneg_of_le
        (fun j => mul_nonneg (pow_nonneg hρ0.le _) (cBin_nonneg ha0 ha1 _))
        (fun j => mul_le_mul_of_nonneg_left (cBin_le ha0 ha1 _) (pow_nonneg hρ0.le _))
        ((summable_geom_succ hρ0.le hρ1).mul_right C)
    rw [← hs_pos.sum_add_tsum_nat_add q]
    have hfin0 : ∑ j ∈ Finset.range q,
        ρ ^ (j + 1) * cBin a (-((q + 1 : ℕ) : ℤ) + (j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : j < q := Finset.mem_range.mp hj
      unfold cBin; dsimp only
      have hneg : ¬ (0 : ℤ) ≤ -((q + 1 : ℕ) : ℤ) + ((j : ℤ) + 1) := by omega
      simp only [hneg, ↓reduceIte, mul_zero]
    rw [hfin0, zero_add]
    have heq : (fun n : ℕ => ρ ^ (n + q + 1) * cBin a (-((q + 1 : ℕ) : ℤ) + ((n + q : ℕ) + 1))) =
        fun n : ℕ => (C * ρ ^ (q + 1)) * (ρ * r) ^ n := by
      ext n
      unfold cBin; dsimp only
      have hnn : (0 : ℤ) ≤ -((q + 1 : ℕ) : ℤ) + (((n + q : ℕ) : ℤ) + 1) := by omega
      have habs : (-((q + 1 : ℕ) : ℤ) + (((n + q : ℕ) : ℤ) + 1)).natAbs = n := by omega
      simp only [hnn, ↓reduceIte, habs]
      have hpow : ρ ^ (n + q + 1) = ρ ^ (q + 1) * ρ ^ n := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_pow]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)]
    rw [walkKernel_diag_formula ha0 ha1]
    simp only [sub_zero, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1mr, h1mρ2_eq]
    dsimp only [C, ρ]
    field_simp [ha0.ne', h1pρ2, h2a]

/-- Step 2 of Theorem D: exact 1-step recurrence for `sBin`. -/
lemma sBin_step_recurrence {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K' : ℕ) (d : ℤ) (b : ℕ) :
    (∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
        sBin a K' (x.natAbs + b)) -
      walkKernel a a d 0 * walkPow a a (K' + 1) (b : ℤ) 0 =
    sBin a (K' + 1) (d.natAbs + b) := by
  set ρ := 1 - a
  set C := a ^ 2 / (1 + ρ ^ 2)
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  -- Reduce to d ≥ 0 by symmetry x ↦ -x
  suffices hnat : ∀ m : ℕ,
      (∑' x : ℤ, walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) *
          sBin a K' (x.natAbs + b)) -
        walkKernel a a (m : ℤ) 0 * walkPow a a (K' + 1) (b : ℤ) 0 =
      sBin a (K' + 1) ((m : ℤ) + b) by
    by_cases hd : 0 ≤ d
    · have hdeq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have h := hnat d.natAbs
      conv_lhs => rw [← hdeq]
      exact h
    · have hdeq : (d.natAbs : ℤ) = -d := by omega
      have h := hnat d.natAbs
      rw [hdeq] at h
      have hlhs : ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
            sBin a K' (x.natAbs + b) =
          ∑' y : ℤ, walkKernel a a (-d) y * (if y = 0 then (2 : ℝ) else 1) *
            sBin a K' (y.natAbs + b) := by
        calc ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
              sBin a K' (x.natAbs + b)
            = ∑' y : ℤ, walkKernel a a d (-y) * (if -y = 0 then (2 : ℝ) else 1) *
                sBin a K' ((-y).natAbs + b) := (tsum_int_neg _).symm
          _ = ∑' y : ℤ, walkKernel a a (-d) y * (if y = 0 then (2 : ℝ) else 1) *
                sBin a K' (y.natAbs + b) := by
              congr 1; ext y
              have hwk : walkKernel a a d (-y) = walkKernel a a (-d) y := by
                simpa using walkKernel_neg_symm ha0 ha1 (-d) y
              rw [hwk]
              simp only [neg_eq_zero, Int.natAbs_neg]
      have hwk0 : walkKernel a a d 0 = walkKernel a a (-d) 0 := by
        simpa using walkKernel_neg_symm ha0 ha1 (-d) 0
      rw [hlhs, hwk0, hdeq]
      exact h
  intro m
  -- 1. Compute unfolded convolution ∑' x, P(m, x) * sBin(x + b) = sBin(K'+1, m + b)
  have hconv : ∑' x : ℤ, walkKernel a a (m : ℤ) x * sBin a K' (x + b) =
      sBin a (K' + 1) ((m : ℤ) + b) := by
    have hterm : ∀ x : ℤ, walkKernel a a (m : ℤ) x * sBin a K' (x + b) =
        ∑' k' : ℤ, walkKernel a a (m : ℤ) x * (cBin a k' * walkPow a a K' (x + b - k') 0) := by
      intro x
      rw [sBin_eq_tsum_int ha0 ha1 K' (x + b), ← tsum_mul_left]
    simp_rw [hterm]
    have hnonneg : ∀ x k' : ℤ,
        0 ≤ walkKernel a a (m : ℤ) x * (cBin a k' * walkPow a a K' (x + b - k') 0) := fun x k' =>
      mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x)
        (mul_nonneg (cBin_nonneg ha0 ha1 k') (walkPow_nonneg ha0 ha1 ha0 ha1 K' _ 0))
    have hrow : ∀ x : ℤ,
        Summable (fun k' : ℤ => walkKernel a a (m : ℤ) x *
          (cBin a k' * walkPow a a K' (x + b - k') 0)) := by
      intro x
      refine (Summable.of_nonneg_of_le
        (fun k' => mul_nonneg (cBin_nonneg ha0 ha1 k') (walkPow_nonneg ha0 ha1 ha0 ha1 K' _ 0))
        (fun k' => by
          calc cBin a k' * walkPow a a K' (x + b - k') 0
              ≤ cBin a k' * 1 := mul_le_mul_of_nonneg_left
                (walkPow_le_one ha0 ha1 ha0 ha1 K' _ 0) (cBin_nonneg ha0 ha1 k')
            _ = cBin a k' := mul_one _)
        (cBin_summable ha0 ha1)).mul_left _
    have houter : Summable (fun x : ℤ =>
        ∑' k' : ℤ, walkKernel a a (m : ℤ) x * (cBin a k' * walkPow a a K' (x + b - k') 0)) := by
      have heq : (fun x : ℤ => ∑' k' : ℤ, walkKernel a a (m : ℤ) x *
            (cBin a k' * walkPow a a K' (x + b - k') 0)) =
          fun x : ℤ => walkKernel a a (m : ℤ) x * sBin a K' (x + b) := by
        ext x; exact (hterm x).symm
      rw [heq]
      exact Summable.of_nonneg_of_le
        (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x)
          (sBin_nonneg_and_le ha0 ha1 K' (x + b)).1)
        (fun x => mul_le_mul_of_nonneg_left (sBin_nonneg_and_le ha0 ha1 K' (x + b)).2
          (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x))
        ((walkKernel_summable_right ha0 ha1 ha0 ha1 (m : ℤ)).mul_right C)
    rw [tsum_comm_of_nonneg hnonneg hrow houter, sBin_eq_tsum_int ha0 ha1 (K' + 1) ((m : ℤ) + b)]
    congr 1; ext k'
    have hfactor : (fun x : ℤ => walkKernel a a (m : ℤ) x *
          (cBin a k' * walkPow a a K' (x + b - k') 0)) =
        fun x : ℤ => cBin a k' * (walkKernel a a (m : ℤ) x * walkPow a a K' x (k' - b)) := by
      ext x
      have hsh : walkPow a a K' (x + b - k') 0 = walkPow a a K' x (k' - b) := by
        rw [walkPow_shift a a K' x (k' - b)]
        congr 1; ring
      rw [hsh]; ring
    rw [hfactor, tsum_mul_left]
    congr 1
    calc ∑' x : ℤ, walkKernel a a (m : ℤ) x * walkPow a a K' x (k' - b)
        = walkPow a a (K' + 1) (m : ℤ) (k' - b) := rfl
      _ = walkPow a a (K' + 1) ((m : ℤ) + b - k') 0 := by
          rw [walkPow_shift a a (K' + 1) (m : ℤ) (k' - b)]
          congr 1; ring
  -- 2. Subtract unfolded convolution from folded sum
  have hs_fold : Summable (fun x : ℤ =>
      walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) * sBin a K' (x.natAbs + b)) :=
    Summable.of_nonneg_of_le
      (fun x =>
        mul_nonneg
          (mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x)
            (by split_ifs <;> norm_num))
          (sBin_nonneg_and_le ha0 ha1 K' (x.natAbs + b)).1)
      (fun x => by
        have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x
        have hB0 : 0 ≤ (if x = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
        have hB : (if x = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
        have hS0 := (sBin_nonneg_and_le ha0 ha1 K' (x.natAbs + b)).1
        have hS := (sBin_nonneg_and_le ha0 ha1 K' (x.natAbs + b)).2
        have h1 : walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) ≤
            walkKernel a a (m : ℤ) x * 2 := mul_le_mul_of_nonneg_left hB hwk
        calc walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) * sBin a K' (x.natAbs + b)
            ≤ (walkKernel a a (m : ℤ) x * 2) * C :=
              mul_le_mul h1 hS hS0 (mul_nonneg hwk (by norm_num))
          _ = walkKernel a a (m : ℤ) x * (2 * C) := by ring)
      ((walkKernel_summable_right ha0 ha1 ha0 ha1 (m : ℤ)).mul_right (2 * C))
  have hs_unfold : Summable (fun x : ℤ => walkKernel a a (m : ℤ) x * sBin a K' (x + b)) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x)
        (sBin_nonneg_and_le ha0 ha1 K' _).1)
      (fun x => mul_le_mul_of_nonneg_left (sBin_nonneg_and_le ha0 ha1 K' _).2
        (walkKernel_nonneg ha0 ha1 ha0 ha1 (m : ℤ) x))
      ((walkKernel_summable_right ha0 ha1 ha0 ha1 (m : ℤ)).mul_right C)
  -- Show difference equals walkKernel a a m 0 * walkPow a a (K'+1) b 0
  suffices hdiff :
      (∑' x : ℤ, walkKernel a a (m : ℤ) x * (if x = 0 then (2 : ℝ) else 1) *
          sBin a K' (x.natAbs + b)) -
        (∑' x : ℤ, walkKernel a a (m : ℤ) x * sBin a K' (x + b)) =
      walkKernel a a (m : ℤ) 0 * walkPow a a (K' + 1) (b : ℤ) 0 by
    linarith
  rw [← hs_fold.tsum_sub hs_unfold, tsum_int_split_zero _ (hs_fold.sub hs_unfold)]
  -- Positive x > 0 terms vanish identically
  have hpos0 : ∑' n : ℕ,
      (walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
          (if ((n + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) *
            sBin a K' (((n + 1 : ℕ) : ℤ).natAbs + b) -
        walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
          sBin a K' (((n + 1 : ℕ) : ℤ) + b)) = 0 := by
    have heq : (fun n : ℕ =>
        walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
          (if ((n + 1 : ℕ) : ℤ) = 0 then (2 : ℝ) else 1) *
            sBin a K' (((n + 1 : ℕ) : ℤ).natAbs + b) -
        walkKernel a a (m : ℤ) ((n + 1 : ℕ) : ℤ) *
          sBin a K' (((n + 1 : ℕ) : ℤ) + b)) = fun _ => 0 := by
      ext n
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, mul_one, Int.natAbs_natCast, sub_self]
    rw [heq, tsum_zero]
  rw [hpos0, add_zero]
  -- Simplify x = 0 term and x = -(j + 1) terms
  have hzero : walkKernel a a (m : ℤ) 0 * (if (0 : ℤ) = 0 then (2 : ℝ) else 1) *
        sBin a K' ((0 : ℤ).natAbs + b) -
      walkKernel a a (m : ℤ) 0 * sBin a K' (0 + b) =
      walkKernel a a (m : ℤ) 0 * sBin a K' (b : ℤ) := by
    simp; ring
  have hneg : ∀ j : ℕ,
      walkKernel a a (m : ℤ) (-((j + 1 : ℕ) : ℤ)) *
          (if (-((j + 1 : ℕ) : ℤ)) = 0 then (2 : ℝ) else 1) *
            sBin a K' ((-((j + 1 : ℕ) : ℤ)).natAbs + b) -
        walkKernel a a (m : ℤ) (-((j + 1 : ℕ) : ℤ)) *
          sBin a K' (-((j + 1 : ℕ) : ℤ) + b) =
      walkKernel a a (m : ℤ) 0 *
        (ρ ^ (j + 1) * (sBin a K' ((b : ℤ) + (j + 1)) - sBin a K' ((b : ℤ) - (j + 1)))) := by
    intro j
    have hne : (-((j + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have hwk : walkKernel a a (m : ℤ) (-((j + 1 : ℕ) : ℤ)) =
        walkKernel a a (m : ℤ) 0 * ρ ^ (j + 1) := by
      rw [walkKernel_diag_formula ha0 ha1, walkKernel_diag_formula ha0 ha1]
      have habs : ((m : ℤ) - -((j + 1 : ℕ) : ℤ)).natAbs = m + (j + 1) := by omega
      simp only [habs, sub_zero, Int.natAbs_natCast]
      rw [pow_add]; ring
    have ha1_eq : (((-((j + 1 : ℕ) : ℤ)).natAbs : ℤ) + (b : ℤ)) = (b : ℤ) + ((j : ℤ) + 1) := by
      have habs : (-((j + 1 : ℕ) : ℤ)).natAbs = j + 1 := by omega
      rw [habs]; push_cast; ring
    have ha2_eq : (-((j + 1 : ℕ) : ℤ) + (b : ℤ)) = (b : ℤ) - ((j : ℤ) + 1) := by
      push_cast; ring
    simp only [hne, ↓reduceIte, mul_one, hwk, ha1_eq, ha2_eq]
    ring
  rw [hzero]
  simp_rw [hneg]
  rw [tsum_mul_left, ← mul_add]
  congr 1
  -- 3. Apply signed Fubini + Step 1 (`cBin_step_identity`)
  have hinner_diff : ∀ j : ℕ,
      ρ ^ (j + 1) * (sBin a K' ((b : ℤ) + (j + 1)) - sBin a K' ((b : ℤ) - (j + 1))) =
      ∑' n : ℤ, ρ ^ (j + 1) *
        (cBin a ((b : ℤ) - n + (j + 1)) - cBin a ((b : ℤ) - n - (j + 1))) *
        walkPow a a K' n 0 := by
    intro j
    rw [sBin_eq_tsum_conv ha0 ha1 K', sBin_eq_tsum_conv ha0 ha1 K']
    have hsA : Summable (fun n : ℤ => cBin a ((b : ℤ) + (j + 1) - n) * walkPow a a K' n 0) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (cBin_nonneg ha0 ha1 _) (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
        (fun n => mul_le_mul_of_nonneg_right (cBin_le ha0 ha1 _)
          (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
        ((walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left C)
    have hsB : Summable (fun n : ℤ => cBin a ((b : ℤ) - (j + 1) - n) * walkPow a a K' n 0) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (cBin_nonneg ha0 ha1 _) (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
        (fun n => mul_le_mul_of_nonneg_right (cBin_le ha0 ha1 _)
          (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
        ((walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left C)
    rw [← hsA.tsum_sub hsB, ← tsum_mul_left]
    congr 1; ext n
    have h1 : (b : ℤ) + (j + 1) - n = (b : ℤ) - n + (j + 1) := by ring
    have h2 : (b : ℤ) - (j + 1) - n = (b : ℤ) - n - (j + 1) := by ring
    rw [h1, h2]; ring
  simp_rw [hinner_diff]
  have hprod_abs : Summable (fun p : ℕ × ℤ =>
      |ρ ^ (p.1 + 1) * (cBin a ((b : ℤ) - p.2 + (p.1 + 1)) -
        cBin a ((b : ℤ) - p.2 - (p.1 + 1))) * walkPow a a K' p.2 0|) := by
    have hmaj : Summable (fun p : ℕ × ℤ => (2 * C) * (ρ ^ (p.1 + 1) * walkPow a a K' p.2 0)) := by
      refine (Summable.mul_left (2 * C) ?_)
      rw [summable_prod_of_nonneg (fun p =>
        mul_nonneg (pow_nonneg hρ0.le _) (walkPow_nonneg ha0 ha1 ha0 ha1 K' p.2 0))]
      refine ⟨fun j => (walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left (ρ ^ (j + 1)), ?_⟩
      have heq : (fun j : ℕ => ∑' n : ℤ, ρ ^ (j + 1) * walkPow a a K' n 0) =
          fun j : ℕ => ρ ^ (j + 1) := by
        ext j; rw [tsum_mul_left, walkPow_col_sum ha0 ha1 ha0 ha1 K' 0, mul_one]
      rw [heq]
      exact summable_geom_succ hρ0.le hρ1
    refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => ?_) hmaj
    have hdiff_le : |cBin a ((b : ℤ) - p.2 + (p.1 + 1)) -
        cBin a ((b : ℤ) - p.2 - (p.1 + 1))| ≤ 2 * C := by
      have h1 := cBin_nonneg ha0 ha1 ((b : ℤ) - p.2 + (p.1 + 1))
      have h2 := cBin_le ha0 ha1 ((b : ℤ) - p.2 + (p.1 + 1))
      have h3 := cBin_nonneg ha0 ha1 ((b : ℤ) - p.2 - (p.1 + 1))
      have h4 := cBin_le ha0 ha1 ((b : ℤ) - p.2 - (p.1 + 1))
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0.le _),
      abs_of_nonneg (walkPow_nonneg ha0 ha1 ha0 ha1 K' p.2 0)]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hρ0.le (p.1 + 1))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (walkPow_nonneg ha0 ha1 ha0 ha1 K' p.2 0)
    linarith
  have hcomm : ∑' n : ℤ, ∑' j : ℕ,
      ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
        cBin a ((b : ℤ) - n - (j + 1))) * walkPow a a K' n 0 =
    ∑' j : ℕ, ∑' n : ℤ,
      ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
        cBin a ((b : ℤ) - n - (j + 1))) * walkPow a a K' n 0 :=
    (hprod_abs.of_abs).tsum_comm
  rw [← hcomm, sBin_eq_tsum_conv ha0 ha1 K' (b : ℤ)]
  have hs_n1 : Summable (fun n : ℤ => cBin a ((b : ℤ) - n) * walkPow a a K' n 0) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (cBin_nonneg ha0 ha1 _) (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
      (fun n => mul_le_mul_of_nonneg_right (cBin_le ha0 ha1 _)
        (walkPow_nonneg ha0 ha1 ha0 ha1 K' n 0))
      ((walkPow_summable_left ha0 ha1 ha0 ha1 K' 0).mul_left C)
  have hs_n2 : Summable (fun n : ℤ =>
      ∑' j : ℕ, ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
        cBin a ((b : ℤ) - n - (j + 1))) * walkPow a a K' n 0) := by
    have hswap := summable_prod_swap (f := fun (j : ℕ) (n : ℤ) =>
      |ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
        cBin a ((b : ℤ) - n - (j + 1))) * walkPow a a K' n 0|) hprod_abs
    have hsplit := (summable_prod_of_nonneg (fun p : ℤ × ℕ => abs_nonneg _)).mp hswap
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hsplit.2
    exact abs_tsum_le_tsum_abs (hsplit.1 n)
  rw [← hs_n1.tsum_add hs_n2]
  calc ∑' n : ℤ,
        (cBin a ((b : ℤ) - n) * walkPow a a K' n 0 +
          ∑' j : ℕ, ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
            cBin a ((b : ℤ) - n - (j + 1))) * walkPow a a K' n 0)
      = ∑' n : ℤ,
          (cBin a ((b : ℤ) - n) +
            ∑' j : ℕ, ρ ^ (j + 1) * (cBin a ((b : ℤ) - n + (j + 1)) -
              cBin a ((b : ℤ) - n - (j + 1)))) * walkPow a a K' n 0 := by
        congr 1; ext n
        rw [tsum_mul_right, ← add_mul]
    _ = ∑' n : ℤ, walkKernel a a ((b : ℤ) - n) 0 * walkPow a a K' n 0 := by
        congr 1; ext n
        rw [cBin_step_identity ha0 ha1 ((b : ℤ) - n)]
    _ = ∑' n : ℤ, walkKernel a a (b : ℤ) n * walkPow a a K' n 0 := by
        congr 1; ext n
        rw [walkKernel_shift a a (b : ℤ) n]
    _ = walkPow a a (K' + 1) (b : ℤ) 0 := rfl

/-- Exact 1-step recurrence for `collRemBin`. -/
lemma collRemBin_recurrence {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K' : ℕ) (d k : ℤ) :
    collRemBin a (K' + 2) d k =
      (∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          collRemBin a (K' + 1) x k) +
        walkKernel a a d 0 * walkPow a a (K' + 1) 0 k := by
  have hlhs_def : collRemBin a (K' + 2) d k =
      (∑' x : ℤ, walkKernel a a d x *
        ((if x = 0 then (2 : ℝ) else 1) *
          ∑' y : ℤ, walkKernel a a x y * transferPowBin a a K' y k)) -
      ∑' x : ℤ, walkKernel a a d x * walkPow a a (K' + 1) x k := rfl
  rw [hlhs_def]
  have h1 : ∀ x : ℤ,
      walkKernel a a d x *
        ((if x = 0 then (2 : ℝ) else 1) *
          ∑' y : ℤ, walkKernel a a x y * transferPowBin a a K' y k) =
      walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * collRemBin a (K' + 1) x k +
        walkKernel a a d x * walkPow a a (K' + 1) x k +
        (if x = 0 then walkKernel a a d 0 * walkPow a a (K' + 1) 0 k else 0) := by
    intro x
    have hcr : collRemBin a (K' + 1) x k =
        (∑' y : ℤ, walkKernel a a x y * transferPowBin a a K' y k) - walkPow a a (K' + 1) x k := rfl
    rw [hcr]
    by_cases hx : x = 0
    · subst hx; simp; ring
    · simp [hx]; ring
  simp_rw [h1]
  have hcr_nonneg : ∀ x : ℤ, 0 ≤ collRemBin a (K' + 1) x k := by
    intro x
    simp only [collRemBin, walkPow]
    have hs_w : Summable (fun y : ℤ => walkKernel a a x y * walkPow a a K' y k) :=
      Summable.of_nonneg_of_le
        (fun y => mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 x y)
          (walkPow_nonneg ha0 ha1 ha0 ha1 K' y k))
        (fun y => by
          calc walkKernel a a x y * walkPow a a K' y k
              ≤ walkKernel a a x y * 1 := mul_le_mul_of_nonneg_left
                (walkPow_le_one ha0 ha1 ha0 ha1 K' y k) (walkKernel_nonneg ha0 ha1 ha0 ha1 x y)
            _ = walkKernel a a x y := mul_one _)
        (walkKernel_summable_right ha0 ha1 ha0 ha1 x)
    have hs_t := walkKernel_mul_transferPowBin_summable ha0 ha1 ha0 ha1 K' x k
    have hle := hs_w.tsum_le_tsum
      (fun y => mul_le_mul_of_nonneg_left
        (walkPow_le_transferPowBin ha0 ha1 ha0 ha1 K' y k)
        (walkKernel_nonneg ha0 ha1 ha0 ha1 x y)) hs_t
    linarith
  have hcr_le : ∀ x : ℤ, collRemBin a (K' + 1) x k ≤ (2 : ℝ) ^ K' := by
    intro x
    simp only [collRemBin]
    have hle_t : ∑' y : ℤ, walkKernel a a x y * transferPowBin a a K' y k ≤ (2 : ℝ) ^ K' := by
      have hs_t := walkKernel_mul_transferPowBin_summable ha0 ha1 ha0 ha1 K' x k
      calc ∑' y : ℤ, walkKernel a a x y * transferPowBin a a K' y k
          ≤ ∑' y : ℤ, walkKernel a a x y * (2 : ℝ) ^ K' :=
            hs_t.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left
              (transferPowBin_nonneg_and_le ha0 ha1 ha0 ha1 K' y k).2
              (walkKernel_nonneg ha0 ha1 ha0 ha1 x y))
              ((walkKernel_summable_right ha0 ha1 ha0 ha1 x).mul_right _)
        _ = (2 : ℝ) ^ K' := by
            rw [tsum_mul_right, walkKernel_row_sum ha0 ha1 ha0 ha1 x, one_mul]
    linarith [walkPow_nonneg ha0 ha1 ha0 ha1 (K' + 1) x k]
  have hsA : Summable (fun x : ℤ =>
      walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * collRemBin a (K' + 1) x k) :=
    Summable.of_nonneg_of_le
      (fun x => by
        have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 d x
        have hB : 0 ≤ (if x = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
        have hC := hcr_nonneg x
        positivity)
      (fun x => by
        have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 d x
        have hB : (if x = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
        have hC0 := hcr_nonneg x
        have hC := hcr_le x
        calc walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * collRemBin a (K' + 1) x k
            ≤ walkKernel a a d x * 2 * (2 : ℝ) ^ K' := by gcongr
          _ = walkKernel a a d x * (2 * (2 : ℝ) ^ K') := by ring)
      ((walkKernel_summable_right ha0 ha1 ha0 ha1 d).mul_right _)
  have hsB : Summable (fun x : ℤ => walkKernel a a d x * walkPow a a (K' + 1) x k) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 d x)
        (walkPow_nonneg ha0 ha1 ha0 ha1 (K' + 1) x k))
      (fun x => by
        calc walkKernel a a d x * walkPow a a (K' + 1) x k
            ≤ walkKernel a a d x * 1 := mul_le_mul_of_nonneg_left
              (walkPow_le_one ha0 ha1 ha0 ha1 (K' + 1) x k)
              (walkKernel_nonneg ha0 ha1 ha0 ha1 d x)
          _ = walkKernel a a d x := mul_one _)
      (walkKernel_summable_right ha0 ha1 ha0 ha1 d)
  have hsC : Summable (fun x : ℤ =>
      if x = 0 then walkKernel a a d 0 * walkPow a a (K' + 1) 0 k else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun x hx => by simp_all)
  rw [(hsA.add hsB).tsum_add hsC, hsA.tsum_add hsB, tsum_ite_eq]
  ring

/-- **Theorem D (Binary, Exact Identity):** pure algebraic induction with zero integrals. -/
theorem discrete_collision_remainder_identity_binary
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ (K : ℕ), 1 ≤ K → ∀ (d k : ℤ),
      let ρ := 1 - a
      let r := 2 * ρ / (1 + ρ ^ 2)
      let Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
      collRemBin a K d k =
        ((1 - r ^ 2) / 2) * Λ ^ K * r ^ (d.natAbs + k.natAbs) -
          (a ^ 2 / (1 + ρ ^ 2)) *
            ∑' m : ℕ, r ^ m * walkPow a a (K - 1) ((d.natAbs + k.natAbs : ℤ) - m) 0
  | 0, hK, _, _ => by omega
  | 1, _, d, k => by
    dsimp only
    set ρ := 1 - a
    set r := 2 * ρ / (1 + ρ ^ 2)
    set Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
    have hcr1 : collRemBin a 1 d k = 0 := by
      simp only [collRemBin, transferPowBin, walkPow]
      have h : (fun x : ℤ => walkKernel a a d x * (if x = k then (1 : ℝ) else 0)) =
          fun x => if x = k then walkKernel a a d x else 0 := by
        ext x; split_ifs <;> simp
      rw [h, sub_self]
    rw [hcr1]
    have hsum0 : ∑' m : ℕ, r ^ m * walkPow a a 0 ((d.natAbs + k.natAbs : ℤ) - m) 0 =
        r ^ (d.natAbs + k.natAbs) := by
      simp only [walkPow]
      have heq : (fun m : ℕ => r ^ m * (if ((d.natAbs + k.natAbs : ℤ) - m) = 0 then (1 : ℝ) else 0)) =
          fun m : ℕ => if m = d.natAbs + k.natAbs then r ^ m else 0 := by
        ext m
        have hcond : (((d.natAbs + k.natAbs : ℤ) - m) = 0) ↔ (m = d.natAbs + k.natAbs) := by omega
        simp only [hcond]
        split_ifs <;> simp
      rw [heq, tsum_ite_eq]
    rw [show 1 - 1 = 0 by omega, hsum0, pow_one]
    have ⟨_, _, _, hbase⟩ := bin_eig_algebraic_ids ha0 ha1
    linarith [congrArg (· * r ^ (d.natAbs + k.natAbs)) hbase]
  | K' + 2, _, d, k => by
    set ρ := 1 - a
    set r := 2 * ρ / (1 + ρ ^ 2)
    set Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
    have hih := discrete_collision_remainder_identity_binary a ha0 ha1 (K' + 1) (by omega)
    rw [collRemBin_recurrence ha0 ha1 K' d k]
    have hih' : ∀ x : ℤ, collRemBin a (K' + 1) x k =
        ((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs) -
          sBin a K' (x.natAbs + k.natAbs) := by
      intro x
      have h := hih x k
      simpa only [show K' + 1 - 1 = K' by omega, sBin] using h
    simp_rw [hih']
    have ⟨hρ0, hρr, hr1⟩ := bin_eigRoot_bounds ha0 ha1
    have hr0 : 0 < r := hρ0.trans hρr
    have hs_eig : Summable (fun x : ℤ =>
        walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs))) := by
      set A := ((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ k.natAbs
      have hA0 : 0 ≤ A := by
        have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
        have hΛ0 : 0 ≤ Λ := by positivity
        positivity
      refine Summable.of_nonneg_of_le
        (fun x => by
          have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 d x
          have hB : 0 ≤ (if x = 0 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
          have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
          have hΛ0 : 0 ≤ Λ := by positivity
          positivity)
        (fun x => by
          have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 d x
          have hB : (if x = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
          have hrp : r ^ x.natAbs ≤ 1 := pow_le_one₀ hr0.le hr1.le
          have heq : walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
              (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs)) =
              walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * (A * r ^ x.natAbs) := by
            rw [pow_add]; ring
          rw [heq]
          calc walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * (A * r ^ x.natAbs)
              ≤ walkKernel a a d x * 2 * (A * 1) := by gcongr
            _ = walkKernel a a d x * (2 * A) := by ring)
        ((walkKernel_summable_right ha0 ha1 ha0 ha1 d).mul_right (2 * A))
    have hs_s : Summable (fun x : ℤ =>
        walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * sBin a K' (x.natAbs + k.natAbs)) :=
      Summable.of_nonneg_of_le
        (fun x =>
          mul_nonneg
            (mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 d x) (by split_ifs <;> norm_num))
            (sBin_nonneg_and_le ha0 ha1 K' ((x.natAbs : ℤ) + (k.natAbs : ℤ))).1)
        (fun x => by
          have hwk := walkKernel_nonneg ha0 ha1 ha0 ha1 d x
          have hB : (if x = 0 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
          have hS0 := (sBin_nonneg_and_le ha0 ha1 K' ((x.natAbs : ℤ) + (k.natAbs : ℤ))).1
          have hS := (sBin_nonneg_and_le ha0 ha1 K' ((x.natAbs : ℤ) + (k.natAbs : ℤ))).2
          have h1 : walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) ≤
              walkKernel a a d x * 2 := mul_le_mul_of_nonneg_left hB hwk
          calc walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * sBin a K' (x.natAbs + k.natAbs)
              ≤ (walkKernel a a d x * 2) * (a ^ 2 / (1 + ρ ^ 2)) :=
                mul_le_mul h1 hS hS0 (mul_nonneg hwk (by norm_num))
            _ = walkKernel a a d x * (2 * (a ^ 2 / (1 + ρ ^ 2))) := by ring)
        ((walkKernel_summable_right ha0 ha1 ha0 ha1 d).mul_right (2 * (a ^ 2 / (1 + ρ ^ 2))))
    have hsplit : ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs) -
            sBin a K' (x.natAbs + k.natAbs)) =
        (∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs))) -
        ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          sBin a K' (x.natAbs + k.natAbs) := by
      have heq : (fun x : ℤ => walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
            (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs) -
              sBin a K' (x.natAbs + k.natAbs))) =
          fun x : ℤ => walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
              (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs)) -
            walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
              sBin a K' (x.natAbs + k.natAbs) := by
        ext x; ring
      rw [heq]
      exact hs_eig.tsum_sub hs_s
    rw [hsplit]
    have heig_val : ∑' x : ℤ, walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
          (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs)) =
        ((1 - r ^ 2) / 2) * Λ ^ (K' + 2) * r ^ (d.natAbs + k.natAbs) := by
      have hfactor : (fun x : ℤ => walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) *
            (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ (x.natAbs + k.natAbs))) =
          fun x : ℤ => (((1 - r ^ 2) / 2) * Λ ^ (K' + 1) * r ^ k.natAbs) *
            (walkKernel a a d x * (if x = 0 then (2 : ℝ) else 1) * r ^ x.natAbs) := by
        ext x; rw [pow_add]; ring
      rw [hfactor, tsum_mul_left, binary_eigenfunction_identity ha0 ha1 d]
      rw [pow_add, pow_succ]
      ring
    have hwp_sym : walkPow a a (K' + 1) 0 k = walkPow a a (K' + 1) (k.natAbs : ℤ) 0 := by
      rw [walkPow_symm ha0 ha1 (K' + 1) 0 k]
      by_cases hk : 0 ≤ k
      · rw [Int.natAbs_of_nonneg hk]
      · have hneg : (k.natAbs : ℤ) = -k := by omega
        rw [hneg]
        simpa using (walkPow_neg_symm ha0 ha1 (K' + 1) k 0).symm
    have hstep := sBin_step_recurrence ha0 ha1 K' d k.natAbs
    rw [heig_val, hwp_sym]
    have hgoal_sBin : sBin a (K' + 1) (d.natAbs + k.natAbs) =
        (a ^ 2 / (1 + ρ ^ 2)) *
          ∑' m : ℕ, r ^ m * walkPow a a (K' + 2 - 1) ((d.natAbs + k.natAbs : ℤ) - m) 0 := by
      dsimp only [ρ, r]
      simp only [sBin, show K' + 2 - 1 = K' + 1 by omega]
    rw [← hgoal_sBin]
    linarith

/-- **Theorem D (Binary, Universal Pointwise Rank-1 Bound):**
`0 ≤ collRemBin a K d k ≤ ((1 - r^2) / 2) * Λ^K * r^|d| * r^|k|` for ALL `a ∈ (0, 1)`, `K ≥ 1`. -/
theorem discrete_collision_remainder_le_binary
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (K : ℕ) (hK : 1 ≤ K) (d k : ℤ) :
    let ρ := 1 - a
    let r := 2 * ρ / (1 + ρ ^ 2)
    let Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
    0 ≤ collRemBin a K d k ∧
    collRemBin a K d k ≤ ((1 - r ^ 2) / 2) * Λ ^ K * r ^ d.natAbs * r ^ k.natAbs := by
  dsimp only
  set ρ := 1 - a
  set r := 2 * ρ / (1 + ρ ^ 2)
  set Λ := 2 * (1 + ρ ^ 2) / (2 - a) ^ 2
  have ⟨hρ0, hρr, _⟩ := bin_eigRoot_bounds ha0 ha1
  have hr0 : 0 ≤ r := (hρ0.trans hρr).le
  constructor
  · cases K with
    | zero => omega
    | succ K' =>
      simp only [collRemBin, walkPow]
      have hs_w : Summable (fun x : ℤ => walkKernel a a d x * walkPow a a K' x k) :=
        Summable.of_nonneg_of_le
          (fun x => mul_nonneg (walkKernel_nonneg ha0 ha1 ha0 ha1 d x)
            (walkPow_nonneg ha0 ha1 ha0 ha1 K' x k))
          (fun x => by
            calc walkKernel a a d x * walkPow a a K' x k
                ≤ walkKernel a a d x * 1 := mul_le_mul_of_nonneg_left
                  (walkPow_le_one ha0 ha1 ha0 ha1 K' x k) (walkKernel_nonneg ha0 ha1 ha0 ha1 d x)
              _ = walkKernel a a d x := mul_one _)
          (walkKernel_summable_right ha0 ha1 ha0 ha1 d)
      have hs_t := walkKernel_mul_transferPowBin_summable ha0 ha1 ha0 ha1 K' d k
      have hle := hs_w.tsum_le_tsum
        (fun x => mul_le_mul_of_nonneg_left
          (walkPow_le_transferPowBin ha0 ha1 ha0 ha1 K' x k)
          (walkKernel_nonneg ha0 ha1 ha0 ha1 d x)) hs_t
      linarith
  · have hid := discrete_collision_remainder_identity_binary a ha0 ha1 K hK d k
    dsimp only at hid
    rw [hid]
    have hrem_nn : 0 ≤ (a ^ 2 / (1 + ρ ^ 2)) *
        ∑' m : ℕ, r ^ m * walkPow a a (K - 1) ((d.natAbs + k.natAbs : ℤ) - m) 0 := by
      refine mul_nonneg (by positivity) (tsum_nonneg fun m => ?_)
      exact mul_nonneg (pow_nonneg hr0 m) (walkPow_nonneg ha0 ha1 ha0 ha1 (K - 1) _ 0)
    have hpow : ((1 - r ^ 2) / 2) * Λ ^ K * r ^ (d.natAbs + k.natAbs) =
        ((1 - r ^ 2) / 2) * Λ ^ K * r ^ d.natAbs * r ^ k.natAbs := by
      rw [pow_add]; ring
    linarith

end ShannonInvestigations.CubicDeletionRate
