import ShannonInvestigations.Statements.HighDeletionLimitStatement
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite Discrete Shannon Information Theory Toolkit

Self-contained finite-sum entropy, conditional entropy, mutual information, Gibbs' inequality,
chain rule, data processing inequality, and conditioned probability distributions on finite
probability spaces `(Ω, μ)` with `[Fintype Ω]` and `IsDist μ`.

Random variables `X : Ω → α` only require `[DecidableEq α]` (no `[Fintype α]` needed), so
`List Bool`, products, and `Fin r → Bool` all work uniformly without subtype coercions.
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators

/-! ### Part 1: Elementary `hBit` and Cross-Entropy (Gibbs' Inequality) -/

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma hBit_eq_negMulLog_div (x : ℝ) : hBit x = Real.negMulLog x / Real.log 2 := by
  simp only [hBit, Real.negMulLog, Real.logb]
  ring

@[simp] lemma hBit_zero : hBit 0 = 0 := by
  simp [hBit]

@[simp] lemma hBit_one : hBit 1 = 0 := by
  simp [hBit]

lemma hBit_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ hBit x := by
  rw [hBit_eq_negMulLog_div]
  exact div_nonneg (Real.negMulLog_nonneg h0 h1) log_two_pos.le

lemma hBit_mul (x y : ℝ) : hBit (x * y) = y * hBit x + x * hBit y := by
  simp only [hBit_eq_negMulLog_div, Real.negMulLog_mul]
  ring

lemma hBit_le_crossEnt_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : p ≠ 0 → q ≠ 0) :
    (p - q) / Real.log 2 ≤ -p * Real.logb 2 q - hBit p := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_sub, neg_zero, zero_mul, hBit_zero, sub_self]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hlog2.le
  · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm (hsupp hp_pos.ne'))
    have h1 : Real.log (q / p) ≤ q / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have h2 : p - q ≤ p * (Real.log p - Real.log q) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hmul
      have hqp : p * (q / p - 1) = q - p := by field_simp
      linarith
    have hrhs : -p * Real.logb 2 q - hBit p = p * (Real.log p - Real.log q) / Real.log 2 := by
      simp only [hBit, Real.logb]
      ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right h2 hlog2.le

/-- Gibbs' inequality in cross-entropy form: `∑ hBit (p i) ≤ ∑ (-p i * log₂ (q i))` whenever
`p, q ≥ 0`, `supp p ⊆ supp q`, and `∑ q ≤ ∑ p`. -/
lemma sum_hBit_le_crossEnt {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsupp : ∀ i ∈ s, p i ≠ 0 → q i ≠ 0)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i) :
    ∑ i ∈ s, hBit (p i) ≤ ∑ i ∈ s, (-p i * Real.logb 2 (q i)) := by
  have hdiff :
      ∑ i ∈ s, (p i - q i) / Real.log 2 ≤ ∑ i ∈ s, (-p i * Real.logb 2 (q i) - hBit (p i)) :=
    Finset.sum_le_sum fun i hi => hBit_le_crossEnt_pointwise (hp i hi) (hq i hi) (hsupp i hi)
  have hlhs : 0 ≤ ∑ i ∈ s, (p i - q i) / Real.log 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    exact div_nonneg (sub_nonneg.mpr hsum) log_two_pos.le
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Uniform entropy bound: `∑_{i ∈ s} hBit (p i) ≤ log₂ |s|` for any distribution on `s`. -/
lemma sum_hBit_le_logb_card {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, hBit (p i) ≤ Real.logb 2 (s.card : ℝ) := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hle := sum_hBit_le_crossEnt s p (fun _ => (s.card : ℝ)⁻¹) hp
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (fun _ _ _ => inv_ne_zero hcard_ne)
    (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne, hsum])
  have hrhs : ∑ i ∈ s, (-p i * Real.logb 2 (s.card : ℝ)⁻¹) = Real.logb 2 (s.card : ℝ) := by
    simp only [Real.logb_inv, mul_neg, neg_mul, neg_neg, ← Finset.sum_mul, hsum, one_mul]
  linarith

/-! ### Part 2: Finite Probability Spaces, Pushforward Laws, and Entropy -/

section FiniteProb

variable {Ω : Type*} [Fintype Ω]

lemma IsDist.nonneg {μ : Ω → ℝ} (hμ : IsDist μ) (ω : Ω) : 0 ≤ μ ω := hμ.1 ω

lemma IsDist.sum_eq_one {μ : Ω → ℝ} (hμ : IsDist μ) : ∑ ω : Ω, μ ω = 1 := hμ.2

lemma IsDist.le_one {μ : Ω → ℝ} (hμ : IsDist μ) (ω : Ω) : μ ω ≤ 1 := by
  calc μ ω ≤ ∑ ω' : Ω, μ ω' :=
        Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ ω)
    _ = 1 := hμ.2

/-- Pushforward probability mass function (law) of a random variable `X : Ω → α`. -/
def law {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω : Ω, if X ω = a then μ ω else 0

lemma law_nonneg {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (a : α) :
    0 ≤ law μ X a :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ.1 ω; exact le_rfl]

lemma law_eq_zero_of_not_mem_image {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) {a : α}
    (ha : a ∉ Finset.univ.image X) : law μ X a = 0 := by
  unfold law
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hne : X ω ≠ a := fun h => ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, h⟩)
  simp [hne]

lemma sum_law_mul {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) (s : Finset α)
    (hs : ∀ ω, X ω ∈ s) (f : α → ℝ) :
    ∑ a ∈ s, law μ X a * f a = ∑ ω : Ω, μ ω * f (X ω) := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have : ∀ a ∈ s, (if X ω = a then μ ω else 0) * f a =
      if a = X ω then μ ω * f (X ω) else 0 := by
    intro a _
    by_cases h : X ω = a
    · subst h; simp
    · have h' : a ≠ X ω := Ne.symm h; simp [h, h']
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' s (X ω)]
  simp [hs ω]

lemma sum_law_eq_one_of_subset {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ)
    (X : Ω → α) (s : Finset α) (hs : ∀ ω, X ω ∈ s) :
    ∑ a ∈ s, law μ X a = 1 := by
  have h := sum_law_mul μ X s hs (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hμ.2]

lemma sum_law_image_eq_one {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) :
    ∑ a ∈ Finset.univ.image X, law μ X a = 1 :=
  sum_law_eq_one_of_subset hμ X (Finset.univ.image X)
    (fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω))

lemma law_le_one {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (a : α) :
    law μ X a ≤ 1 := by
  by_cases ha : a ∈ Finset.univ.image X
  · calc law μ X a ≤ ∑ b ∈ Finset.univ.image X, law μ X b :=
          Finset.single_le_sum (fun b _ => law_nonneg hμ X b) ha
      _ = 1 := sum_law_image_eq_one hμ X
  · rw [law_eq_zero_of_not_mem_image μ X ha]; exact zero_le_one

lemma law_pair_sum_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (sY : Finset β) (hsY : ∀ ω, Y ω ∈ sY) (a : α) :
    ∑ b ∈ sY, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ X a := by
  simp only [law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hX : X ω = a
  · have : ∀ b ∈ sY, (if (X ω, Y ω) = (a, b) then μ ω else 0) =
        if b = Y ω then μ ω else 0 := by
      intro b _
      simp [hX, eq_comm]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' sY (Y ω)]
    simp [hX, hsY ω]
  · simp [hX]

lemma law_pair_sum_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (sX : Finset α) (hsX : ∀ ω, X ω ∈ sX) (b : β) :
    ∑ a ∈ sX, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ Y b := by
  simp only [law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hY : Y ω = b
  · have : ∀ a ∈ sX, (if (X ω, Y ω) = (a, b) then μ ω else 0) =
        if a = X ω then μ ω else 0 := by
      intro a _
      simp [hY, eq_comm]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' sX (X ω)]
    simp [hY, hsX ω]
  · simp [hY]

lemma law_pair_le_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    law μ (fun ω => (X ω, Y ω)) (a, b) ≤ law μ X a := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : (X ω, Y ω) = (a, b)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]; split_ifs <;> [exact hμ.1 ω; exact le_rfl]

lemma law_pair_le_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    law μ (fun ω => (X ω, Y ω)) (a, b) ≤ law μ Y b := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : (X ω, Y ω) = (a, b)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]; split_ifs <;> [exact hμ.1 ω; exact le_rfl]

lemma law_pair_eq_zero_of_left_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) {a : α} (b : β)
    (ha : law μ X a = 0) : law μ (fun ω => (X ω, Y ω)) (a, b) = 0 :=
  le_antisymm (ha ▸ law_pair_le_left hμ X Y a b) (law_nonneg hμ _ _)

lemma law_pair_eq_zero_of_right_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) (a : α) {b : β}
    (hb : law μ Y b = 0) : law μ (fun ω => (X ω, Y ω)) (a, b) = 0 :=
  le_antisymm (hb ▸ law_pair_le_right hμ X Y a b) (law_nonneg hμ _ _)

/-- Shannon entropy `H(X)` in bits of a random variable `X : Ω → α`. -/
noncomputable def ent {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image X, hBit (law μ X a)

/-- Conditional entropy `H(Y | X) = H(X, Y) - H(X)` in bits. -/
noncomputable def condEnt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (Y : Ω → β) (X : Ω → α) : ℝ :=
  ent μ (fun ω => (X ω, Y ω)) - ent μ X

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` in bits. -/
noncomputable def mutInfo {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent μ X + ent μ Y - ent μ (fun ω => (X ω, Y ω))

lemma ent_eq_sum_of_subset {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) (s : Finset α)
    (hs : ∀ ω, X ω ∈ s) :
    ent μ X = ∑ a ∈ s, hBit (law μ X a) := by
  unfold ent
  refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
  · rcases Finset.mem_image.mp ha with ⟨ω, _, rfl⟩
    exact hs ω
  · rw [law_eq_zero_of_not_mem_image μ X ha, hBit_zero]

lemma ent_nonneg {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) :
    0 ≤ ent μ X :=
  Finset.sum_nonneg fun a _ => hBit_nonneg (law_nonneg hμ X a) (law_le_one hμ X a)

lemma ent_le_logb_card {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α)
    (s : Finset α) (hs : ∀ ω, X ω ∈ s) :
    ent μ X ≤ Real.logb 2 (s.card : ℝ) := by
  rw [ent_eq_sum_of_subset μ X s hs]
  exact sum_hBit_le_logb_card s (law μ X) (fun a _ => law_nonneg hμ X a)
    (sum_law_eq_one_of_subset hμ X s hs)

lemma ent_eq_of_law_eq {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α]
    (μ₁ : Ω₁ → ℝ) (X₁ : Ω₁ → α) (μ₂ : Ω₂ → ℝ) (X₂ : Ω₂ → α)
    (h : ∀ a, law μ₁ X₁ a = law μ₂ X₂ a) :
    ent μ₁ X₁ = ent μ₂ X₂ := by
  let s : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [ent_eq_sum_of_subset μ₁ X₁ s (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X₁ (Finset.mem_univ ω)))]
  rw [ent_eq_sum_of_subset μ₂ X₂ s (fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem X₂ (Finset.mem_univ ω)))]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma ent_comp_eq_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    ent μ (fun ω => f (X ω)) = ent μ X := by
  rw [ent_eq_sum_of_subset μ (fun ω => f (X ω)) ((Finset.univ.image X).image f)
    (fun ω => Finset.mem_image_of_mem f (Finset.mem_image_of_mem X (Finset.mem_univ ω)))]
  rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
  unfold ent
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold law
  refine Finset.sum_congr rfl fun ω _ => by simp [hf.eq_iff]

lemma ent_pair_comp_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (f : α → β) :
    ent μ (fun ω => (X ω, f (X ω))) = ent μ X :=
  ent_comp_eq_of_injective μ X (f := fun a => (a, f a)) (fun _ _ h => (Prod.mk.inj h).1)

lemma ent_pair_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    ent μ (fun ω => (X ω, Y ω)) = ent μ (fun ω => (Y ω, X ω)) :=
  (ent_comp_eq_of_injective μ (fun ω => (Y ω, X ω)) (f := Prod.swap) Prod.swap_injective)

lemma ent_pair_assoc {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ent μ (fun ω => ((X ω, Y ω), Z ω)) = ent μ (fun ω => (X ω, (Y ω, Z ω))) := by
  have hinj : Function.Injective (fun p : (α × β) × γ => (p.1.1, (p.1.2, p.2))) := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  exact (ent_comp_eq_of_injective μ (fun ω => ((X ω, Y ω), Z ω)) hinj).symm

lemma ent_pair_eq_double_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (sX : Finset α) (sY : Finset β)
    (hsX : ∀ ω, X ω ∈ sX) (hsY : ∀ ω, Y ω ∈ sY) :
    ent μ (fun ω => (X ω, Y ω)) =
      ∑ a ∈ sX, ∑ b ∈ sY, hBit (law μ (fun ω => (X ω, Y ω)) (a, b)) := by
  rw [ent_eq_sum_of_subset μ (fun ω => (X ω, Y ω)) (sX ×ˢ sY)
    (fun ω => Finset.mem_product.mpr ⟨hsX ω, hsY ω⟩)]
  rw [Finset.sum_product]

/-! ### Part 3: Conditioned Distributions and Exact Fiber Formula for Conditional Entropy -/

/-- Conditioned probability distribution on `Ω` given the event `X ω = a`. -/
noncomputable def condDist {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X : Ω → α) (a : α) : Ω → ℝ :=
  fun ω => if X ω = a then μ ω / law μ X a else 0

lemma isDist_condDist {α : Type*} [DecidableEq α] {μ : Ω → ℝ} (hμ : IsDist μ)
    (X : Ω → α) {a : α} (ha : 0 < law μ X a) :
    IsDist (condDist μ X a) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold condDist
    split_ifs
    · exact div_nonneg (hμ.1 ω) ha.le
    · exact le_rfl
  · unfold condDist
    have : (∑ ω : Ω, if X ω = a then μ ω / law μ X a else 0) =
        (∑ ω : Ω, if X ω = a then μ ω else 0) / law μ X a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [this]
    exact div_self ha.ne'

lemma law_condDist {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    law (condDist μ X a) Y b = law μ (fun ω => (X ω, Y ω)) (a, b) / law μ X a := by
  change (∑ ω : Ω, if Y ω = b then condDist μ X a ω else 0) =
    (∑ ω : Ω, if (X ω, Y ω) = (a, b) then μ ω else 0) / law μ X a
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold condDist
  by_cases hX : X ω = a <;> by_cases hY : Y ω = b <;> simp [hX, hY]

lemma condEnt_eq_sum_of_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α)
    (sX : Finset α) (hsX : ∀ ω, X ω ∈ sX) :
    condEnt μ Y X = ∑ a ∈ sX, law μ X a * ent (condDist μ X a) Y := by
  let sY := Finset.univ.image Y
  have hsY : ∀ ω, Y ω ∈ sY := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  unfold condEnt
  rw [ent_pair_eq_double_sum μ X Y sX sY hsX hsY, ent_eq_sum_of_subset μ X sX hsX,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases eq_or_lt_of_le (law_nonneg hμ X a) with ha0 | ha_pos
  · have hzero : ∀ b ∈ sY, law μ (fun ω => (X ω, Y ω)) (a, b) = 0 := fun b _ =>
      law_pair_eq_zero_of_left_zero hμ X Y b ha0.symm
    have hsum0 : ∑ b ∈ sY, hBit (law μ (fun ω => (X ω, Y ω)) (a, b)) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hzero b hb, hBit_zero]
    rw [hsum0, ← ha0, hBit_zero, sub_self, zero_mul]
  · rw [ent_eq_sum_of_subset (condDist μ X a) Y sY hsY]
    have hmul : ∀ b ∈ sY,
        hBit (law μ (fun ω => (X ω, Y ω)) (a, b)) =
          law (condDist μ X a) Y b * hBit (law μ X a) +
            law μ X a * hBit (law (condDist μ X a) Y b) := by
      intro b _
      rw [← hBit_mul, law_condDist, mul_div_cancel₀ _ ha_pos.ne']
    rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_law_eq_one_of_subset (isDist_condDist hμ X ha_pos) Y sY hsY, one_mul]
    ring

lemma condEnt_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) :
    condEnt μ Y X = ∑ a ∈ Finset.univ.image X, law μ X a * ent (condDist μ X a) Y :=
  condEnt_eq_sum_of_subset hμ Y X (Finset.univ.image X)
    (fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω))

lemma condEnt_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) :
    0 ≤ condEnt μ Y X := by
  rw [condEnt_eq_sum hμ Y X]
  refine Finset.sum_nonneg fun a _ => ?_
  rcases eq_or_lt_of_le (law_nonneg hμ X a) with ha0 | ha_pos
  · rw [← ha0, zero_mul]
  · exact mul_nonneg ha_pos.le (ent_nonneg (isDist_condDist hμ X ha_pos) Y)

lemma condEnt_comp_self {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (f : α → β) :
    condEnt μ (fun ω => f (X ω)) X = 0 := by
  unfold condEnt
  rw [ent_pair_comp_eq, sub_self]

lemma ent_comp_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (f : α → β) :
    ent μ (fun ω => f (X ω)) ≤ ent μ X := by
  have h1 : 0 ≤ condEnt μ X (fun ω => f (X ω)) := condEnt_nonneg hμ X (fun ω => f (X ω))
  unfold condEnt at h1
  rw [ent_pair_swap, ent_pair_comp_eq] at h1
  linarith

/-! ### Part 4: Mutual Information, Conditioning Reduces Entropy, and Data Processing -/

lemma mutInfo_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutInfo μ X Y = mutInfo μ Y X := by
  unfold mutInfo
  rw [ent_pair_swap]
  ring

lemma mutInfo_eq_ent_sub_condEnt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutInfo μ X Y = ent μ Y - condEnt μ Y X := by
  unfold mutInfo condEnt
  ring

lemma mutInfo_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutInfo μ X Y := by
  let sX := Finset.univ.image X
  let sY := Finset.univ.image Y
  have hsX : ∀ ω, X ω ∈ sX := fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  have hsY : ∀ ω, Y ω ∈ sY := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have hgibbs := sum_hBit_le_crossEnt (sX ×ˢ sY)
    (fun ab => law μ (fun ω => (X ω, Y ω)) ab)
    (fun ab => law μ X ab.1 * law μ Y ab.2)
    (fun ab _ => law_nonneg hμ _ ab)
    (fun ab _ => mul_nonneg (law_nonneg hμ X ab.1) (law_nonneg hμ Y ab.2))
    (fun ab _ hne => by
      have ha : law μ X ab.1 ≠ 0 := fun h0 =>
        hne (law_pair_eq_zero_of_left_zero hμ X Y ab.2 h0)
      have hb : law μ Y ab.2 ≠ 0 := fun h0 =>
        hne (law_pair_eq_zero_of_right_zero hμ X Y ab.1 h0)
      exact mul_ne_zero ha hb)
    (by
      rw [Finset.sum_product, ← Finset.sum_mul_sum,
        sum_law_eq_one_of_subset hμ X sX hsX, sum_law_eq_one_of_subset hμ Y sY hsY, mul_one]
      rw [sum_law_eq_one_of_subset hμ (fun ω => (X ω, Y ω)) (sX ×ˢ sY)
        (fun ω => Finset.mem_product.mpr ⟨hsX ω, hsY ω⟩)])
  have hlhs : ∑ ab ∈ sX ×ˢ sY, hBit (law μ (fun ω => (X ω, Y ω)) ab) =
      ent μ (fun ω => (X ω, Y ω)) := by
    rw [Finset.sum_product, ent_pair_eq_double_sum μ X Y sX sY hsX hsY]
  have hrhs : ∑ ab ∈ sX ×ˢ sY,
      (-law μ (fun ω => (X ω, Y ω)) ab * Real.logb 2 (law μ X ab.1 * law μ Y ab.2)) =
      ent μ X + ent μ Y := by
    rw [Finset.sum_product]
    have hsplit : ∀ a ∈ sX, ∀ b ∈ sY,
        -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ X a * law μ Y b) =
        -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ X a) +
        -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ Y b) := by
      intro a _ b _
      by_cases h0 : law μ (fun ω => (X ω, Y ω)) (a, b) = 0
      · simp [h0]
      · have ha : law μ X a ≠ 0 := fun hz =>
          h0 (law_pair_eq_zero_of_left_zero hμ X Y b hz)
        have hb : law μ Y b ≠ 0 := fun hz =>
          h0 (law_pair_eq_zero_of_right_zero hμ X Y a hz)
        rw [Real.logb_mul ha hb]
        ring
    have h1 : (∑ a ∈ sX, ∑ b ∈ sY,
        (-law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ X a) +
         -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ Y b))) =
        (∑ a ∈ sX, ∑ b ∈ sY, -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ X a)) +
        (∑ a ∈ sX, ∑ b ∈ sY, -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ Y b)) := by
      simp only [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb, h1]
    have hA : (∑ a ∈ sX, ∑ b ∈ sY,
        -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ X a)) = ent μ X := by
      rw [ent_eq_sum_of_subset μ X sX hsX]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
        law_pair_sum_right μ X Y sY hsY a, hBit]
    have hB : (∑ a ∈ sX, ∑ b ∈ sY,
        -law μ (fun ω => (X ω, Y ω)) (a, b) * Real.logb 2 (law μ Y b)) = ent μ Y := by
      rw [Finset.sum_comm, ent_eq_sum_of_subset μ Y sY hsY]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
        law_pair_sum_left μ X Y sX hsX b, hBit]
    rw [hA, hB]
  unfold mutInfo
  linarith

lemma condEnt_le_ent {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) :
    condEnt μ Y X ≤ ent μ Y := by
  have h := mutInfo_nonneg hμ X Y
  rw [mutInfo_eq_ent_sub_condEnt] at h
  linarith

lemma ent_pair_le_add {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) :
    ent μ (fun ω => (X ω, Y ω)) ≤ ent μ X + ent μ Y := by
  have h := mutInfo_nonneg hμ X Y
  unfold mutInfo at h
  linarith

lemma condEnt_pair_eq_sum_of_subset {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ)
    (sZ : Finset γ) (hsZ : ∀ ω, Z ω ∈ sZ) :
    condEnt μ Y (fun ω => (X ω, Z ω)) =
      ∑ c ∈ sZ, law μ Z c * condEnt (condDist μ Z c) Y X := by
  have h1 : condEnt μ Y (fun ω => (X ω, Z ω)) =
      condEnt μ (fun ω => (X ω, Y ω)) Z - condEnt μ X Z := by
    unfold condEnt
    have hswap : ent μ (fun ω => ((X ω, Z ω), Y ω)) = ent μ (fun ω => (Z ω, (X ω, Y ω))) := by
      have hinj2 : Function.Injective (fun p : (α × γ) × β => (p.1.2, (p.1.1, p.2))) := by
        rintro ⟨⟨a₁, c₁⟩, b₁⟩ ⟨⟨a₂, c₂⟩, b₂⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      exact (ent_comp_eq_of_injective μ (fun ω => ((X ω, Z ω), Y ω)) hinj2).symm
    rw [hswap, ent_pair_swap μ X Z]
    ring
  rw [h1, condEnt_eq_sum_of_subset hμ (fun ω => (X ω, Y ω)) Z sZ hsZ,
    condEnt_eq_sum_of_subset hμ X Z sZ hsZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold condEnt
  ring

lemma condEnt_pair_le_right {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ) :
    condEnt μ Y (fun ω => (X ω, Z ω)) ≤ condEnt μ Y Z := by
  let sZ := Finset.univ.image Z
  have hsZ : ∀ ω, Z ω ∈ sZ := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  rw [condEnt_pair_eq_sum_of_subset hμ Y X Z sZ hsZ, condEnt_eq_sum_of_subset hμ Y Z sZ hsZ]
  refine Finset.sum_le_sum fun c _ => ?_
  rcases eq_or_lt_of_le (law_nonneg hμ Z c) with hc0 | hc_pos
  · rw [← hc0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (condEnt_le_ent (isDist_condDist hμ Z hc_pos) Y X) hc_pos.le

lemma condEnt_pair_le_left {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) (Z : Ω → γ) :
    condEnt μ Y (fun ω => (X ω, Z ω)) ≤ condEnt μ Y X := by
  have heq : condEnt μ Y (fun ω => (X ω, Z ω)) = condEnt μ Y (fun ω => (Z ω, X ω)) := by
    unfold condEnt
    have hinj : Function.Injective (fun p : (α × γ) × β => ((p.1.2, p.1.1), p.2)) := by
      rintro ⟨⟨a₁, c₁⟩, b₁⟩ ⟨⟨a₂, c₂⟩, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    rw [ent_pair_swap μ X Z, ← ent_comp_eq_of_injective μ (fun ω => ((X ω, Z ω), Y ω)) hinj]
  rw [heq]
  exact condEnt_pair_le_right hμ Y Z X

lemma condEnt_le_of_comp {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (Y : Ω → β) (X : Ω → α) (f : α → γ) :
    condEnt μ Y X ≤ condEnt μ Y (fun ω => f (X ω)) := by
  have heq : condEnt μ Y X = condEnt μ Y (fun ω => (X ω, f (X ω))) := by
    unfold condEnt
    have h1 : ent μ (fun ω => ((X ω, f (X ω)), Y ω)) = ent μ (fun ω => (X ω, Y ω)) := by
      let g : α × β → (α × γ) × β := fun p => ((p.1, f p.1), p.2)
      have hg : Function.Injective g := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [g, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, _⟩, rfl⟩; rfl
      have h0 := ent_comp_eq_of_injective μ (fun ω => (X ω, Y ω)) hg
      simpa only [g] using h0
    rw [h1, ent_pair_comp_eq]
  rw [heq]
  exact condEnt_pair_le_right hμ Y X (fun ω => f (X ω))

lemma ent_congr_of_supp {α : Type*} [DecidableEq α] (μ : Ω → ℝ) (X₁ X₂ : Ω → α)
    (h : ∀ ω, μ ω ≠ 0 → X₁ ω = X₂ ω) :
    ent μ X₁ = ent μ X₂ := by
  refine ent_eq_of_law_eq μ X₁ μ X₂ fun a => ?_
  unfold law
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hμ0 : μ ω = 0
  · simp [hμ0]
  · rw [h ω hμ0]

lemma condEnt_congr_of_supp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (Y₁ Y₂ : Ω → β) (X₁ X₂ : Ω → α)
    (hY : ∀ ω, μ ω ≠ 0 → Y₁ ω = Y₂ ω) (hX : ∀ ω, μ ω ≠ 0 → X₁ ω = X₂ ω) :
    condEnt μ Y₁ X₁ = condEnt μ Y₂ X₂ := by
  unfold condEnt
  rw [ent_congr_of_supp μ X₁ X₂ hX,
    ent_congr_of_supp μ (fun ω => (X₁ ω, Y₁ ω)) (fun ω => (X₂ ω, Y₂ ω))
      (fun ω hμ0 => Prod.ext (hX ω hμ0) (hY ω hμ0))]

/-- Data Processing Inequality: `I(X; f(Y)) ≤ I(X; Y)`. -/
lemma mutInfo_comp_right_le {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    mutInfo μ X (fun ω => f (Y ω)) ≤ mutInfo μ X Y := by
  rw [mutInfo_symm μ X _, mutInfo_symm μ X Y,
    mutInfo_eq_ent_sub_condEnt, mutInfo_eq_ent_sub_condEnt]
  linarith [condEnt_le_of_comp hμ X Y f]

lemma mutInfo_comp_left_eq_of_injective {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) {f : α → γ} (hf : Function.Injective f) :
    mutInfo μ (fun ω => f (X ω)) Y = mutInfo μ X Y := by
  unfold mutInfo
  rw [ent_comp_eq_of_injective μ X hf]
  have hinj : Function.Injective (fun p : α × β => (f p.1, p.2)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) h.2
  rw [ent_comp_eq_of_injective μ (fun ω => (X ω, Y ω)) hinj]

lemma mutInfo_eq_of_joint_law_eq {Ω₁ Ω₂ α β : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq α] [DecidableEq β]
    (μ₁ : Ω₁ → ℝ) (X₁ : Ω₁ → α) (Y₁ : Ω₁ → β)
    (μ₂ : Ω₂ → ℝ) (X₂ : Ω₂ → α) (Y₂ : Ω₂ → β)
    (h : ∀ a b, law μ₁ (fun ω => (X₁ ω, Y₁ ω)) (a, b) =
      law μ₂ (fun ω => (X₂ ω, Y₂ ω)) (a, b)) :
    mutInfo μ₁ X₁ Y₁ = mutInfo μ₂ X₂ Y₂ := by
  let sX := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  let sY := Finset.univ.image Y₁ ∪ Finset.univ.image Y₂
  have hsX₁ : ∀ ω, X₁ ω ∈ sX := fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X₁ (Finset.mem_univ ω))
  have hsX₂ : ∀ ω, X₂ ω ∈ sX := fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem X₂ (Finset.mem_univ ω))
  have hsY₁ : ∀ ω, Y₁ ω ∈ sY := fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem Y₁ (Finset.mem_univ ω))
  have hsY₂ : ∀ ω, Y₂ ω ∈ sY := fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem Y₂ (Finset.mem_univ ω))
  have hX : ∀ a, law μ₁ X₁ a = law μ₂ X₂ a := fun a => by
    rw [← law_pair_sum_right μ₁ X₁ Y₁ sY hsY₁ a, ← law_pair_sum_right μ₂ X₂ Y₂ sY hsY₂ a]
    exact Finset.sum_congr rfl fun b _ => h a b
  have hY : ∀ b, law μ₁ Y₁ b = law μ₂ Y₂ b := fun b => by
    rw [← law_pair_sum_left μ₁ X₁ Y₁ sX hsX₁ b, ← law_pair_sum_left μ₂ X₂ Y₂ sX hsX₂ b]
    exact Finset.sum_congr rfl fun a _ => h a b
  unfold mutInfo
  rw [ent_eq_of_law_eq μ₁ X₁ μ₂ X₂ hX, ent_eq_of_law_eq μ₁ Y₁ μ₂ Y₂ hY,
    ent_eq_of_law_eq μ₁ (fun ω => (X₁ ω, Y₁ ω)) μ₂ (fun ω => (X₂ ω, Y₂ ω))
      (fun ab => h ab.1 ab.2)]

/-- Chain rule for mutual information: `I(X; (Y, Z)) = I(X; Z) + (H(Y | Z) - H(Y | X, Z))`. -/
lemma mutInfo_pair_right {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    mutInfo μ X (fun ω => (Y ω, Z ω)) =
      mutInfo μ X Z + (condEnt μ Y Z - condEnt μ Y (fun ω => (X ω, Z ω))) := by
  unfold mutInfo condEnt
  have h1 : ent μ (fun ω => (X ω, (Y ω, Z ω))) = ent μ (fun ω => ((X ω, Z ω), Y ω)) := by
    have hinj : Function.Injective (fun p : α × (β × γ) => ((p.1, p.2.2), p.2.1)) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    exact (ent_comp_eq_of_injective μ (fun ω => (X ω, (Y ω, Z ω))) hinj).symm
  rw [h1, ent_pair_swap μ Y Z]
  ring

/-- Independence gives exact additivity of joint entropy and zero mutual information. -/
lemma ent_pair_of_indep {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β)
    (hind : ∀ a b, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ X a * law μ Y b) :
    ent μ (fun ω => (X ω, Y ω)) = ent μ X + ent μ Y := by
  let sX := Finset.univ.image X
  let sY := Finset.univ.image Y
  have hsX : ∀ ω, X ω ∈ sX := fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  have hsY : ∀ ω, Y ω ∈ sY := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [ent_pair_eq_double_sum μ X Y sX sY hsX hsY,
    ent_eq_sum_of_subset μ X sX hsX, ent_eq_sum_of_subset μ Y sY hsY]
  have hterm : ∀ a ∈ sX, ∀ b ∈ sY,
      hBit (law μ (fun ω => (X ω, Y ω)) (a, b)) =
        law μ Y b * hBit (law μ X a) + law μ X a * hBit (law μ Y b) := fun a _ b _ => by
    rw [hind a b, hBit_mul]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_law_eq_one_of_subset hμ X sX hsX, sum_law_eq_one_of_subset hμ Y sY hsY, one_mul]

lemma mutInfo_of_indep {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β)
    (hind : ∀ a b, law μ (fun ω => (X ω, Y ω)) (a, b) = law μ X a * law μ Y b) :
    mutInfo μ X Y = 0 := by
  unfold mutInfo
  rw [ent_pair_of_indep hμ X Y hind, sub_self]

/-- Chain rule for mutual information when side information `Z` is independent of `X`:
`I(X; (Y, Z)) = ∑ c, P(Z = c) * I(X; Y | Z = c)`. -/
lemma mutInfo_pair_right_of_indep {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (sZ : Finset γ) (hsZ : ∀ ω, Z ω ∈ sZ)
    (hind : ∀ a c, law μ (fun ω => (X ω, Z ω)) (a, c) = law μ X a * law μ Z c) :
    mutInfo μ X (fun ω => (Y ω, Z ω)) =
      ∑ c ∈ sZ, law μ Z c * mutInfo (condDist μ Z c) X Y := by
  rw [mutInfo_pair_right, mutInfo_of_indep hμ X Z hind, zero_add,
    condEnt_eq_sum_of_subset hμ Y Z sZ hsZ,
    condEnt_pair_eq_sum_of_subset hμ Y X Z sZ hsZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mutInfo_eq_ent_sub_condEnt]
  ring

/-! ### Part 5: Chain Rule for Fixed-Length Tuples `F : Ω → Fin r → β` -/

/-- Prefix restriction of a tuple `f : Fin r → β` to the first `k` coordinates (`k ≤ r`). -/
def tuplePrefix {β : Type*} {r : ℕ} (k : ℕ) (hk : k ≤ r) (f : Fin r → β) : Fin k → β :=
  fun j => f ⟨j.1, lt_of_lt_of_le j.2 hk⟩

lemma ent_tuplePrefix_succ {β : Type*} [DecidableEq β] (μ : Ω → ℝ) {r : ℕ}
    (F : Ω → Fin r → β) (k : ℕ) (hk : k + 1 ≤ r) :
    ent μ (fun ω => tuplePrefix (k + 1) hk (F ω)) =
      ent μ (fun ω => tuplePrefix k (Nat.le_of_succ_le hk) (F ω)) +
        condEnt μ (fun ω => F ω ⟨k, hk⟩)
          (fun ω => tuplePrefix k (Nat.le_of_succ_le hk) (F ω)) := by
  unfold condEnt
  suffices h : ent μ (fun ω => tuplePrefix (k + 1) hk (F ω)) =
      ent μ (fun ω => (tuplePrefix k (Nat.le_of_succ_le hk) (F ω), F ω ⟨k, hk⟩)) by
    linarith
  have hinj : Function.Injective (fun g : Fin (k + 1) → β =>
      (fun j : Fin k => g ⟨j.1, by omega⟩, g ⟨k, by omega⟩)) := by
    intro g₁ g₂ h
    simp only [Prod.mk.injEq] at h
    funext i
    by_cases hi : i.1 < k
    · exact congrFun h.1 ⟨i.1, hi⟩
    · have hik : i = ⟨k, by omega⟩ := by ext; exact Nat.eq_of_lt_succ_of_not_lt i.2 hi
      rw [hik]; exact h.2
  exact (ent_comp_eq_of_injective μ (fun ω => tuplePrefix (k + 1) hk (F ω)) hinj).symm

/-- Chain rule for tuples `F : Ω → Fin r → β`:
`H(F) = ∑ i : Fin r, H(F_i | F_{<i})`. -/
lemma ent_fin_eq_sum_condEnt {β : Type*} [DecidableEq β] {μ : Ω → ℝ} (hμ : IsDist μ) {r : ℕ}
    (F : Ω → Fin r → β) :
    ent μ F = ∑ i : Fin r,
      condEnt μ (fun ω => F ω i)
        (fun ω => tuplePrefix i.1 (Nat.le_of_lt i.2) (F ω)) := by
  suffices h : ∀ k (hk : k ≤ r),
      ent μ (fun ω => tuplePrefix k hk (F ω)) =
        ∑ j : Fin k,
          condEnt μ (fun ω => F ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
            (fun ω => tuplePrefix j.1 (Nat.le_of_lt (lt_of_lt_of_le j.2 hk)) (F ω)) by
    have hr := h r le_rfl
    have heq : (fun ω => tuplePrefix r le_rfl (F ω)) = F := by
      funext ω i; rfl
    rw [heq] at hr
    exact hr
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : ∀ ω : Ω, tuplePrefix 0 hk (F ω) ∈ ({(Fin.elim0 : Fin 0 → β)} : Finset (Fin 0 → β)) := by
      intro ω
      rw [Finset.mem_singleton]
      funext j; exact Fin.elim0 j
    rw [ent_eq_sum_of_subset μ _ _ hconst, Finset.sum_singleton]
    have h1 : law μ (fun ω => tuplePrefix 0 hk (F ω)) (Fin.elim0 : Fin 0 → β) = 1 := by
      have hs := sum_law_eq_one_of_subset hμ (fun ω => tuplePrefix 0 hk (F ω)) _ hconst
      simpa using hs
    rw [h1, hBit_one]
  | succ k ih =>
    intro hk
    rw [ent_tuplePrefix_succ μ F k hk, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
    rfl

end FiniteProb

end ShannonInvestigations.HighDeletionLimit
