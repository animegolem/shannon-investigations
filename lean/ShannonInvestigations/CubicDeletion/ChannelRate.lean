import ShannonInvestigations.Statements.CubicDeletionRateStatement
import ShannonInvestigations.HighDeletion.FiniteInfo
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite-Block Channel-Rate Bridge, Subadditivity, Fekete Limit, and Truncated-Mask Coupling

Establishes:
1. Basic probability, marginal, word-combinatorics, and binomial mask-count moments & Chebyshev tails.
2. Exact finite-space mutual information representation on
   `Ω_n = (Fin n → α) × (Fin n → Bool) × (Fin n → β)` under `dmcDelJoint n a PX W`.
3. Subadditivity of `iidDelMutualInfoNats`, Fekete convergence to `iidDelRate`, and bounds
   `0 ≤ iidDelRate a PX W ≤ a * Real.log (Fintype.card β)`.
4. Shared finite-horizon upper coupling `iidDelMutualInfoNats_le_truncMask_KL` relating
   `iidDelMutualInfoNats N a PX W` to `KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W)`.
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators
open Filter Set

/-! ### Part 1: Basic Probability Distributions, Marginals, and `hNat` -/

lemma IsProb.nonneg {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) (x : α) :
    0 ≤ P x := hP.1 x

lemma IsProb.sum_eq_one {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) :
    ∑ x : α, P x = 1 := hP.2

lemma IsProb.le_one {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) (x : α) :
    P x ≤ 1 := by
  calc P x ≤ ∑ x' : α, P x' := Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ x)
    _ = 1 := hP.2

lemma IsProb.nonempty {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) :
    Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h0 : ∑ x : α, P x = 0 := Fintype.sum_empty P
  linarith [hP.2]

lemma IsProb.card_pos {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) :
    0 < Fintype.card α :=
  Fintype.card_pos_iff.mpr hP.nonempty

lemma IsProb.isDist {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) :
    HighDeletionLimit.IsDist P := hP

lemma IsStoch.nonempty_codomain {α β : Type*} [Fintype α] [Fintype β]
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W) :
    Nonempty β :=
  let ⟨x⟩ := hPX.nonempty
  (hW x).nonempty

lemma IsProb.prod_nonneg {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P)
    {n : ℕ} (x : Fin n → α) :
    0 ≤ ∏ i : Fin n, P (x i) :=
  Finset.prod_nonneg fun i _ => hP.1 (x i)

lemma IsProb.prod_sum_eq_one {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) (n : ℕ) :
    ∑ x : Fin n → α, ∏ i : Fin n, P (x i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => P a)]
  exact Finset.prod_eq_one fun _ _ => hP.2

lemma IsProb.prod_isProb {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProb P) (n : ℕ) :
    IsProb (fun x : Fin n → α => ∏ i : Fin n, P (x i)) :=
  ⟨hP.prod_nonneg, hP.prod_sum_eq_one n⟩

lemma PY_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W) (y : β) :
    0 ≤ PY PX W y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) ((hW x).1 y)

lemma PY_isProb {α β : Type*} [Fintype α] [Fintype β]
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W) :
    IsProb (PY PX W) := by
  refine ⟨PY_nonneg hPX hW, ?_⟩
  unfold PY
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x => (hW x).2, mul_one]
  exact hPX.2

lemma PY_pos_of_mul_pos {α β : Type*} [Fintype α] [Fintype β]
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W)
    {x : α} {y : β} (hx : 0 < PX x) (hxy : 0 < W x y) :
    0 < PY PX W y := by
  unfold PY
  calc 0 < PX x * W x y := mul_pos hx hxy
    _ ≤ ∑ x' : α, PX x' * W x' y :=
      Finset.single_le_sum (fun x' _ => mul_nonneg (hPX.1 x') ((hW x').1 y)) (Finset.mem_univ x)

lemma W_eq_zero_of_PY_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W)
    {x : α} {y : β} (hx : PX x ≠ 0) (hy : PY PX W y = 0) :
    W x y = 0 := by
  by_contra hne
  have hx_pos : 0 < PX x := lt_of_le_of_ne (hPX.1 x) (Ne.symm hx)
  have hw_pos : 0 < W x y := lt_of_le_of_ne ((hW x).1 y) (Ne.symm hne)
  linarith [PY_pos_of_mul_pos hPX hW hx_pos hw_pos]

lemma hNat_eq_log_two_mul_hBit (x : ℝ) :
    hNat x = Real.log 2 * HighDeletionLimit.hBit x := by
  have hlog2 : Real.log 2 ≠ 0 := HighDeletionLimit.log_two_pos.ne'
  unfold hNat HighDeletionLimit.hBit Real.logb
  field_simp

@[simp] lemma hNat_zero : hNat 0 = 0 := by simp [hNat]

@[simp] lemma hNat_one : hNat 1 = 0 := by simp [hNat]

/-! ### Part 2: Word Combinatorics, `maskCount`, `retainAlpha`, `maskWeight`, and Moments -/

lemma mem_wordsOfLenAlpha {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} {y : List β} :
    y ∈ wordsOfLenAlpha k ↔ y.length = k := by
  induction k generalizing y with
  | zero => simp [wordsOfLenAlpha]
  | succ k ih =>
    simp only [wordsOfLenAlpha, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, b, rfl⟩
      simp [ih.mp hw]
    · intro hlen
      cases y with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨rest, ih.mpr hlen, b, rfl⟩

lemma card_wordsOfLenAlpha {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ) :
    (wordsOfLenAlpha (β := β) k).card = (Fintype.card β) ^ k := by
  induction k with
  | zero => simp [wordsOfLenAlpha]
  | succ k ih =>
    unfold wordsOfLenAlpha
    rw [Finset.card_biUnion]
    · have hcard : ∀ w ∈ wordsOfLenAlpha (β := β) k,
          (Finset.univ.image (fun b : β => b :: w)).card = Fintype.card β := fun w _ => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1), Finset.card_univ]
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, ih, pow_succ]
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨b₂, _, h⟩
      exact hne (List.cons.inj h).2.symm

lemma mem_wordsUpToAlpha {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ} {y : List β} :
    y ∈ wordsUpToAlpha n ↔ y.length ≤ n := by
  simp only [wordsUpToAlpha, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLenAlpha]
  constructor
  · rintro ⟨k, hk, hlen⟩; omega
  · intro hlen; exact ⟨y.length, by omega, rfl⟩

/-- Hamming weight (number of surviving positions) of a retention mask `m`. -/
def maskCount {n : ℕ} (m : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => m i = true).card

lemma maskCount_le {n : ℕ} (m : Fin n → Bool) : maskCount m ≤ n := by
  calc maskCount m ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma length_retainAlpha_eq_maskCount {α : Type*} {n : ℕ} (x : Fin n → α) (m : Fin n → Bool) :
    (retainAlpha x m).length = maskCount m := by
  unfold retainAlpha maskCount
  rw [List.length_map]
  have hnd : ((List.finRange n).filter (fun i => m i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

lemma length_retainAlpha_le {α : Type*} {n : ℕ} (x : Fin n → α) (m : Fin n → Bool) :
    (retainAlpha x m).length ≤ n := by
  rw [length_retainAlpha_eq_maskCount]
  exact maskCount_le m

lemma retainAlpha_mem_wordsUpToAlpha {β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} (x : Fin n → β) (m : Fin n → Bool) :
    retainAlpha x m ∈ wordsUpToAlpha n :=
  mem_wordsUpToAlpha.mpr (length_retainAlpha_le x m)

lemma retainAlpha_mem_wordsOfLenAlpha {β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} (x : Fin n → β) (m : Fin n → Bool) :
    retainAlpha x m ∈ wordsOfLenAlpha (maskCount m) :=
  mem_wordsOfLenAlpha.mpr (length_retainAlpha_eq_maskCount x m)

lemma maskWeight_nonneg {n : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (m : Fin n → Bool) :
    0 ≤ maskWeight a m := by
  unfold maskWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases m i
  · simp; linarith [ha.2]
  · simp; exact ha.1

lemma maskWeight_pos {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : Fin n → Bool) :
    0 < maskWeight a m := by
  unfold maskWeight
  refine Finset.prod_pos fun i _ => ?_
  cases m i
  · simp; linarith
  · simp; exact ha0

lemma sum_maskWeight (n : ℕ) (a : ℝ) :
    ∑ m : Fin n → Bool, maskWeight a m = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then a else 1 - a)]
  exact Finset.prod_eq_one fun _ _ => by simp

lemma isProb_maskWeight {n : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsProb (maskWeight a (n := n)) :=
  ⟨maskWeight_nonneg ha, sum_maskWeight n a⟩

lemma sum_maskWeight_indicator {n : ℕ} (a : ℝ) (i : Fin n) :
    ∑ m : Fin n → Bool, (if m i = true then maskWeight a m else 0) = a := by
  have hterm : ∀ m : Fin n → Bool,
      (if m i = true then maskWeight a m else 0) =
        ∏ j : Fin n, (if j = i then (if m j then a else 0) else (if m j then a else 1 - a)) := by
    intro m
    by_cases hmi : m i = true
    · simp only [hmi, ↓reduceIte, maskWeight]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hmi]
      · simp [hj]
    · simp only [hmi]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hmif : m i = false := Bool.eq_false_iff.mpr hmi
      simp [hmif]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if j = i then (if b then a else 0) else (if b then a else 1 - a))]
  have hfac : ∀ j : Fin n,
      (∑ b : Bool, if j = i then (if b then a else 0) else (if b then a else 1 - a)) =
        if j = i then a else 1 := fun j => by by_cases hj : j = i <;> simp [hj]
  simp_rw [hfac]
  simp

lemma sum_maskWeight_indicator_pair {n : ℕ} (a : ℝ) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    ∑ m : Fin n → Bool, (if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0) = a ^ 2 := by
  have hterm : ∀ m : Fin n → Bool,
      (if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0) =
        ∏ j : Fin n,
          (if j = i₁ ∨ j = i₂ then (if m j then a else 0) else (if m j then a else 1 - a)) := by
    intro m
    by_cases h1 : m i₁ = true <;> by_cases h2 : m i₂ = true
    · simp only [h1, h2, and_self, ↓reduceIte, maskWeight]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i₁ ∨ j = i₂
      · rcases hj with rfl | rfl <;> simp [h1, h2]
      · simp [hj]
    · simp [h1, h2]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₂) ?_
      have h2f : m i₂ = false := Bool.eq_false_iff.mpr h2
      simp [h2f]
    · simp [h1, h2]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
      have h1f : m i₁ = false := Bool.eq_false_iff.mpr h1
      simp [h1f]
    · simp [h1, h2]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
      have h1f : m i₁ = false := Bool.eq_false_iff.mpr h1
      simp [h1f]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if j = i₁ ∨ j = i₂ then (if b then a else 0) else (if b then a else 1 - a))]
  have hfac : ∀ j : Fin n,
      (∑ b : Bool, if j = i₁ ∨ j = i₂ then (if b then a else 0) else (if b then a else 1 - a)) =
        if j ∈ ({i₁, i₂} : Finset (Fin n)) then a else 1 := fun j => by
    by_cases hj : j = i₁ ∨ j = i₂
    · simp [hj]
    · have hnot : j ∉ ({i₁, i₂} : Finset (Fin n)) := by simpa using hj
      simp [hj, hnot]
  simp_rw [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hne, sq]

/-- Expectation of binomial mask count `E[maskCount M] = n * a`. -/
lemma sum_maskWeight_maskCount (n : ℕ) (a : ℝ) :
    ∑ m : Fin n → Bool, maskWeight a m * (maskCount m : ℝ) = (n : ℝ) * a := by
  have hcnt : ∀ m : Fin n → Bool,
      maskWeight a m * (maskCount m : ℝ) =
        ∑ i : Fin n, if m i = true then maskWeight a m else 0 := by
    intro m
    unfold maskCount
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by by_cases h : m i = true <;> simp [h]
  simp_rw [hcnt]
  rw [Finset.sum_comm]
  simp_rw [sum_maskWeight_indicator]
  simp

/-- Second moment of binomial mask count `E[(maskCount M)^2] = n * a * (1 - a) + (n * a)^2`. -/
lemma sum_maskWeight_maskCount_sq (n : ℕ) (a : ℝ) :
    ∑ m : Fin n → Bool, maskWeight a m * ((maskCount m : ℝ) ^ 2) =
      (n : ℝ) * a * (1 - a) + ((n : ℝ) * a) ^ 2 := by
  have hcnt : ∀ m : Fin n → Bool,
      maskWeight a m * ((maskCount m : ℝ) ^ 2) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0 := by
    intro m
    unfold maskCount
    rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => by
      by_cases h1 : m i₁ = true <;> by_cases h2 : m i₂ = true <;> simp [h1, h2]
  simp_rw [hcnt]
  rw [Finset.sum_comm]
  have hinner : ∀ i₁ : Fin n,
      (∑ m : Fin n → Bool, ∑ i₂ : Fin n,
          if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0) =
        a + ((n : ℝ) - 1) * a ^ 2 := by
    intro i₁
    rw [Finset.sum_comm]
    have hsplit : ∀ i₂ : Fin n,
        (∑ m : Fin n → Bool, if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0) =
          if i₂ = i₁ then a else a ^ 2 := by
      intro i₂
      by_cases h : i₂ = i₁
      · subst h
        simp only [and_self, ↓reduceIte]
        exact sum_maskWeight_indicator a i₂
      · simp only [h, ↓reduceIte]
        exact sum_maskWeight_indicator_pair a (Ne.symm h)
    simp_rw [hsplit]
    have hcard : (Finset.univ.erase i₁).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    have hsum_else :
        ∑ i₂ : Fin n, (if i₂ = i₁ then a else a ^ 2) =
          a + ∑ _i₂ ∈ Finset.univ.erase i₁, a ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
      simp [Finset.ne_of_mem_erase hi₂]
    have hn_pos : 1 ≤ n := by have := i₁.isLt; omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_pos, Nat.cast_one]
    calc (∑ i₂ : Fin n, if i₂ = i₁ then a else a ^ 2)
        = a + ∑ _i₂ ∈ Finset.univ.erase i₁, a ^ 2 := hsum_else
      _ = a + ((n - 1 : ℕ) : ℝ) * a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = a + ((n : ℝ) - 1) * a ^ 2 := by rw [hcast]
  have hmain : (∑ i₁ : Fin n, ∑ m : Fin n → Bool, ∑ i₂ : Fin n,
        if m i₁ = true ∧ m i₂ = true then maskWeight a m else 0) =
      ∑ _i₁ : Fin n, (a + ((n : ℝ) - 1) * a ^ 2) :=
    Finset.sum_congr rfl fun i₁ _ => hinner i₁
  rw [hmain, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Variance of binomial mask count `E[(maskCount M - n * a)^2] = n * a * (1 - a)`. -/
lemma sum_maskWeight_maskCount_var (n : ℕ) (a : ℝ) :
    ∑ m : Fin n → Bool, maskWeight a m * ((maskCount m : ℝ) - (n : ℝ) * a) ^ 2 =
      (n : ℝ) * a * (1 - a) := by
  have hexp : ∀ m : Fin n → Bool,
      maskWeight a m * ((maskCount m : ℝ) - (n : ℝ) * a) ^ 2 =
        maskWeight a m * ((maskCount m : ℝ) ^ 2) -
          2 * ((n : ℝ) * a) * (maskWeight a m * (maskCount m : ℝ)) +
          ((n : ℝ) * a) ^ 2 * maskWeight a m := fun m => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_maskWeight_maskCount_sq, sum_maskWeight_maskCount, sum_maskWeight]
  ring

/-- Chebyshev tail bound for the binomial mask count. -/
lemma maskWeight_prob_abs_sub_ge_le {n : ℕ} {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    (∑ msk : Fin n → Bool,
        if t ≤ |(maskCount msk : ℝ) - (n : ℝ) * a| then maskWeight a msk else 0) ≤
      (n : ℝ) * a * (1 - a) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  rw [Finset.sum_mul]
  calc ∑ msk : Fin n → Bool,
        (if t ≤ |(maskCount msk : ℝ) - (n : ℝ) * a| then maskWeight a msk else 0) * t ^ 2
      ≤ ∑ msk : Fin n → Bool, maskWeight a msk * ((maskCount msk : ℝ) - (n : ℝ) * a) ^ 2 := by
        refine Finset.sum_le_sum fun msk _ => ?_
        have hw : 0 ≤ maskWeight a msk := maskWeight_nonneg ha msk
        split_ifs with h
        · have hsq : t ^ 2 ≤ ((maskCount msk : ℝ) - (n : ℝ) * a) ^ 2 := by
            rw [← sq_abs ((maskCount msk : ℝ) - (n : ℝ) * a)]
            exact pow_le_pow_left₀ ht.le h 2
          exact mul_le_mul_of_nonneg_left hsq hw
        · rw [zero_mul]
          exact mul_nonneg hw (sq_nonneg _)
    _ = (n : ℝ) * a * (1 - a) := sum_maskWeight_maskCount_var n a

/-- Upper tail probability `P(maskCount M > m)` for `M ~ Bern(a)^n`. -/
def probMaskCountGt (n m : ℕ) (a : ℝ) : ℝ :=
  ∑ msk : Fin n → Bool, if m < maskCount msk then maskWeight a msk else 0

/-- Lower tail probability `P(maskCount M < m)` for `M ~ Bern(a)^n`. -/
def probMaskCountLt (n m : ℕ) (a : ℝ) : ℝ :=
  ∑ msk : Fin n → Bool, if maskCount msk < m then maskWeight a msk else 0

lemma probMaskCountGt_nonneg {n m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ probMaskCountGt n m a :=
  Finset.sum_nonneg fun msk _ => by split_ifs <;> [exact maskWeight_nonneg ha msk; exact le_rfl]

lemma probMaskCountLt_nonneg {n m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ probMaskCountLt n m a :=
  Finset.sum_nonneg fun msk _ => by split_ifs <;> [exact maskWeight_nonneg ha msk; exact le_rfl]

lemma probMaskCountGt_le_chebyshev {n m : ℕ} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : (n : ℝ) * a < (m : ℝ)) :
    probMaskCountGt n m a ≤ (n : ℝ) * a * (1 - a) / ((m : ℝ) - (n : ℝ) * a) ^ 2 := by
  have ht : 0 < (m : ℝ) - (n : ℝ) * a := sub_pos.mpr h
  calc probMaskCountGt n m a
      ≤ ∑ msk : Fin n → Bool,
          if (m : ℝ) - (n : ℝ) * a ≤ |(maskCount msk : ℝ) - (n : ℝ) * a|
          then maskWeight a msk else 0 := by
        refine Finset.sum_le_sum fun msk _ => ?_
        have hw := maskWeight_nonneg ha msk
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have hlt : (m : ℝ) < (maskCount msk : ℝ) := Nat.cast_lt.mpr h1
          have hpos : 0 ≤ (maskCount msk : ℝ) - (n : ℝ) * a := by linarith
          rw [abs_of_nonneg hpos]
          linarith
        · exact hw
        · exact le_rfl
    _ ≤ (n : ℝ) * a * (1 - a) / ((m : ℝ) - (n : ℝ) * a) ^ 2 :=
        maskWeight_prob_abs_sub_ge_le ha ht

lemma probMaskCountLt_le_chebyshev {n m : ℕ} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : (m : ℝ) < (n : ℝ) * a) :
    probMaskCountLt n m a ≤ (n : ℝ) * a * (1 - a) / ((n : ℝ) * a - (m : ℝ)) ^ 2 := by
  have ht : 0 < (n : ℝ) * a - (m : ℝ) := sub_pos.mpr h
  calc probMaskCountLt n m a
      ≤ ∑ msk : Fin n → Bool,
          if (n : ℝ) * a - (m : ℝ) ≤ |(maskCount msk : ℝ) - (n : ℝ) * a|
          then maskWeight a msk else 0 := by
        refine Finset.sum_le_sum fun msk _ => ?_
        have hw := maskWeight_nonneg ha msk
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have hlt : (maskCount msk : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h1
          have hneg : (maskCount msk : ℝ) - (n : ℝ) * a ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
        · exact hw
        · exact le_rfl
    _ ≤ (n : ℝ) * a * (1 - a) / ((n : ℝ) * a - (m : ℝ)) ^ 2 :=
        maskWeight_prob_abs_sub_ge_le ha ht

/-! ### Part 3: `wordTrans`, `dmcDelJoint`, and Exact Finite-Space MI Representation -/

lemma retainAlpha_succ {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (m : Fin (n + 1) → Bool) :
    retainAlpha x m =
      if m 0 = true then x 0 :: retainAlpha (Fin.tail x) (Fin.tail m)
      else retainAlpha (Fin.tail x) (Fin.tail m) := by
  unfold retainAlpha
  rw [List.finRange_succ, List.filter_cons]
  by_cases h : m 0 = true
  · simp [h, List.filter_map, List.map_map, Function.comp_def, Fin.tail]
  · have hf : m 0 = false := Bool.eq_false_iff.mpr h
    simp [hf, List.filter_map, List.map_map, Function.comp_def, Fin.tail]

lemma sum_prod_W_ite_retainAlpha {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {n : ℕ} {W : α → β → ℝ} (hW : IsStoch W) (x : Fin n → α) (m : Fin n → Bool) (y : List β) :
    ∑ z : Fin n → β, (if retainAlpha z m = y then ∏ i : Fin n, W (x i) (z i) else 0) =
      wordTrans W (retainAlpha x m) y := by
  induction n generalizing y with
  | zero =>
    have hretx : retainAlpha x m = [] := rfl
    have hretz : ∀ z : Fin 0 → β, retainAlpha z m = [] := fun _ => rfl
    simp_rw [hretx, hretz, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Fintype.sum_unique]
    cases y <;> simp [wordTrans]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => β))]
    rw [Fintype.sum_prod_type]
    rw [retainAlpha_succ x m]
    by_cases hm0 : m 0 = true
    · simp only [hm0, ↓reduceIte]
      have hbody : ∀ b : β, ∀ z' : Fin n → β,
          (if retainAlpha ((Fin.consEquiv (fun _ : Fin (n + 1) => β)) (b, z')) m = y then
            ∏ i : Fin (n + 1), W (x i) ((Fin.consEquiv (fun _ : Fin (n + 1) => β)) (b, z') i)
          else 0) =
          W (x 0) b *
            (if b :: retainAlpha z' (Fin.tail m) = y then
              ∏ i : Fin n, W (Fin.tail x i) (z' i) else 0) := by
        intro b z'
        change (if retainAlpha (Fin.cons (α := fun _ => β) b z') m = y then
            ∏ i : Fin (n + 1), W (x i) (Fin.cons (α := fun _ => β) b z' i) else 0) = _
        rw [retainAlpha_succ (Fin.cons (α := fun _ => β) b z') m]
        simp only [hm0, ↓reduceIte, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ]
        split_ifs <;> simp [Fin.tail]
      simp_rw [hbody, ← Finset.mul_sum]
      cases y with
      | nil =>
        simp [wordTrans]
      | cons b₀ rest =>
        have hstep : ∀ b : β,
            W (x 0) b *
              (∑ z' : Fin n → β,
                if b :: retainAlpha z' (Fin.tail m) = b₀ :: rest
                then ∏ i : Fin n, W (Fin.tail x i) (z' i) else 0) =
            if b = b₀ then W (x 0) b₀ * wordTrans W (retainAlpha (Fin.tail x) (Fin.tail m)) rest
            else 0 := by
          intro b
          by_cases hb : b = b₀
          · subst hb
            simp only [↓reduceIte, List.cons.injEq, true_and]
            rw [ih (Fin.tail x) (Fin.tail m) rest]
          · simp only [hb, ↓reduceIte, List.cons.injEq, false_and, Finset.sum_const_zero, mul_zero]
        simp_rw [hstep]
        simp [wordTrans]
    · have hm0f : m 0 = false := Bool.eq_false_iff.mpr hm0
      simp only [hm0f, Bool.false_eq_true, ↓reduceIte]
      have hbody : ∀ b : β, ∀ z' : Fin n → β,
          (if retainAlpha ((Fin.consEquiv (fun _ : Fin (n + 1) => β)) (b, z')) m = y then
            ∏ i : Fin (n + 1), W (x i) ((Fin.consEquiv (fun _ : Fin (n + 1) => β)) (b, z') i)
          else 0) =
          W (x 0) b *
            (if retainAlpha z' (Fin.tail m) = y then
              ∏ i : Fin n, W (Fin.tail x i) (z' i) else 0) := by
        intro b z'
        change (if retainAlpha (Fin.cons (α := fun _ => β) b z') m = y then
            ∏ i : Fin (n + 1), W (x i) (Fin.cons (α := fun _ => β) b z' i) else 0) = _
        rw [retainAlpha_succ (Fin.cons (α := fun _ => β) b z') m]
        simp only [hm0f, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons, Fin.prod_univ_succ,
          Fin.cons_zero]
        split_ifs <;> simp [Fin.tail]
      simp_rw [hbody, ← Finset.mul_sum, ih (Fin.tail x) (Fin.tail m) y,
        ← Finset.sum_mul, (hW (x 0)).2, one_mul]

/-- Joint product distribution on `(Fin n → α) × (Fin n → Bool) × (Fin n → β)` for
i.i.d. input `PX`, DMC `W`, and independent `Bernoulli(a)` retention mask. -/
def dmcDelJoint {α β : Type*} (n : ℕ) (a : ℝ) (PX : α → ℝ) (W : α → β → ℝ)
    (xmz : (Fin n → α) × (Fin n → Bool) × (Fin n → β)) : ℝ :=
  (∏ i : Fin n, PX (xmz.1 i) * W (xmz.1 i) (xmz.2.2 i)) * maskWeight a xmz.2.1

lemma isDist_dmcDelJoint {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    HighDeletionLimit.IsDist (dmcDelJoint n a PX W) := by
  refine ⟨fun xmz => mul_nonneg
    (Finset.prod_nonneg fun i _ => mul_nonneg (hPX.1 _) ((hW _).1 _))
    (maskWeight_nonneg ha _), ?_⟩
  unfold dmcDelJoint
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n → α,
      (∑ m : Fin n → Bool, ∑ z : Fin n → β,
        (∏ i : Fin n, PX (x i) * W (x i) (z i)) * maskWeight a m) =
      ∏ i : Fin n, PX (x i) := by
    intro x
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum, sum_maskWeight, mul_one]
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : β) => W (x i) b)]
    simp_rw [fun i => (hW (x i)).2, Finset.prod_const_one, mul_one]
  simp_rw [hinner]
  exact hPX.prod_sum_eq_one n

lemma law_dmcDelJoint_X {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {n : ℕ} (a : ℝ) {PX : α → ℝ} {W : α → β → ℝ} (hW : IsStoch W) (x : Fin n → α) :
    HighDeletionLimit.law (dmcDelJoint n a PX W) Prod.fst x = ∏ i : Fin n, PX (x i) := by
  unfold HighDeletionLimit.law dmcDelJoint
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x' : Fin n → α,
      (∑ mz : (Fin n → Bool) × (Fin n → β),
        if x' = x then (∏ i : Fin n, PX (x' i) * W (x' i) (mz.2 i)) * maskWeight a mz.1
        else 0) =
      if x' = x then ∏ i : Fin n, PX (x' i) else 0 := by
    intro x'
    by_cases h : x' = x
    · simp only [h, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum, sum_maskWeight, mul_one]
      simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : β) => W (x i) b)]
      simp_rw [fun i => (hW (x i)).2, Finset.prod_const_one, mul_one]
    · simp [h]
  simp_rw [h1]
  simp

lemma law_dmcDelJoint_M {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (a : ℝ) {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX) (hW : IsStoch W)
    (m : Fin n → Bool) :
    HighDeletionLimit.law (dmcDelJoint n a PX W) (fun xmz => xmz.2.1) m = maskWeight a m := by
  unfold HighDeletionLimit.law dmcDelJoint
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin n → α,
      (∑ mz : (Fin n → Bool) × (Fin n → β),
        if mz.1 = m then (∏ i : Fin n, PX (x i) * W (x i) (mz.2 i)) * maskWeight a mz.1
        else 0) =
      (∏ i : Fin n, PX (x i)) * maskWeight a m := by
    intro x
    rw [Fintype.sum_prod_type]
    have h2 : ∀ m' : Fin n → Bool,
        (∑ z : Fin n → β,
          if m' = m then (∏ i : Fin n, PX (x i) * W (x i) (z i)) * maskWeight a m' else 0) =
        if m' = m then (∏ i : Fin n, PX (x i)) * maskWeight a m' else 0 := by
      intro m'
      by_cases hm : m' = m
      · simp only [hm, ↓reduceIte, ← Finset.sum_mul]
        congr 1
        simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (i : Fin n) (b : β) => W (x i) b)]
        simp_rw [fun i => (hW (x i)).2, Finset.prod_const_one, mul_one]
      · simp [hm]
    simp_rw [h2]
    simp
  simp_rw [h1, ← Finset.sum_mul, hPX.prod_sum_eq_one, one_mul]

lemma law_dmcDelJoint_XM {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {n : ℕ} (a : ℝ) {PX : α → ℝ} {W : α → β → ℝ} (hW : IsStoch W)
    (x : Fin n → α) (m : Fin n → Bool) :
    HighDeletionLimit.law (dmcDelJoint n a PX W) (fun xmz => (xmz.1, xmz.2.1)) (x, m) =
      (∏ i : Fin n, PX (x i)) * maskWeight a m := by
  unfold HighDeletionLimit.law dmcDelJoint
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x' : Fin n → α,
      (∑ mz : (Fin n → Bool) × (Fin n → β),
        if (x', mz.1) = (x, m) then
          (∏ i : Fin n, PX (x' i) * W (x' i) (mz.2 i)) * maskWeight a mz.1
        else 0) =
      if x' = x then (∏ i : Fin n, PX (x' i)) * maskWeight a m else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [Fintype.sum_prod_type]
      have h2 : ∀ m' : Fin n → Bool,
          (∑ z : Fin n → β,
            if m' = m then (∏ i : Fin n, PX (x' i) * W (x' i) (z i)) * maskWeight a m' else 0) =
          if m' = m then (∏ i : Fin n, PX (x' i)) * maskWeight a m' else 0 := by
        intro m'
        by_cases hm : m' = m
        · simp only [hm, ↓reduceIte, ← Finset.sum_mul]
          congr 1
          simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun (i : Fin n) (b : β) => W (x' i) b)]
          simp_rw [fun i => (hW (x' i)).2, Finset.prod_const_one, mul_one]
        · simp [hm]
      simp_rw [h2]
      simp
    · simp only [hx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
  simp_rw [h1]
  simp

lemma law_dmcDelJoint_XY {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (a : ℝ) {PX : α → ℝ} {W : α → β → ℝ} (hW : IsStoch W)
    (x : Fin n → α) (y : List β) :
    HighDeletionLimit.law (dmcDelJoint n a PX W)
        (fun xmz => (xmz.1, retainAlpha xmz.2.2 xmz.2.1)) (x, y) =
      (∏ i : Fin n, PX (x i)) * dmcDelKernel n a W x y := by
  unfold HighDeletionLimit.law dmcDelJoint dmcDelKernel
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x' : Fin n → α,
      (∑ mz : (Fin n → Bool) × (Fin n → β),
        if (x', retainAlpha mz.2 mz.1) = (x, y) then
          (∏ i : Fin n, PX (x' i) * W (x' i) (mz.2 i)) * maskWeight a mz.1
        else 0) =
      if x' = x then
        (∏ i : Fin n, PX (x' i)) *
          ∑ m : Fin n → Bool, maskWeight a m * wordTrans W (retainAlpha x' m) y
      else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← sum_prod_W_ite_retainAlpha hW x' m y]
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.prod_mul_distrib]
      split_ifs <;> ring
    · simp only [hx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
  simp_rw [h1]
  simp

lemma law_dmcDelJoint_Y {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {n : ℕ} (a : ℝ) {PX : α → ℝ} {W : α → β → ℝ} (hW : IsStoch W) (y : List β) :
    HighDeletionLimit.law (dmcDelJoint n a PX W)
        (fun xmz => retainAlpha xmz.2.2 xmz.2.1) y =
      iidOutputMarginal n a PX W y := by
  classical
  unfold iidOutputMarginal
  rw [← HighDeletionLimit.law_pair_sum_left (dmcDelJoint n a PX W) Prod.fst
    (fun xmz => retainAlpha xmz.2.2 xmz.2.1) Finset.univ (fun _ => Finset.mem_univ _) y]
  refine Finset.sum_congr rfl fun x _ => law_dmcDelJoint_XY a hW x y

/-- Exact correspondence between `iidDelMutualInfoNats` and `Real.log 2 * HighDeletionLimit.mutInfo`
on the product space `(Fin n → α) × (Fin n → Bool) × (Fin n → β)`. -/
theorem iidDelMutualInfoNats_eq_log_two_mul_mutInfo
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    iidDelMutualInfoNats n a PX W =
      Real.log 2 * HighDeletionLimit.mutInfo (dmcDelJoint n a PX W)
        Prod.fst (fun xmz => retainAlpha xmz.2.2 xmz.2.1) := by
  have hμ := isDist_dmcDelJoint (n := n) hPX hW ha
  rw [HighDeletionLimit.mutInfo_eq_ent_sub_condEnt,
    HighDeletionLimit.ent_eq_sum_of_subset (dmcDelJoint n a PX W)
      (fun xmz => retainAlpha xmz.2.2 xmz.2.1) (wordsUpToAlpha n)
      (fun xmz => retainAlpha_mem_wordsUpToAlpha xmz.2.2 xmz.2.1),
    HighDeletionLimit.condEnt_eq_sum_of_subset hμ
      (fun xmz => retainAlpha xmz.2.2 xmz.2.1) Prod.fst Finset.univ
      (fun _ => Finset.mem_univ _)]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  unfold iidDelMutualInfoNats
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [law_dmcDelJoint_Y a hW, hNat_eq_log_two_mul_hBit]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [law_dmcDelJoint_X a hW]
    rcases eq_or_lt_of_le (hPX.prod_nonneg x) with hx0 | hx_pos
    · rw [← hx0]; ring
    · rw [mul_left_comm]
      congr 1
      rw [HighDeletionLimit.ent_eq_sum_of_subset
        (HighDeletionLimit.condDist (dmcDelJoint n a PX W) Prod.fst x)
        (fun xmz => retainAlpha xmz.2.2 xmz.2.1) (wordsUpToAlpha n)
        (fun xmz => retainAlpha_mem_wordsUpToAlpha xmz.2.2 xmz.2.1)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [HighDeletionLimit.law_condDist, law_dmcDelJoint_XY a hW, law_dmcDelJoint_X a hW,
        mul_div_cancel_left₀ _ hx_pos.ne', hNat_eq_log_two_mul_hBit]

lemma ent_le_logb_card_of_supp {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : HighDeletionLimit.IsDist μ) (X : Ω → γ) (s : Finset γ)
    (hs : ∀ ω, μ ω ≠ 0 → X ω ∈ s) :
    HighDeletionLimit.ent μ X ≤ Real.logb 2 (s.card : ℝ) := by
  have hzero : ∀ c, c ∉ s → HighDeletionLimit.law μ X c = 0 := by
    intro c hc
    unfold HighDeletionLimit.law
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hX : X ω = c
    · by_cases hμ0 : μ ω = 0
      · simp [hX, hμ0]
      · exact False.elim (hc (hX ▸ hs ω hμ0))
    · simp [hX]
  let u := Finset.univ.image X ∪ s
  have hent_eq : HighDeletionLimit.ent μ X =
      ∑ c ∈ s, HighDeletionLimit.hBit (HighDeletionLimit.law μ X c) := by
    rw [HighDeletionLimit.ent_eq_sum_of_subset μ X u
      (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ ω)))]
    symm
    exact Finset.sum_subset Finset.subset_union_right fun c _ hc => by
      rw [hzero c hc, HighDeletionLimit.hBit_zero]
  have hsum_eq : ∑ c ∈ s, HighDeletionLimit.law μ X c = 1 := by
    have hu : ∑ c ∈ u, HighDeletionLimit.law μ X c = 1 :=
      HighDeletionLimit.sum_law_eq_one_of_subset hμ X u
        (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ ω)))
    rw [← hu]
    exact Finset.sum_subset Finset.subset_union_right fun c _ hc => hzero c hc
  rw [hent_eq]
  exact HighDeletionLimit.sum_hBit_le_logb_card s (HighDeletionLimit.law μ X)
    (fun c _ => HighDeletionLimit.law_nonneg hμ X c) hsum_eq

lemma iidDelMutualInfoNats_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {n : ℕ} {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ iidDelMutualInfoNats n a PX W := by
  classical
  rw [iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha]
  exact mul_nonneg HighDeletionLimit.log_two_pos.le
    (HighDeletionLimit.mutInfo_nonneg (isDist_dmcDelJoint hPX hW ha) _ _)

lemma iidDelMutualInfoNats_le_mul_log {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {n : ℕ} {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    iidDelMutualInfoNats n a PX W ≤ (n : ℝ) * a * Real.log (Fintype.card β : ℝ) := by
  classical
  have hμ := isDist_dmcDelJoint (n := n) hPX hW ha
  rw [iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha]
  let μ := dmcDelJoint n a PX W
  let X : (Fin n → α) × (Fin n → Bool) × (Fin n → β) → (Fin n → α) := Prod.fst
  let M : (Fin n → α) × (Fin n → Bool) × (Fin n → β) → (Fin n → Bool) := fun ω => ω.2.1
  let Y : (Fin n → α) × (Fin n → Bool) × (Fin n → β) → List β := fun ω => retainAlpha ω.2.2 ω.2.1
  have h1 : HighDeletionLimit.mutInfo μ X Y ≤
      HighDeletionLimit.mutInfo μ X (fun ω => (Y ω, M ω)) :=
    HighDeletionLimit.mutInfo_comp_right_le hμ X (fun ω => (Y ω, M ω)) Prod.fst
  have hind : ∀ x m,
      HighDeletionLimit.law μ (fun ω => (X ω, M ω)) (x, m) =
        HighDeletionLimit.law μ X x * HighDeletionLimit.law μ M m := by
    intro x m
    rw [law_dmcDelJoint_XM a hW, law_dmcDelJoint_X a hW, law_dmcDelJoint_M a hPX hW]
  have h2 := HighDeletionLimit.mutInfo_pair_right_of_indep hμ X Y M Finset.univ
    (fun _ => Finset.mem_univ _) hind
  have h3 :
      (∑ m : Fin n → Bool,
          HighDeletionLimit.law μ M m *
            HighDeletionLimit.mutInfo (HighDeletionLimit.condDist μ M m) X Y) ≤
        ∑ m : Fin n → Bool, maskWeight a m * ((maskCount m : ℝ) * Real.logb 2 (Fintype.card β : ℝ)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [law_dmcDelJoint_M a hPX hW]
    rcases eq_or_lt_of_le (maskWeight_nonneg ha m) with hm0 | hm_pos
    · rw [← hm0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
      have hm_law : 0 < HighDeletionLimit.law μ M m := by rwa [law_dmcDelJoint_M a hPX hW]
      have hν := HighDeletionLimit.isDist_condDist hμ M hm_law
      rw [HighDeletionLimit.mutInfo_eq_ent_sub_condEnt]
      have hcond_nonneg := HighDeletionLimit.condEnt_nonneg hν Y X
      have hent_le : HighDeletionLimit.ent (HighDeletionLimit.condDist μ M m) Y ≤
          (maskCount m : ℝ) * Real.logb 2 (Fintype.card β : ℝ) := by
        have hsupp : ∀ ω, HighDeletionLimit.condDist μ M m ω ≠ 0 →
            Y ω ∈ wordsOfLenAlpha (maskCount m) := by
          intro ω hne
          have hωm : ω.2.1 = m := by
            by_contra h
            apply hne
            simp [HighDeletionLimit.condDist, M, h]
          simp only [Y, hωm]
          exact retainAlpha_mem_wordsOfLenAlpha ω.2.2 m
        have hcard := ent_le_logb_card_of_supp hν Y (wordsOfLenAlpha (maskCount m)) hsupp
        rw [card_wordsOfLenAlpha, Nat.cast_pow, Real.logb_pow] at hcard
        exact hcard
      linarith
  have h4 :
      (∑ m : Fin n → Bool, maskWeight a m * ((maskCount m : ℝ) * Real.logb 2 (Fintype.card β : ℝ))) =
        (n : ℝ) * a * Real.logb 2 (Fintype.card β : ℝ) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_maskWeight_maskCount]
  have hmi_le : HighDeletionLimit.mutInfo μ X Y ≤
      (n : ℝ) * a * Real.logb 2 (Fintype.card β : ℝ) := by
    linarith
  have hlog2 : Real.log 2 ≠ 0 := HighDeletionLimit.log_two_pos.ne'
  calc Real.log 2 * HighDeletionLimit.mutInfo μ X Y
      ≤ Real.log 2 * ((n : ℝ) * a * Real.logb 2 (Fintype.card β : ℝ)) :=
        mul_le_mul_of_nonneg_left hmi_le HighDeletionLimit.log_two_pos.le
    _ = (n : ℝ) * a * Real.log (Fintype.card β : ℝ) := by
        unfold Real.logb; field_simp

/-! ### Part 4: Subadditivity & Fekete Convergence of `iidDelRate` -/

/-- Left prefix of length `n₁` of a tuple of length `n₁ + n₂`. -/
def leftPart {γ : Type*} {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → γ) : Fin n₁ → γ :=
  fun i => v (Fin.castAdd n₂ i)

/-- Right suffix of length `n₂` of a tuple of length `n₁ + n₂`. -/
def rightPart {γ : Type*} {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → γ) : Fin n₂ → γ :=
  fun j => v (Fin.natAdd n₁ j)

/-- Equivalence splitting `Fin (n₁ + n₂) → γ` into left and right blocks. -/
def splitTupleEquiv {γ : Type*} (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → γ) ≃ (Fin n₁ → γ) × (Fin n₂ → γ) where
  toFun v := (leftPart v, rightPart v)
  invFun p := Fin.append p.1 p.2
  left_inv v := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [leftPart, Fin.append_left]
    · simp [rightPart, Fin.append_right]
  right_inv p := by
    ext i
    · simp [leftPart, Fin.append_left]
    · simp [rightPart, Fin.append_right]

lemma finRange_add_eq (n₁ n₂ : ℕ) :
    List.finRange (n₁ + n₂) =
      (List.finRange n₁).map (Fin.castAdd n₂) ++ (List.finRange n₂).map (Fin.natAdd n₁) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < n₁
    · rw [List.getElem_append_left (by simp [hi])]
      simp [Fin.castAdd]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      simp only [List.length_finRange] at h1
      ext
      simp only [Fin.natAdd, Fin.val_cast]
      omega

lemma retainAlpha_split {γ : Type*} {n₁ n₂ : ℕ}
    (x : Fin (n₁ + n₂) → γ) (m : Fin (n₁ + n₂) → Bool) :
    retainAlpha x m =
      retainAlpha (leftPart x) (leftPart m) ++ retainAlpha (rightPart x) (rightPart m) := by
  unfold retainAlpha leftPart rightPart
  rw [finRange_add_eq, List.filter_append, List.map_append,
    List.filter_map, List.filter_map, List.map_map, List.map_map]
  rfl

lemma maskWeight_split {n₁ n₂ : ℕ} (a : ℝ) (m : Fin (n₁ + n₂) → Bool) :
    maskWeight a m = maskWeight a (leftPart m) * maskWeight a (rightPart m) := by
  unfold maskWeight leftPart rightPart
  exact Fin.prod_univ_add (fun i => if m i then a else 1 - a)

lemma dmcDelJoint_split {α β : Type*} {n₁ n₂ : ℕ} (a : ℝ) (PX : α → ℝ) (W : α → β → ℝ)
    (x : Fin (n₁ + n₂) → α) (m : Fin (n₁ + n₂) → Bool) (z : Fin (n₁ + n₂) → β) :
    dmcDelJoint (n₁ + n₂) a PX W (x, m, z) =
      dmcDelJoint n₁ a PX W (leftPart x, leftPart m, leftPart z) *
        dmcDelJoint n₂ a PX W (rightPart x, rightPart m, rightPart z) := by
  unfold dmcDelJoint
  rw [Fin.prod_univ_add, maskWeight_split]
  simp only [leftPart, rightPart]
  ring

private lemma law_prod_pair {Ω₁ Ω₂ C₁ C₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq C₁] [DecidableEq C₂]
    (μ₁ : Ω₁ → ℝ) (μ₂ : Ω₂ → ℝ) (F₁ : Ω₁ → C₁) (F₂ : Ω₂ → C₂) (c₁ : C₁) (c₂ : C₂) :
    HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
        (fun p => (F₁ p.1, F₂ p.2)) (c₁, c₂) =
      HighDeletionLimit.law μ₁ F₁ c₁ * HighDeletionLimit.law μ₂ F₂ c₂ := by
  unfold HighDeletionLimit.law
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h1 : F₁ ω₁ = c₁ <;> by_cases h2 : F₂ ω₂ = c₂ <;> simp [h1, h2]

private lemma law_prod_fst {Ω₁ Ω₂ C₁ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq C₁]
    (μ₁ : Ω₁ → ℝ) {μ₂ : Ω₂ → ℝ} (hμ₂ : HighDeletionLimit.IsDist μ₂)
    (F₁ : Ω₁ → C₁) (c₁ : C₁) :
    HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) (fun p => F₁ p.1) c₁ =
      HighDeletionLimit.law μ₁ F₁ c₁ := by
  unfold HighDeletionLimit.law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  by_cases h1 : F₁ ω₁ = c₁
  · simp only [h1, ↓reduceIte, ← Finset.mul_sum, hμ₂.2, mul_one]
  · simp [h1]

private lemma law_prod_snd {Ω₁ Ω₂ C₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq C₂]
    {μ₁ : Ω₁ → ℝ} (hμ₁ : HighDeletionLimit.IsDist μ₁) (μ₂ : Ω₂ → ℝ)
    (F₂ : Ω₂ → C₂) (c₂ : C₂) :
    HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) (fun p => F₂ p.2) c₂ =
      HighDeletionLimit.law μ₂ F₂ c₂ := by
  unfold HighDeletionLimit.law
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h2 : F₂ ω₂ = c₂
  · simp only [h2, ↓reduceIte, ← Finset.sum_mul, hμ₁.2, one_mul]
  · simp [h2]

private lemma ent_prod_indep {Ω₁ Ω₂ C₁ C₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq C₁] [DecidableEq C₂]
    {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ}
    (hμ₁ : HighDeletionLimit.IsDist μ₁) (hμ₂ : HighDeletionLimit.IsDist μ₂)
    (F₁ : Ω₁ → C₁) (F₂ : Ω₂ → C₂) :
    HighDeletionLimit.ent (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) (fun p => (F₁ p.1, F₂ p.2)) =
      HighDeletionLimit.ent μ₁ F₁ + HighDeletionLimit.ent μ₂ F₂ := by
  have hμ : HighDeletionLimit.IsDist (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) := by
    refine ⟨fun p => mul_nonneg (hμ₁.1 p.1) (hμ₂.1 p.2), ?_⟩
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hμ₁.2, hμ₂.2, mul_one]
  have hind : ∀ c₁ c₂,
      HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
          (fun p => (F₁ p.1, F₂ p.2)) (c₁, c₂) =
        HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) (fun p => F₁ p.1) c₁ *
          HighDeletionLimit.law (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2) (fun p => F₂ p.2) c₂ :=
    fun c₁ c₂ => by rw [law_prod_pair, law_prod_fst μ₁ hμ₂, law_prod_snd hμ₁ μ₂]
  rw [HighDeletionLimit.ent_pair_of_indep hμ (fun p => F₁ p.1) (fun p => F₂ p.2) hind,
    HighDeletionLimit.ent_eq_of_law_eq (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
      (fun p => F₁ p.1) μ₁ F₁ (law_prod_fst μ₁ hμ₂ F₁),
    HighDeletionLimit.ent_eq_of_law_eq (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
      (fun p => F₂ p.2) μ₂ F₂ (law_prod_snd hμ₁ μ₂ F₂)]

/-- Product-space mutual information additivity for independent pairs. -/
lemma mutInfo_prod_indep {Ω₁ Ω₂ A₁ A₂ B₁ B₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ}
    (hμ₁ : HighDeletionLimit.IsDist μ₁) (hμ₂ : HighDeletionLimit.IsDist μ₂)
    (X₁ : Ω₁ → A₁) (Y₁ : Ω₁ → B₁) (X₂ : Ω₂ → A₂) (Y₂ : Ω₂ → B₂) :
    HighDeletionLimit.mutInfo (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
        (fun p => (X₁ p.1, X₂ p.2)) (fun p => (Y₁ p.1, Y₂ p.2)) =
      HighDeletionLimit.mutInfo μ₁ X₁ Y₁ + HighDeletionLimit.mutInfo μ₂ X₂ Y₂ := by
  have hreassoc :
      HighDeletionLimit.ent (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
          (fun p => ((X₁ p.1, X₂ p.2), (Y₁ p.1, Y₂ p.2))) =
        HighDeletionLimit.ent (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
          (fun p => ((X₁ p.1, Y₁ p.1), (X₂ p.2, Y₂ p.2))) := by
    let f : (A₁ × A₂) × (B₁ × B₂) → (A₁ × B₁) × (A₂ × B₂) :=
      fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hf : Function.Injective f := by
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ h
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    exact (HighDeletionLimit.ent_comp_eq_of_injective
      (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
      (fun p => ((X₁ p.1, X₂ p.2), (Y₁ p.1, Y₂ p.2))) hf).symm
  unfold HighDeletionLimit.mutInfo
  have h1 := ent_prod_indep hμ₁ hμ₂ X₁ X₂
  have h2 := ent_prod_indep hμ₁ hμ₂ Y₁ Y₂
  have h3 := ent_prod_indep hμ₁ hμ₂ (fun ω₁ => (X₁ ω₁, Y₁ ω₁)) (fun ω₂ => (X₂ ω₂, Y₂ ω₂))
  linarith

/-- Subadditivity of `iidDelMutualInfoNats` in the block length `n`. -/
theorem iidDelMutualInfoNats_subadditive {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Subadditive (fun n => iidDelMutualInfoNats n a PX W) := by
  classical
  intro n₁ n₂
  dsimp only
  rw [iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha,
    iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha,
    iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ HighDeletionLimit.log_two_pos.le
  let Ω₁ := (Fin n₁ → α) × (Fin n₁ → Bool) × (Fin n₁ → β)
  let Ω₂ := (Fin n₂ → α) × (Fin n₂ → Bool) × (Fin n₂ → β)
  let Ω := (Fin (n₁ + n₂) → α) × (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → β)
  let μ := dmcDelJoint (n₁ + n₂) a PX W
  let μ₁ := dmcDelJoint n₁ a PX W
  let μ₂ := dmcDelJoint n₂ a PX W
  have hμ := isDist_dmcDelJoint (n := n₁ + n₂) hPX hW ha
  have hμ₁ := isDist_dmcDelJoint (n := n₁) hPX hW ha
  have hμ₂ := isDist_dmcDelJoint (n := n₂) hPX hW ha
  let e : Ω ≃ Ω₁ × Ω₂ :=
    { toFun := fun ω =>
        ((leftPart ω.1, leftPart ω.2.1, leftPart ω.2.2),
         (rightPart ω.1, rightPart ω.2.1, rightPart ω.2.2))
      invFun := fun p =>
        ((splitTupleEquiv n₁ n₂).symm (p.1.1, p.2.1),
         (splitTupleEquiv n₁ n₂).symm (p.1.2.1, p.2.2.1),
         (splitTupleEquiv n₁ n₂).symm (p.1.2.2, p.2.2.2))
      left_inv := fun ⟨x, m, z⟩ =>
        Prod.ext ((splitTupleEquiv n₁ n₂).left_inv x)
          (Prod.ext ((splitTupleEquiv n₁ n₂).left_inv m) ((splitTupleEquiv n₁ n₂).left_inv z))
      right_inv := fun ⟨⟨x₁, m₁, z₁⟩, ⟨x₂, m₂, z₂⟩⟩ => by
        ext i
        · exact congrFun (congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (x₁, x₂))) i
        · exact congrFun (congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (m₁, m₂))) i
        · exact congrFun (congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (z₁, z₂))) i
        · exact congrFun (congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (x₁, x₂))) i
        · exact congrFun (congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (m₁, m₂))) i
        · exact congrFun (congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (z₁, z₂))) i }
  let Y₁ : Ω → List β := fun ω => retainAlpha (leftPart ω.2.2) (leftPart ω.2.1)
  let Y₂ : Ω → List β := fun ω => retainAlpha (rightPart ω.2.2) (rightPart ω.2.1)
  have hY_eq : (fun ω : Ω => retainAlpha ω.2.2 ω.2.1) =
      (fun ω : Ω => (Y₁ ω, Y₂ ω).1 ++ (Y₁ ω, Y₂ ω).2) := by
    funext ω; exact retainAlpha_split ω.2.2 ω.2.1
  have hdpi : HighDeletionLimit.mutInfo μ Prod.fst (fun ω => retainAlpha ω.2.2 ω.2.1) ≤
      HighDeletionLimit.mutInfo μ Prod.fst (fun ω => (Y₁ ω, Y₂ ω)) := by
    rw [hY_eq]
    exact HighDeletionLimit.mutInfo_comp_right_le hμ Prod.fst (fun ω => (Y₁ ω, Y₂ ω))
      (fun q => q.1 ++ q.2)
  have hX_split :
      HighDeletionLimit.mutInfo μ Prod.fst (fun ω => (Y₁ ω, Y₂ ω)) =
        HighDeletionLimit.mutInfo μ (fun ω => (leftPart ω.1, rightPart ω.1))
          (fun ω => (Y₁ ω, Y₂ ω)) :=
    (HighDeletionLimit.mutInfo_comp_left_eq_of_injective μ Prod.fst (fun ω => (Y₁ ω, Y₂ ω))
      (f := splitTupleEquiv n₁ n₂) (splitTupleEquiv n₁ n₂).injective).symm
  have hpush :
      HighDeletionLimit.mutInfo μ (fun ω => (leftPart ω.1, rightPart ω.1))
          (fun ω => (Y₁ ω, Y₂ ω)) =
        HighDeletionLimit.mutInfo (fun p : Ω₁ × Ω₂ => μ₁ p.1 * μ₂ p.2)
          (fun p => (p.1.1, p.2.1))
          (fun p => (retainAlpha p.1.2.2 p.1.2.1, retainAlpha p.2.2.2 p.2.2.1)) := by
    refine HighDeletionLimit.mutInfo_eq_of_joint_law_eq _ _ _ _ _ _ fun xpair ypair => ?_
    unfold HighDeletionLimit.law
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he1 : leftPart (e.symm p).1 = p.1.1 :=
      congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (p.1.1, p.2.1))
    have he2 : rightPart (e.symm p).1 = p.2.1 :=
      congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (p.1.1, p.2.1))
    have hm1 : leftPart (e.symm p).2.1 = p.1.2.1 :=
      congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (p.1.2.1, p.2.2.1))
    have hm2 : rightPart (e.symm p).2.1 = p.2.2.1 :=
      congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (p.1.2.1, p.2.2.1))
    have hz1 : leftPart (e.symm p).2.2 = p.1.2.2 :=
      congrArg Prod.fst ((splitTupleEquiv n₁ n₂).right_inv (p.1.2.2, p.2.2.2))
    have hz2 : rightPart (e.symm p).2.2 = p.2.2.2 :=
      congrArg Prod.snd ((splitTupleEquiv n₁ n₂).right_inv (p.1.2.2, p.2.2.2))
    have hμ_eq : μ (e.symm p) = μ₁ p.1 * μ₂ p.2 := by
      change dmcDelJoint (n₁ + n₂) a PX W ((e.symm p).1, (e.symm p).2.1, (e.symm p).2.2) = _
      rw [dmcDelJoint_split, he1, he2, hm1, hm2, hz1, hz2]
    simp only [Y₁, Y₂, he1, he2, hm1, hm2, hz1, hz2, hμ_eq]
  have hadd := mutInfo_prod_indep hμ₁ hμ₂
    (Prod.fst : Ω₁ → Fin n₁ → α) (fun ω => retainAlpha ω.2.2 ω.2.1)
    (Prod.fst : Ω₂ → Fin n₂ → α) (fun ω => retainAlpha ω.2.2 ω.2.1)
  linarith

lemma iidDelRate_bddBelow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range fun n : ℕ => iidDelMutualInfoNats n a PX W / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (iidDelMutualInfoNats_nonneg hPX hW ha) (Nat.cast_nonneg n)

lemma iidDelRate_le_div {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    iidDelRate a PX W ≤ iidDelMutualInfoNats n a PX W / (n : ℝ) :=
  csInf_le ((iidDelRate_bddBelow hPX hW ha).mono (Set.image_subset_range _ _)) ⟨n, hn, rfl⟩

lemma iidDelRate_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ iidDelRate a PX W := by
  refine le_csInf ⟨iidDelMutualInfoNats 1 a PX W / (1 : ℕ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (iidDelMutualInfoNats_nonneg hPX hW ha) (Nat.cast_nonneg n)

lemma iidDelRate_le_mul_log {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    iidDelRate a PX W ≤ a * Real.log (Fintype.card β : ℝ) := by
  calc iidDelRate a PX W
      ≤ iidDelMutualInfoNats 1 a PX W / (1 : ℕ) := iidDelRate_le_div hPX hW ha le_rfl
    _ ≤ ((1 : ℕ) : ℝ) * a * Real.log (Fintype.card β : ℝ) / (1 : ℕ) :=
        div_le_div_of_nonneg_right (iidDelMutualInfoNats_le_mul_log hPX hW ha) (by positivity)
    _ = a * Real.log (Fintype.card β : ℝ) := by norm_num

/-- Fekete convergence `iidDelMutualInfoNats n a PX W / n → iidDelRate a PX W`. -/
theorem tendsto_iidDelMutualInfoNats_div {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hPX : IsProb PX) (hW : IsStoch W) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ => iidDelMutualInfoNats n a PX W / (n : ℝ))
      Filter.atTop (nhds (iidDelRate a PX W)) := by
  have hsub := iidDelMutualInfoNats_subadditive hPX hW ha
  have hbdd := iidDelRate_bddBelow hPX hW ha
  have ht := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = iidDelRate a PX W := by
    apply le_antisymm
    · refine le_csInf
        ⟨iidDelMutualInfoNats 1 a PX W / (1 : ℕ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hsub.lim_le_div hbdd (by have := Set.mem_Ici.mp hn; omega)
    · exact ge_of_tendsto ht
        (eventually_atTop.mpr ⟨1, fun n hn => iidDelRate_le_div hPX hW ha hn⟩)
  rwa [hlim_eq] at ht

/-! ### Part 5: Truncated Geometric-Gap Mask Law & Shared Finite-Horizon Upper Coupling -/

/-- Total probability that a `Bernoulli(a)^M` mask has at least `m` ones. -/
def truncMaskMass (M m : ℕ) (a : ℝ) : ℝ :=
  ∑ msk : Fin M → Bool, if m ≤ maskCount msk then maskWeight a msk else 0

lemma truncMaskMass_nonneg {M m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ truncMaskMass M m a :=
  Finset.sum_nonneg fun msk _ => by split_ifs <;> [exact maskWeight_nonneg ha msk; exact le_rfl]

lemma truncMaskMass_add_probMaskCountLt (M m : ℕ) (a : ℝ) :
    truncMaskMass M m a + probMaskCountLt M m a = 1 := by
  unfold truncMaskMass probMaskCountLt
  rw [← Finset.sum_add_distrib]
  have h : ∀ msk : Fin M → Bool,
      (if m ≤ maskCount msk then maskWeight a msk else 0) +
        (if maskCount msk < m then maskWeight a msk else 0) =
      maskWeight a msk := by
    intro msk
    by_cases hle : m ≤ maskCount msk
    · have hnot : ¬ maskCount msk < m := by omega
      simp [hle, hnot]
    · have hlt : maskCount msk < m := by omega
      simp [hle, hlt]
  simp_rw [h]
  exact sum_maskWeight M a

lemma truncMaskMass_le_one {M m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    truncMaskMass M m a ≤ 1 := by
  linarith [truncMaskMass_add_probMaskCountLt M m a, probMaskCountLt_nonneg (n := M) (m := m) ha]

lemma truncMaskMass_pos {M m : ℕ} {a : ℝ} (hmM : m ≤ M) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < truncMaskMass M m a := by
  unfold truncMaskMass
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  let allTrue : Fin M → Bool := fun _ => true
  have hcnt : maskCount allTrue = M := by
    unfold maskCount allTrue
    simp
  have hterm : 0 < if m ≤ maskCount allTrue then maskWeight a allTrue else 0 := by
    simp only [hcnt, hmM, ↓reduceIte]
    exact maskWeight_pos ha0 ha1 allTrue
  calc 0 < if m ≤ maskCount allTrue then maskWeight a allTrue else 0 := hterm
    _ ≤ ∑ msk : Fin M → Bool, if m ≤ maskCount msk then maskWeight a msk else 0 :=
        Finset.single_le_sum
          (f := fun msk : Fin M → Bool => if m ≤ maskCount msk then maskWeight a msk else 0)
          (fun msk _ => by split_ifs <;> [exact maskWeight_nonneg ha msk; exact le_rfl])
          (Finset.mem_univ allTrue)

/-- Inter-arrival gap preceding the `j`-th selected index of `t : Fin m → Fin M`. -/
def maskGap {M m : ℕ} (t : Fin m → Fin M) (j : Fin m) : ℕ :=
  if h : j.val = 0 then (t j).val
  else (t j).val - (t ⟨j.val - 1, by omega⟩).val - 1

/-- Unnormalized geometric-gap weight of a strictly increasing `m`-tuple `t : Fin m → Fin M`. -/
noncomputable def truncMaskUnnorm (M m : ℕ) (a : ℝ) (t : Fin m → Fin M) : ℝ := by
  classical
  exact if StrictMono t then ∏ j : Fin m, a * (1 - a) ^ (maskGap t j) else 0

/-- Conditional distribution of the first `m` ones of `Bern(a)^M` given `maskCount ≥ m`. -/
noncomputable def truncMaskCond (M m : ℕ) (a : ℝ) (t : Fin m → Fin M) : ℝ :=
  truncMaskUnnorm M m a t / truncMaskMass M m a

/-- Strictly increasing enumeration of the `true` positions of `msk : Fin M → Bool`. -/
def maskEmb {M : ℕ} (msk : Fin M → Bool) : Fin (maskCount msk) ↪o Fin M :=
  (Finset.univ.filter fun i : Fin M => msk i = true).orderEmbOfFin rfl

lemma maskEmb_mem {M : ℕ} (msk : Fin M → Bool) (j : Fin (maskCount msk)) :
    msk (maskEmb msk j) = true :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun i : Fin M => msk i = true) rfl j)).2

/-- The first `m` retained indices of a mask `msk : Fin M → Bool` (if at least `m` ones occur). -/
def firstMIndices {M : ℕ} (m : ℕ) (msk : Fin M → Bool) : Option (Fin m → Fin M) :=
  if h : m ≤ maskCount msk then
    some (fun j : Fin m => maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt h⟩)
  else none

lemma strictMono_fin_val_le {M m : ℕ} {t : Fin m → Fin M} (ht : StrictMono t) :
    ∀ j : Fin m, j.val ≤ (t j).val := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : t ⟨k, by omega⟩ < t ⟨k + 1, hj⟩ := ht (by show k < k + 1; omega)
    have hprev : k ≤ (t ⟨k, by omega⟩).val := ih (by omega)
    have hval : (t ⟨k, by omega⟩).val < (t ⟨k + 1, hj⟩).val := hlt
    show k + 1 ≤ (t ⟨k + 1, hj⟩).val
    omega

lemma strictMono_eq_of_image_eq {M m : ℕ} {u t : Fin m → Fin M}
    (hu : StrictMono u) (ht : StrictMono t)
    (himg : Finset.univ.image u = Finset.univ.image t) : u = t := by
  have hrec : ∀ k (hk : k < m), u ⟨k, hk⟩ = t ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hmem_u : u ⟨k, hk⟩ ∈ Finset.univ.image t := by
        rw [← himg]; exact Finset.mem_image_of_mem u (Finset.mem_univ _)
      have hmem_t : t ⟨k, hk⟩ ∈ Finset.univ.image u := by
        rw [himg]; exact Finset.mem_image_of_mem t (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem_u with ⟨j₁, _, hj₁⟩
      rcases Finset.mem_image.mp hmem_t with ⟨j₂, _, hj₂⟩
      have hj₁_ge : k ≤ j₁.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih j₁.val hlt j₁.isLt
        have hlt_u : u j₁ < u ⟨k, hk⟩ := hu (show j₁.val < k from hlt)
        rw [heq, hj₁] at hlt_u
        exact lt_irrefl _ hlt_u
      have hj₂_ge : k ≤ j₂.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih j₂.val hlt j₂.isLt
        have hlt_t : t j₂ < t ⟨k, hk⟩ := ht (show j₂.val < k from hlt)
        rw [← heq, hj₂] at hlt_t
        exact lt_irrefl _ hlt_t
      have hle1 : t ⟨k, hk⟩ ≤ u ⟨k, hk⟩ := by
        rw [← hj₁]
        exact ht.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₁ from hj₁_ge)
      have hle2 : u ⟨k, hk⟩ ≤ t ⟨k, hk⟩ := by
        rw [← hj₂]
        exact hu.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₂ from hj₂_ge)
      exact le_antisymm hle2 hle1
  funext ⟨k, hk⟩
  exact hrec k hk

lemma sum_maskGap_prefix {M m : ℕ} {t : Fin m → Fin M} (ht : StrictMono t) :
    ∀ k (hk : k < m),
      (∑ j : Fin (k + 1), maskGap t ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk)⟩) =
        (t ⟨k, hk⟩).val - k := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [maskGap]
  | succ k ih =>
    intro hk1
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (Nat.lt_of_succ_lt hk1)
    have hcast :
        (∑ j : Fin (k + 1),
          maskGap t ⟨(Fin.castSucc j).val,
            lt_of_lt_of_le (Fin.castSucc j).isLt (Nat.succ_le_of_lt hk1)⟩) =
        ∑ j : Fin (k + 1),
          maskGap t ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hk1))⟩ :=
      rfl
    rw [hcast, hprev]
    have hlast : maskGap t ⟨k + 1, hk1⟩ = (t ⟨k + 1, hk1⟩).val - (t ⟨k, Nat.lt_of_succ_lt hk1⟩).val - 1 := by
      simp [maskGap]
    have hfin : (⟨(Fin.last (k + 1)).val,
        lt_of_lt_of_le (Fin.last (k + 1)).isLt (Nat.succ_le_of_lt hk1)⟩ : Fin m) = ⟨k + 1, hk1⟩ :=
      rfl
    rw [hfin, hlast]
    have hle1 : k ≤ (t ⟨k, Nat.lt_of_succ_lt hk1⟩).val :=
      strictMono_fin_val_le ht ⟨k, Nat.lt_of_succ_lt hk1⟩
    have hlt2 : (t ⟨k, Nat.lt_of_succ_lt hk1⟩).val < (t ⟨k + 1, hk1⟩).val :=
      ht (show (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin m) < ⟨k + 1, hk1⟩ from Nat.lt_succ_self k)
    omega

lemma firstMIndices_eq_some_iff {M k : ℕ} (msk : Fin M → Bool)
    {t : Fin (k + 1) → Fin M} (ht : StrictMono t) :
    firstMIndices (k + 1) msk = some t ↔
      ∀ i : Fin M, i ≤ t ⟨k, Nat.lt_succ_self k⟩ →
        (msk i = true ↔ i ∈ Finset.univ.image t) := by
  let lastIdx := t ⟨k, Nat.lt_succ_self k⟩
  let St := Finset.univ.image t
  constructor
  · intro h i hi
    unfold firstMIndices at h
    split_ifs at h with hcnt
    · have ht_eq : (fun j : Fin (k + 1) => maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt hcnt⟩) = t :=
        Option.some.inj h
      constructor
      · intro hmi
        have hmemA : i ∈ Finset.univ.filter (fun u : Fin M => msk u = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
        have hrange := Finset.range_orderEmbOfFin
          (Finset.univ.filter fun u : Fin M => msk u = true) rfl
        have : i ∈ Set.range (maskEmb msk) := by
          change i ∈ Set.range ((Finset.univ.filter fun u : Fin M => msk u = true).orderEmbOfFin rfl)
          rw [hrange]
          exact hmemA
        rcases this with ⟨r, hr⟩
        have hlast_eq : lastIdx = maskEmb msk ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hcnt⟩ := by
          exact (congrFun ht_eq ⟨k, Nat.lt_succ_self k⟩).symm
        have hr_le : r ≤ ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hcnt⟩ := by
          rw [← (maskEmb msk).le_iff_le, hr, ← hlast_eq]
          exact hi
        have hr_lt : r.val < k + 1 := Nat.lt_succ_of_le hr_le
        refine Finset.mem_image.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, ?_⟩
        rw [← ht_eq]
        exact hr
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
        rw [← ht_eq]
        exact maskEmb_mem msk _
  · intro hspec
    let A := Finset.univ.filter fun u : Fin M => msk u = true
    have hsub : St ⊆ A := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      have hjle : t j ≤ lastIdx := ht.monotone (show j ≤ ⟨k, Nat.lt_succ_self k⟩ from Nat.le_of_lt_succ j.isLt)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec (t j) hjle).mpr hi⟩
    have hSt_card : St.card = k + 1 := by
      rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
    have hcnt : k + 1 ≤ maskCount msk := by
      rw [← hSt_card]
      exact Finset.card_le_card hsub
    unfold firstMIndices
    simp only [hcnt, ↓reduceDIte]
    congr 1
    let u : Fin (k + 1) → Fin M := fun j => maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt hcnt⟩
    have hu : StrictMono u := fun j₁ j₂ hlt => (maskEmb msk).strictMono hlt
    have hSt_sub_u : St ⊆ Finset.univ.image u := by
      intro i hi
      have hiA : i ∈ A := hsub hi
      have hrange := Finset.range_orderEmbOfFin A rfl
      have : i ∈ Set.range (maskEmb msk) := by
        change i ∈ Set.range (A.orderEmbOfFin rfl)
        rw [hrange]
        exact hiA
      rcases this with ⟨r, hr⟩
      have hi_le : i ≤ lastIdx := by
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        exact ht.monotone (show j ≤ ⟨k, Nat.lt_succ_self k⟩ from Nat.le_of_lt_succ j.isLt)
      have hIic_sub : (Finset.Iic r).image (maskEmb msk) ⊆ St := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        have hs_le : maskEmb msk s ≤ lastIdx :=
          le_trans ((maskEmb msk).monotone (Finset.mem_Iic.mp hs)) (hr.symm ▸ hi_le)
        exact (hspec (maskEmb msk s) hs_le).mp (maskEmb_mem msk s)
      have hcard_le : ((Finset.Iic r).image (maskEmb msk)).card ≤ St.card :=
        Finset.card_le_card hIic_sub
      rw [Finset.card_image_of_injective _ (maskEmb msk).injective,
        Fin.card_Iic, hSt_card] at hcard_le
      have hr_lt : r.val < k + 1 := by omega
      exact Finset.mem_image.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, hr⟩
    have hu_card : (Finset.univ.image u).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]
    have himg : Finset.univ.image u = St :=
      (Finset.eq_of_subset_of_card_le hSt_sub_u (by rw [hSt_card, hu_card])).symm
    exact strictMono_eq_of_image_eq hu ht himg

/-- Exact geometric-gap law of the first `m` ones of `Bernoulli(a)^M`. -/
theorem truncMaskUnnorm_eq_sum_firstMIndices (M m : ℕ) (a : ℝ) (t : Fin m → Fin M) :
    truncMaskUnnorm M m a t =
      ∑ msk : Fin M → Bool, if firstMIndices m msk = some t then maskWeight a msk else 0 := by
  classical
  unfold truncMaskUnnorm
  by_cases ht : StrictMono t
  · simp only [ht, ↓reduceIte]
    cases m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hall : ∀ msk : Fin M → Bool, firstMIndices 0 msk = some t := fun msk => by
        unfold firstMIndices
        simp only [Nat.zero_le, ↓reduceDIte]
        congr 1
        funext j; exact Fin.elim0 j
      simp_rw [hall]
      simp only [↓reduceIte]
      exact (sum_maskWeight M a).symm
    | succ k =>
      let lastIdx := t ⟨k, Nat.lt_succ_self k⟩
      let St := Finset.univ.image t
      have hiff : ∀ msk : Fin M → Bool,
          (if firstMIndices (k + 1) msk = some t then maskWeight a msk else 0) =
          ∏ i : Fin M,
            if i ≤ lastIdx then
              if msk i = decide (i ∈ St) then (if msk i then a else 1 - a) else 0
            else (if msk i then a else 1 - a) := by
        intro msk
        by_cases hcond : ∀ i : Fin M, i ≤ lastIdx → (msk i = true ↔ i ∈ St)
        · have hfm : firstMIndices (k + 1) msk = some t :=
            (firstMIndices_eq_some_iff msk ht).mpr hcond
          simp only [hfm, ↓reduceIte, maskWeight]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hle : i ≤ lastIdx
          · have hbool : msk i = decide (i ∈ St) := by
              have h1 := hcond i hle
              cases hm : msk i
              · simp only [hm, Bool.false_eq_true, false_iff] at h1
                simp [h1]
              · simp only [hm, true_iff] at h1
                simp [h1]
            simp [hle, hbool]
          · simp [hle]
        · have hfm : firstMIndices (k + 1) msk ≠ some t :=
            mt (firstMIndices_eq_some_iff msk ht).mp hcond
          simp only [hfm, ite_false]
          push Not at hcond
          rcases hcond with ⟨i₀, hi₀_le, hi₀_ne⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hbool : msk i₀ ≠ decide (i₀ ∈ St) := by
            cases hm : msk i₀
            · intro heq
              have hmem : i₀ ∉ St := by simpa [hm] using heq
              rcases hi₀_ne with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp [hm] at h1
              · exact hmem h2
            · intro heq
              have hmem : i₀ ∈ St := by simpa [hm] using heq
              rcases hi₀_ne with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2 hmem
              · simp [hm] at h1
          simp [hi₀_le, hbool]
      simp_rw [hiff]
      rw [← Fintype.prod_sum (fun (i : Fin M) (b : Bool) =>
        if i ≤ lastIdx then
          if b = decide (i ∈ St) then (if b then a else 1 - a) else 0
        else (if b then a else 1 - a))]
      have hfac : ∀ i : Fin M,
          (∑ b : Bool,
            if i ≤ lastIdx then
              if b = decide (i ∈ St) then (if b then a else 1 - a) else 0
            else (if b then a else 1 - a)) =
          if i ≤ lastIdx then (if i ∈ St then a else 1 - a) else 1 := by
        intro i
        by_cases hle : i ≤ lastIdx
        · by_cases hmem : i ∈ St <;> simp [hle, hmem]
        · simp [hle]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      let prefixSet := Finset.univ.filter fun i : Fin M => i ≤ lastIdx
      have hSt_sub : St ⊆ prefixSet := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ht.monotone (show j ≤ ⟨k, Nat.lt_succ_self k⟩ from Nat.le_of_lt_succ j.isLt)⟩
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hfilter1 : prefixSet.filter (fun i => i ∈ St) = St := by
        ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi => hSt_sub hi
      have hfilter2 : prefixSet.filter (fun i => i ∉ St) = prefixSet \ St := by
        ext i; simp [Finset.mem_sdiff]
      have hcard_St : St.card = k + 1 := by
        rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
      have hcard_pref : prefixSet.card = lastIdx.val + 1 := by
        have hpeq : prefixSet = Finset.Iic lastIdx := by
          ext i; simp [prefixSet]
        rw [hpeq, Fin.card_Iic]
      have hcard_sdiff : (prefixSet \ St).card = lastIdx.val - k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSt_sub, hcard_pref, hcard_St]
        omega
      rw [hfilter1, hfilter2, hcard_St, hcard_sdiff]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      exact sum_maskGap_prefix ht k (Nat.lt_succ_self k)
  · simp only [ht, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun msk _ => ?_
    split_ifs with h
    · exfalso
      apply ht
      unfold firstMIndices at h
      split_ifs at h with hcnt
      · have ht_eq := Option.some.inj h
        rw [← ht_eq]
        exact fun j₁ j₂ hlt => (maskEmb msk).strictMono hlt
    · rfl

lemma truncMaskUnnorm_nonneg {M m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin m → Fin M) : 0 ≤ truncMaskUnnorm M m a t := by
  rw [truncMaskUnnorm_eq_sum_firstMIndices]
  exact Finset.sum_nonneg fun msk _ => by split_ifs <;> [exact maskWeight_nonneg ha msk; exact le_rfl]

lemma sum_truncMaskUnnorm (M m : ℕ) (a : ℝ) :
    ∑ t : Fin m → Fin M, truncMaskUnnorm M m a t = truncMaskMass M m a := by
  simp_rw [truncMaskUnnorm_eq_sum_firstMIndices]
  rw [Finset.sum_comm]
  unfold truncMaskMass
  refine Finset.sum_congr rfl fun msk _ => ?_
  by_cases h : m ≤ maskCount msk
  · simp only [firstMIndices, h, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
    let f : Fin m → Fin M := fun j => maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt h⟩
    have hsum : (∑ t : Fin m → Fin M, if f = t then maskWeight a msk else 0) = maskWeight a msk := by
      have hrew : ∀ t : Fin m → Fin M,
          (if f = t then maskWeight a msk else 0) =
          if t = f then maskWeight a msk else 0 := fun t => by by_cases ht : t = f <;> simp [ht, eq_comm]
      simp_rw [hrew]
      simp
    exact hsum
  · simp only [firstMIndices, h, dite_false, ite_false, reduceCtorEq, Finset.sum_const_zero]

lemma isProb_truncMaskCond {M m : ℕ} {a : ℝ} (hmM : m ≤ M) (ha0 : 0 < a) (ha1 : a < 1) :
    IsProb (truncMaskCond M m a) := by
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hpos := truncMaskMass_pos hmM ha0 ha1
  refine ⟨fun t => div_nonneg (truncMaskUnnorm_nonneg ha t) hpos.le, ?_⟩
  unfold truncMaskCond
  rw [← Finset.sum_div, sum_truncMaskUnnorm, div_self hpos.ne']

lemma strictMono_of_truncMaskCond_ne_zero {M m : ℕ} {a : ℝ} {t : Fin m → Fin M}
    (ht : truncMaskCond M m a t ≠ 0) : StrictMono t := by
  classical
  unfold truncMaskCond truncMaskUnnorm at ht
  by_contra h
  simp [h] at ht

/-- Summing `∏ i, W (x i) (z i)` over `z : Fin M → β` pinned at an injective `t : Fin m → Fin M`. -/
lemma sum_prod_W_pinned {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M m : ℕ} {W : α → β → ℝ} (hW : IsStoch W) (x : Fin M → α)
    {t : Fin m → Fin M} (ht : Function.Injective t) (y : Fin m → β) :
    (∑ z : Fin M → β, if (fun j : Fin m => z (t j)) = y then ∏ i : Fin M, W (x i) (z i) else 0) =
      ∏ j : Fin m, W (x (t j)) (y j) := by
  classical
  have hterm : ∀ z : Fin M → β,
      (if (fun j : Fin m => z (t j)) = y then ∏ i : Fin M, W (x i) (z i) else 0) =
      ∏ i : Fin M,
        if h : ∃ j : Fin m, t j = i then
          if z i = y (Classical.choose h) then W (x i) (z i) else 0
        else W (x i) (z i) := by
    intro z
    by_cases hz : (fun j : Fin m => z (t j)) = y
    · simp only [hz, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h h2
      · rfl
      · exfalso
        apply h2
        have hc := Classical.choose_spec h
        have hcon := congrFun hz (Classical.choose h)
        simpa only [hc] using hcon
      · rfl
    · simp only [hz, ite_false]
      have hex : ∃ j : Fin m, z (t j) ≠ y j := by
        by_contra hall
        push Not at hall
        exact hz (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (t j₀)) ?_
      have hex' : ∃ j : Fin m, t j = t j₀ := ⟨j₀, rfl⟩
      simp only [hex', ↓reduceDIte]
      have hch : Classical.choose hex' = j₀ := ht (Classical.choose_spec hex')
      simp only [hch, hj₀, ite_false]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin M) (b : β) =>
    if h : ∃ j : Fin m, t j = i then
      if b = y (Classical.choose h) then W (x i) b else 0
    else W (x i) b)]
  have hfac : ∀ i : Fin M,
      (∑ b : β,
        if h : ∃ j : Fin m, t j = i then
          if b = y (Classical.choose h) then W (x i) b else 0
        else W (x i) b) =
      if h : ∃ j : Fin m, t j = i then W (x i) (y (Classical.choose h)) else 1 := by
    intro i
    split_ifs with h
    · simp
    · exact (hW (x i)).2
  simp_rw [hfac]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image t))]
  · rw [Finset.prod_image (fun j₁ _ j₂ _ h => ht h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hex : ∃ j' : Fin m, t j' = t j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte, ht (Classical.choose_spec hex)]
  · intro i _ hi
    have hnot : ¬ ∃ j : Fin m, t j = i := fun ⟨j, hj⟩ =>
      hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp only [hnot, dite_false]

/-- Output marginal of `jointLaw PX W P_mask` equals `∏ j, PY PX W (y j)` when `P_mask` is
supported on injective masks. -/
lemma sum_x_jointLaw_eq_prod_PY {α β : Type*} [Fintype α] [Fintype β] {M m : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} (hPX : IsProb PX)
    {P_mask : (Fin m → Fin M) → ℝ} (hP_mask : IsProb P_mask)
    (h_inj : ∀ t, P_mask t ≠ 0 → Function.Injective t) (y : Fin m → β) :
    ∑ x : Fin M → α, jointLaw PX W P_mask (x, y) = ∏ j : Fin m, PY PX W (y j) := by
  classical
  unfold jointLaw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin m → Fin M,
      (∑ x : Fin M → α, (∏ i : Fin M, PX (x i)) * (P_mask t * ∏ j : Fin m, W (x (t j)) (y j))) =
      P_mask t * ∏ j : Fin m, PY PX W (y j) := by
    intro t
    by_cases ht0 : P_mask t = 0
    · simp [ht0]
    · have ht := h_inj t ht0
      simp_rw [mul_left_comm (∏ i : Fin M, PX _) (P_mask t)]
      rw [← Finset.mul_sum]
      congr 1
      have hrewrite : ∀ x : Fin M → α,
          (∏ i : Fin M, PX (x i)) * (∏ j : Fin m, W (x (t j)) (y j)) =
          ∏ i : Fin M,
            PX (x i) *
              if h : ∃ j : Fin m, t j = i then W (x i) (y (Classical.choose h)) else 1 := by
        intro x
        rw [Finset.prod_mul_distrib]
        congr 1
        symm
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image t))]
        · rw [Finset.prod_image (fun j₁ _ j₂ _ h => ht h)]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hex : ∃ j' : Fin m, t j' = t j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte, ht (Classical.choose_spec hex)]
        · intro i _ hi
          have hnot : ¬ ∃ j : Fin m, t j = i := fun ⟨j, hj⟩ =>
            hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp only [hnot, dite_false]
      simp_rw [hrewrite]
      rw [← Fintype.prod_sum (fun (i : Fin M) (a : α) =>
        PX a * if h : ∃ j : Fin m, t j = i then W a (y (Classical.choose h)) else 1)]
      have hfac : ∀ i : Fin M,
          (∑ a : α, PX a * if h : ∃ j : Fin m, t j = i then W a (y (Classical.choose h)) else 1) =
          if h : ∃ j : Fin m, t j = i then PY PX W (y (Classical.choose h)) else 1 := by
        intro i
        split_ifs with h
        · rfl
        · simp [hPX.2]
      simp_rw [hfac]
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image t))]
      · rw [Finset.prod_image (fun j₁ _ j₂ _ h => ht h)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hex : ∃ j' : Fin m, t j' = t j := ⟨j, rfl⟩
        simp only [hex, ↓reduceDIte, ht (Classical.choose_spec hex)]
      · intro i _ hi
        have hnot : ¬ ∃ j : Fin m, t j = i := fun ⟨j, hj⟩ =>
          hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        simp only [hnot, dite_false]
  simp_rw [hinner, ← Finset.sum_mul, hP_mask.2, one_mul]

/-- Input marginal of `jointLaw PX W P_mask` equals `∏ i, PX (x i)`. -/
lemma sum_y_jointLaw_eq_prod_PX {α β : Type*} [Fintype α] [Fintype β] {M m : ℕ}
    {PX : α → ℝ} {W : α → β → ℝ} (hW : IsStoch W)
    {P_mask : (Fin m → Fin M) → ℝ} (hP_mask : IsProb P_mask) (x : Fin M → α) :
    ∑ y : Fin m → β, jointLaw PX W P_mask (x, y) = ∏ i : Fin M, PX (x i) := by
  unfold jointLaw
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ t : Fin m → Fin M,
      (∑ y : Fin m → β, P_mask t * ∏ j : Fin m, W (x (t j)) (y j)) = P_mask t := by
    intro t
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin m) (b : β) => W (x (t j)) b)]
    simp_rw [fun j => (hW (x (t j))).2, Finset.prod_const_one, mul_one]
  simp_rw [hinner, hP_mask.2, mul_one]

/-- Exact bridge between `Real.log 2 * HighDeletionLimit.mutInfo` and `KL_nats`. -/
lemma log_two_mul_mutInfo_eq_KL_nats {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {μ : Ω → ℝ} (hμ : HighDeletionLimit.IsDist μ) (X : Ω → A) (Y : Ω → B) :
    Real.log 2 * HighDeletionLimit.mutInfo μ X Y =
      KL_nats (fun ab : A × B => HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) ab)
        (fun ab : A × B => HighDeletionLimit.law μ X ab.1 * HighDeletionLimit.law μ Y ab.2) := by
  unfold HighDeletionLimit.mutInfo KL_nats
  rw [HighDeletionLimit.ent_eq_sum_of_subset μ X Finset.univ (fun _ => Finset.mem_univ _),
    HighDeletionLimit.ent_eq_sum_of_subset μ Y Finset.univ (fun _ => Finset.mem_univ _),
    HighDeletionLimit.ent_pair_eq_double_sum μ X Y Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : A, ∀ b : B,
      (if HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) = 0 then 0
       else HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) *
         Real.log (HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) /
           (HighDeletionLimit.law μ X a * HighDeletionLimit.law μ Y b))) =
      -hNat (HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b)) -
        HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (HighDeletionLimit.law μ X a) -
        HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) * Real.log (HighDeletionLimit.law μ Y b) := by
    intro a b
    by_cases h0 : HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) = 0
    · simp [h0]
    · have ha : HighDeletionLimit.law μ X a ≠ 0 := fun hz =>
        h0 (HighDeletionLimit.law_pair_eq_zero_of_left_zero hμ X Y b hz)
      have hb : HighDeletionLimit.law μ Y b ≠ 0 := fun hz =>
        h0 (HighDeletionLimit.law_pair_eq_zero_of_right_zero hμ X Y a hz)
      simp only [h0, ite_false]
      rw [Real.log_div h0 (mul_ne_zero ha hb), Real.log_mul ha hb]
      unfold hNat
      ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hA : (∑ a : A, ∑ b : B,
      HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) *
        Real.log (HighDeletionLimit.law μ X a)) =
      -∑ a : A, hNat (HighDeletionLimit.law μ X a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, HighDeletionLimit.law_pair_sum_right μ X Y Finset.univ
      (fun _ => Finset.mem_univ _) a]
    unfold hNat
    ring
  have hB : (∑ a : A, ∑ b : B,
      HighDeletionLimit.law μ (fun ω => (X ω, Y ω)) (a, b) *
        Real.log (HighDeletionLimit.law μ Y b)) =
      -∑ b : B, hNat (HighDeletionLimit.law μ Y b) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, HighDeletionLimit.law_pair_sum_left μ X Y Finset.univ
      (fun _ => Finset.mem_univ _) b]
    unfold hNat
    ring
  rw [hA, hB]
  simp_rw [hNat_eq_log_two_mul_hBit, ← Finset.mul_sum]
  ring

/-- Independence is preserved under deterministic post-processing of each coordinate. -/
lemma indep_comp {Ω A B C D : Type*} [Fintype Ω] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D]
    (μ : Ω → ℝ) (X : Ω → A) (Z : Ω → B) (f : A → C) (g : B → D)
    (hind : ∀ a b, HighDeletionLimit.law μ (fun ω => (X ω, Z ω)) (a, b) =
      HighDeletionLimit.law μ X a * HighDeletionLimit.law μ Z b) :
    ∀ c d, HighDeletionLimit.law μ (fun ω => (f (X ω), g (Z ω))) (c, d) =
      HighDeletionLimit.law μ (fun ω => f (X ω)) c *
        HighDeletionLimit.law μ (fun ω => g (Z ω)) d := by
  intro c d
  let sA := Finset.univ.image X
  let sB := Finset.univ.image Z
  have hsA : ∀ ω, X ω ∈ sA := fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  have hsB : ∀ ω, Z ω ∈ sB := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hlhs : HighDeletionLimit.law μ (fun ω => (f (X ω), g (Z ω))) (c, d) =
      ∑ a ∈ sA, ∑ b ∈ sB,
        if f a = c ∧ g b = d then HighDeletionLimit.law μ (fun ω => (X ω, Z ω)) (a, b) else 0 := by
    have h1 := HighDeletionLimit.sum_law_mul μ (fun ω => (X ω, Z ω)) (sA ×ˢ sB)
      (fun ω => Finset.mem_product.mpr ⟨hsA ω, hsB ω⟩)
      (fun ab => if f ab.1 = c ∧ g ab.2 = d then (1 : ℝ) else 0)
    rw [Finset.sum_product] at h1
    have h2 : (∑ a ∈ sA, ∑ b ∈ sB,
        HighDeletionLimit.law μ (fun ω => (X ω, Z ω)) (a, b) *
          (if f a = c ∧ g b = d then (1 : ℝ) else 0)) =
        ∑ a ∈ sA, ∑ b ∈ sB,
          if f a = c ∧ g b = d then HighDeletionLimit.law μ (fun ω => (X ω, Z ω)) (a, b) else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [← h2, h1]
    unfold HighDeletionLimit.law
    refine Finset.sum_congr rfl fun ω _ => by
      by_cases h : (f (X ω), g (Z ω)) = (c, d)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
      · have h' : ¬ (f (X ω) = c ∧ g (Z ω) = d) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [h, h']
  have hrhsA : HighDeletionLimit.law μ (fun ω => f (X ω)) c =
      ∑ a ∈ sA, if f a = c then HighDeletionLimit.law μ X a else 0 := by
    have h1 := HighDeletionLimit.sum_law_mul μ X sA hsA (fun a => if f a = c then (1 : ℝ) else 0)
    have h2 : (∑ a ∈ sA, HighDeletionLimit.law μ X a * (if f a = c then (1 : ℝ) else 0)) =
        ∑ a ∈ sA, if f a = c then HighDeletionLimit.law μ X a else 0 :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [← h2, h1]
    unfold HighDeletionLimit.law
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  have hrhsB : HighDeletionLimit.law μ (fun ω => g (Z ω)) d =
      ∑ b ∈ sB, if g b = d then HighDeletionLimit.law μ Z b else 0 := by
    have h1 := HighDeletionLimit.sum_law_mul μ Z sB hsB (fun b => if g b = d then (1 : ℝ) else 0)
    have h2 : (∑ b ∈ sB, HighDeletionLimit.law μ Z b * (if g b = d then (1 : ℝ) else 0)) =
        ∑ b ∈ sB, if g b = d then HighDeletionLimit.law μ Z b else 0 :=
      Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [← h2, h1]
    unfold HighDeletionLimit.law
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [hlhs, hrhsA, hrhsB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hind a b]
  by_cases h1 : f a = c <;> by_cases h2 : g b = d <;> simp [h1, h2]

lemma filter_finRange_eq_ofFn_maskEmb {M : ℕ} (msk : Fin M → Bool) :
    (List.finRange M).filter (fun i => msk i) = List.ofFn (maskEmb msk) := by
  have hlist : ∀ {l₁ l₂ : List (Fin M)}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h
      cases l₂ with
      | nil => rfl
      | cons b _ => exfalso; simpa using (h b).mpr (by simp)
    | cons a t₁ ih =>
      intro l₂ h1 h2 h
      cases l₂ with
      | nil => exfalso; simpa using (h a).mp (by simp)
      | cons b t₂ =>
        rw [List.pairwise_cons] at h1 h2
        have hab : a = b := by
          have ha : a ∈ b :: t₂ := (h a).mp (by simp)
          have hb : b ∈ a :: t₁ := (h b).mpr (by simp)
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact False.elim (lt_asymm (h2.1 a ha') (h1.1 b hb'))
        subst hab
        congr 1
        refine ih h1.2 h2.2 fun x => ?_
        have hx := h x
        simp only [List.mem_cons] at hx
        constructor
        · intro hx1
          have hne : x ≠ a := (ne_of_lt (h1.1 x hx1)).symm
          rcases hx.mp (Or.inr hx1) with rfl | hx2
          · exact False.elim (hne rfl)
          · exact hx2
        · intro hx2
          have hne : x ≠ a := (ne_of_lt (h2.1 x hx2)).symm
          rcases hx.mpr (Or.inr hx2) with rfl | hx1
          · exact False.elim (hne rfl)
          · exact hx1
  refine hlist ((List.pairwise_lt_finRange M).filter _) ?_ ?_
  · rw [List.pairwise_ofFn]
    exact fun i j hij => (maskEmb msk).strictMono hij
  · intro i
    rw [List.mem_filter, List.mem_ofFn]
    simp only [List.mem_finRange, true_and]
    have hrange := Finset.range_orderEmbOfFin
      (Finset.univ.filter fun u : Fin M => msk u = true) rfl
    change msk i = true ↔ i ∈ Set.range ((Finset.univ.filter fun u : Fin M => msk u = true).orderEmbOfFin rfl)
    rw [hrange]
    simp

/-- Prefix-restriction of retained symbols: when `maskCount (M|_N) ≤ m ≤ maskCount M`,
the first `N` block's output `retainAlpha (Z|_N) (M|_N)` is the `maskCount (M|_N)`-prefix
of the first `m` retained symbols of `(Z, M)`. -/
lemma retainAlpha_prefix_eq_take {β : Type*} {N M m : ℕ} (hNM : N ≤ M)
    (z : Fin M → β) (msk : Fin M → Bool)
    (h1 : maskCount (fun i : Fin N => msk ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩) ≤ m)
    (h2 : m ≤ maskCount msk) :
    let zN : Fin N → β := fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩
    let mN : Fin N → Bool := fun i => msk ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩
    retainAlpha zN mN =
      (List.ofFn (fun j : Fin m => z (maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt h2⟩))).take
        (maskCount mN) := by
  intro zN mN
  have hofFn :
      List.ofFn (fun j : Fin m => z (maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt h2⟩)) =
        (retainAlpha z msk).take m := by
    unfold retainAlpha
    rw [filter_finRange_eq_ofFn_maskEmb, List.map_ofFn]
    apply List.ext_getElem
    · simp [Nat.min_eq_left h2]
    · intro i hi1 hi2
      simp [List.getElem_take]
  rw [hofFn, List.take_take, Nat.min_eq_left h1]
  let K := M - N
  have hM : N + K = M := Nat.add_sub_cancel' hNM
  let e : Fin (N + K) ≃ Fin M := finCongr hM
  have hfin_map : List.finRange M = (List.finRange (N + K)).map e := by
    apply List.ext_getElem
    · simp [hM]
    · intro i hi1 hi2
      ext; simp [e]
  have hret_cong : retainAlpha z msk = retainAlpha (z ∘ e) (msk ∘ e) := by
    unfold retainAlpha
    rw [hfin_map, List.filter_map, List.map_map]
  rw [hret_cong, retainAlpha_split]
  have hzN : leftPart (z ∘ e) = zN := by
    funext i; rfl
  have hmN : leftPart (msk ∘ e) = mN := by
    funext i; rfl
  rw [hzN, hmN, List.take_append_of_le_length (by rw [length_retainAlpha_eq_maskCount]),
    List.take_of_length_le (by rw [length_retainAlpha_eq_maskCount])]

/-- Shared finite-horizon upper coupling inequality (used by both `SI-07a` Sun Theorem 2(b)
and `SI-07c` Theorem E sub-`1/4` bound): bounds `iidDelMutualInfoNats N a PX W` by the
fixed-output `KL_nats` under `truncMaskCond M m a` plus binomial mask-count tails and
`log 2 + log (N + 1)`. -/
theorem iidDelMutualInfoNats_le_truncMask_KL
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {N M m : ℕ} {a : ℝ} {PX : α → ℝ} {W : α → β → ℝ}
    (hNM : N ≤ M) (hmM : m ≤ M) (ha0 : 0 < a) (ha1 : a < 1)
    (hPX : IsProb PX) (hW : IsStoch W) :
    iidDelMutualInfoNats N a PX W ≤
      truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) +
      (probMaskCountGt N m a + probMaskCountLt M m a) *
        ((N : ℝ) * Real.log (Fintype.card α : ℝ)) +
      Real.log 2 + Real.log ((N + 1 : ℕ) : ℝ) := by
  classical
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hlog2_pos : 0 < Real.log 2 := HighDeletionLimit.log_two_pos
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hmass_pos : 0 < truncMaskMass M m a := truncMaskMass_pos hmM ha0 ha1
  let ΩM := (Fin M → α) × (Fin M → Bool) × (Fin M → β)
  let μ := dmcDelJoint M a PX W
  have hμ : HighDeletionLimit.IsDist μ := isDist_dmcDelJoint hPX hW ha
  let X_M : ΩM → (Fin M → α) := Prod.fst
  let M_M : ΩM → (Fin M → Bool) := fun ω => ω.2.1
  let Z_M : ΩM → (Fin M → β) := fun ω => ω.2.2
  let projX : (Fin M → α) → (Fin N → α) := fun x i => x ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩
  let projM : (Fin M → Bool) → (Fin N → Bool) := fun msk i => msk ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩
  let projZ : (Fin M → β) → (Fin N → β) := fun z i => z ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩
  let X_N : ΩM → (Fin N → α) := fun ω => projX (X_M ω)
  let M_N : ΩM → (Fin N → Bool) := fun ω => projM (M_M ω)
  let Z_N : ΩM → (Fin N → β) := fun ω => projZ (Z_M ω)
  let Y_N : ΩM → List β := fun ω => retainAlpha (Z_N ω) (M_N ω)
  let L_N : ΩM → Fin (N + 1) := fun ω => ⟨maskCount (M_N ω), Nat.lt_succ_of_le (maskCount_le _)⟩
  let E₁ : ΩM → Bool := fun ω => decide (maskCount (M_N ω) ≤ m ∧ m ≤ maskCount (M_M ω))
  let E₂ : ΩM → Bool := fun ω => decide (m ≤ maskCount (M_M ω))
  let Y_cap : ΩM → Option (Fin m → β) := fun ω =>
    (firstMIndices m (M_M ω)).map (fun t j => Z_M ω (t j))
  -- Step 1: Marginal of `(X_N, Y_N)` on `Ω_M` matches `dmcDelJoint N a PX W`
  have hMN_eq : N + (M - N) = M := Nat.add_sub_cancel' hNM
  have hlaw_XN_YN : ∀ x y,
      HighDeletionLimit.law (dmcDelJoint N a PX W)
        (fun ω => (ω.1, retainAlpha ω.2.2 ω.2.1)) (x, y) =
      HighDeletionLimit.law μ (fun ω => (X_N ω, Y_N ω)) (x, y) := by
    intro x y
    let K := M - N
    have hK : N + K = M := hMN_eq
    let castEquiv : ΩM ≃
        ((Fin N → α) × (Fin N → Bool) × (Fin N → β)) ×
        ((Fin K → α) × (Fin K → Bool) × (Fin K → β)) :=
      { toFun := fun ω =>
          ((fun i => ω.1 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩,
            fun i => ω.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩,
            fun i => ω.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩),
           (fun j => ω.1 ⟨N + j.val, by omega⟩,
            fun j => ω.2.1 ⟨N + j.val, by omega⟩,
            fun j => ω.2.2 ⟨N + j.val, by omega⟩))
        invFun := fun p =>
          (fun i => if h : i.val < N then p.1.1 ⟨i.val, h⟩ else p.2.1 ⟨i.val - N, by omega⟩,
           fun i => if h : i.val < N then p.1.2.1 ⟨i.val, h⟩ else p.2.2.1 ⟨i.val - N, by omega⟩,
           fun i => if h : i.val < N then p.1.2.2 ⟨i.val, h⟩ else p.2.2.2 ⟨i.val - N, by omega⟩)
        left_inv := fun ⟨xx, mm, zz⟩ => by
          ext i <;>
          · by_cases h : i.val < N
            · simp [h]
            · simp only [h, ↓reduceDIte]
              congr 1; ext; dsimp; omega
        right_inv := fun ⟨⟨x1, m1, z1⟩, ⟨x2, m2, z2⟩⟩ => by
          ext i
          · simp [i.isLt]
          · simp [i.isLt]
          · simp [i.isLt]
          · have hnot : ¬ (N + i.val < N) := by omega
            simp [hnot]
          · have hnot : ¬ (N + i.val < N) := by omega
            simp [hnot]
          · have hnot : ¬ (N + i.val < N) := by omega
            simp [hnot] }
    have hμ_factor : ∀ p, μ (castEquiv.symm p) =
        dmcDelJoint N a PX W p.1 * dmcDelJoint K a PX W p.2 := by
      intro p
      unfold μ dmcDelJoint
      have hsplit_prod : ∀ {f : Fin M → ℝ},
          (∏ i : Fin M, f i) =
            (∏ i : Fin N, f ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩) *
            (∏ j : Fin K, f ⟨N + j.val, by omega⟩) := by
        intro f
        rw [← Equiv.prod_comp (finCongr hK)]
        rw [Fin.prod_univ_add]
        rfl
      rw [hsplit_prod, maskWeight, hsplit_prod]
      have hl1 : ∀ i : Fin N, (castEquiv.symm p).1 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = p.1.1 i :=
        fun i => by simp [castEquiv, i.isLt]
      have hl2 : ∀ i : Fin N, (castEquiv.symm p).2.1 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = p.1.2.1 i :=
        fun i => by simp [castEquiv, i.isLt]
      have hl3 : ∀ i : Fin N, (castEquiv.symm p).2.2 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = p.1.2.2 i :=
        fun i => by simp [castEquiv, i.isLt]
      have hr1 : ∀ j : Fin K, (castEquiv.symm p).1 ⟨N + j.val, by omega⟩ = p.2.1 j :=
        fun j => by
          have hnot : ¬ (N + j.val < N) := by omega
          change (if h : N + j.val < N then p.1.1 ⟨N + j.val, h⟩
            else p.2.1 ⟨N + j.val - N, by omega⟩) = p.2.1 j
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2.1 (Fin.ext (by dsimp; omega))
      have hr2 : ∀ j : Fin K, (castEquiv.symm p).2.1 ⟨N + j.val, by omega⟩ = p.2.2.1 j :=
        fun j => by
          have hnot : ¬ (N + j.val < N) := by omega
          change (if h : N + j.val < N then p.1.2.1 ⟨N + j.val, h⟩
            else p.2.2.1 ⟨N + j.val - N, by omega⟩) = p.2.2.1 j
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2.2.1 (Fin.ext (by dsimp; omega))
      have hr3 : ∀ j : Fin K, (castEquiv.symm p).2.2 ⟨N + j.val, by omega⟩ = p.2.2.2 j :=
        fun j => by
          have hnot : ¬ (N + j.val < N) := by omega
          change (if h : N + j.val < N then p.1.2.2 ⟨N + j.val, h⟩
            else p.2.2.2 ⟨N + j.val - N, by omega⟩) = p.2.2.2 j
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2.2.2 (Fin.ext (by dsimp; omega))
      simp_rw [hl1, hl2, hl3, hr1, hr2, hr3]
      unfold maskWeight
      ring
    unfold HighDeletionLimit.law
    conv_rhs => rw [← Equiv.sum_comp castEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hxN : ∀ ω₂, X_N (castEquiv.symm (ω₁, ω₂)) = ω₁.1 := fun ω₂ => by
      funext i; simp [X_N, projX, X_M, castEquiv, i.isLt]
    have hmN : ∀ ω₂, M_N (castEquiv.symm (ω₁, ω₂)) = ω₁.2.1 := fun ω₂ => by
      funext i; simp [M_N, projM, M_M, castEquiv, i.isLt]
    have hzN : ∀ ω₂, Z_N (castEquiv.symm (ω₁, ω₂)) = ω₁.2.2 := fun ω₂ => by
      funext i; simp [Z_N, projZ, Z_M, castEquiv, i.isLt]
    simp_rw [Y_N, hxN, hmN, hzN, hμ_factor]
    by_cases h : (ω₁.1, retainAlpha ω₁.2.2 ω₁.2.1) = (x, y)
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, (isDist_dmcDelJoint (n := K) hPX hW ha).2, mul_one]
    · simp [h]
  have hmi_eq : iidDelMutualInfoNats N a PX W =
      Real.log 2 * HighDeletionLimit.mutInfo μ X_N Y_N := by
    rw [iidDelMutualInfoNats_eq_log_two_mul_mutInfo hPX hW ha]
    congr 1
    exact HighDeletionLimit.mutInfo_eq_of_joint_law_eq _ _ _ _ _ _ hlaw_XN_YN
  -- Step 2: Independence of `X_M` and `M_M` (hence of `X_N` / `X_M` and `(E₁, L_N)` / `E₂`)
  have hind_XM : ∀ x msk,
      HighDeletionLimit.law μ (fun ω => (X_M ω, M_M ω)) (x, msk) =
        HighDeletionLimit.law μ X_M x * HighDeletionLimit.law μ M_M msk := by
    intro x msk
    rw [law_dmcDelJoint_XM a hW, law_dmcDelJoint_X a hW, law_dmcDelJoint_M a hPX hW]
  let fEL : (Fin M → Bool) → Bool × Fin (N + 1) := fun msk =>
    (decide (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk),
     ⟨maskCount (projM msk), Nat.lt_succ_of_le (maskCount_le _)⟩)
  have hind_XN_EL : ∀ x el,
      HighDeletionLimit.law μ (fun ω => (X_N ω, (E₁ ω, L_N ω))) (x, el) =
        HighDeletionLimit.law μ X_N x * HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) el :=
    indep_comp μ X_M M_M projX fEL hind_XM
  have hind_XM_EL : ∀ x el,
      HighDeletionLimit.law μ (fun ω => (X_M ω, (E₁ ω, L_N ω))) (x, el) =
        HighDeletionLimit.law μ X_M x * HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) el :=
    indep_comp μ X_M M_M id fEL hind_XM
  have hind_XM_E₂ : ∀ x b,
      HighDeletionLimit.law μ (fun ω => (X_M ω, E₂ ω)) (x, b) =
        HighDeletionLimit.law μ X_M x * HighDeletionLimit.law μ E₂ b :=
    indep_comp μ X_M M_M id (fun msk => decide (m ≤ maskCount msk)) hind_XM
  -- Step 3: Reveal `(E₁, L_N)` and split over `E₁ = true` vs `E₁ = false`
  have hstep1 : HighDeletionLimit.mutInfo μ X_N Y_N ≤
      ∑ el : Bool × Fin (N + 1),
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) el *
          HighDeletionLimit.mutInfo (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) el)
            X_N Y_N := by
    calc HighDeletionLimit.mutInfo μ X_N Y_N
        ≤ HighDeletionLimit.mutInfo μ X_N (fun ω => (Y_N ω, (E₁ ω, L_N ω))) :=
          HighDeletionLimit.mutInfo_comp_right_le hμ X_N
            (fun ω => (Y_N ω, (E₁ ω, L_N ω))) Prod.fst
      _ = _ := HighDeletionLimit.mutInfo_pair_right_of_indep hμ X_N Y_N
          (fun ω => (E₁ ω, L_N ω)) Finset.univ (fun _ => Finset.mem_univ _) hind_XN_EL
  rw [Fintype.sum_prod_type] at hstep1
  -- Step 4: Bound `E₁ = true` fibers by `mutInfo _ X_M Y_cap`
  have htrue_le :
      (∑ l : Fin (N + 1),
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (true, l) *
          HighDeletionLimit.mutInfo
            (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (true, l)) X_N Y_N) ≤
      HighDeletionLimit.mutInfo μ X_M (fun ω => (Y_cap ω, (E₁ ω, L_N ω))) := by
    rw [HighDeletionLimit.mutInfo_pair_right_of_indep hμ X_M Y_cap (fun ω => (E₁ ω, L_N ω))
      Finset.univ (fun _ => Finset.mem_univ _) hind_XM_EL, Fintype.sum_prod_type]
    have hnonneg_false : 0 ≤ ∑ l : Fin (N + 1),
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (false, l) *
          HighDeletionLimit.mutInfo
            (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (false, l)) X_M Y_cap := by
      refine Finset.sum_nonneg fun l _ => ?_
      rcases eq_or_lt_of_le (HighDeletionLimit.law_nonneg hμ (fun ω => (E₁ ω, L_N ω)) (false, l))
        with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le
          (HighDeletionLimit.mutInfo_nonneg (HighDeletionLimit.isDist_condDist hμ _ hpos) _ _)
    have hle_true :
        (∑ l : Fin (N + 1),
          HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (true, l) *
            HighDeletionLimit.mutInfo
              (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (true, l)) X_N Y_N) ≤
        ∑ l : Fin (N + 1),
          HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (true, l) *
            HighDeletionLimit.mutInfo
              (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (true, l)) X_M Y_cap := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases eq_or_lt_of_le (HighDeletionLimit.law_nonneg hμ (fun ω => (E₁ ω, L_N ω)) (true, l))
        with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        let ν := HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (true, l)
        have hν := HighDeletionLimit.isDist_condDist hμ (fun ω => (E₁ ω, L_N ω)) hpos
        let takeOpt : Option (Fin m → β) → List β := fun o =>
          match o with | none => [] | some f => (List.ofFn f).take l.val
        have hY_congr : ∀ ω, ν ω ≠ 0 → Y_N ω = takeOpt (Y_cap ω) := by
          intro ω hω
          have hEL : (E₁ ω, L_N ω) = (true, l) := by
            by_contra hne
            apply hω
            simp [ν, HighDeletionLimit.condDist, hne]
          have hE1 : maskCount (M_N ω) ≤ m ∧ m ≤ maskCount (M_M ω) := by
            have := (Prod.mk.inj hEL).1
            simpa [E₁] using this
          have hL : maskCount (M_N ω) = l.val := by
            have := congrArg Fin.val (Prod.mk.inj hEL).2
            simpa [L_N] using this
          have hYcap : Y_cap ω =
              some (fun j : Fin m => Z_M ω (maskEmb (M_M ω) ⟨j.val, lt_of_lt_of_le j.isLt hE1.2⟩)) := by
            simp [Y_cap, firstMIndices, hE1.2]
          rw [hYcap]
          simp only [takeOpt, ← hL]
          exact retainAlpha_prefix_eq_take hNM (Z_M ω) (M_M ω) hE1.1 hE1.2
        have hmi_congr : HighDeletionLimit.mutInfo ν X_N Y_N =
            HighDeletionLimit.mutInfo ν X_N (fun ω => takeOpt (Y_cap ω)) := by
          unfold HighDeletionLimit.mutInfo
          rw [HighDeletionLimit.ent_congr_of_supp ν Y_N (fun ω => takeOpt (Y_cap ω)) hY_congr,
            HighDeletionLimit.ent_congr_of_supp ν (fun ω => (X_N ω, Y_N ω))
              (fun ω => (X_N ω, takeOpt (Y_cap ω))) (fun ω hω => Prod.ext rfl (hY_congr ω hω))]
        rw [hmi_congr]
        calc HighDeletionLimit.mutInfo ν X_N (fun ω => takeOpt (Y_cap ω))
            ≤ HighDeletionLimit.mutInfo ν X_N Y_cap :=
              HighDeletionLimit.mutInfo_comp_right_le hν X_N Y_cap takeOpt
          _ = HighDeletionLimit.mutInfo ν Y_cap X_N := HighDeletionLimit.mutInfo_symm ν _ _
          _ ≤ HighDeletionLimit.mutInfo ν Y_cap X_M :=
              HighDeletionLimit.mutInfo_comp_right_le hν Y_cap X_M projX
          _ = HighDeletionLimit.mutInfo ν X_M Y_cap := HighDeletionLimit.mutInfo_symm ν _ _
    simp only [Fintype.sum_bool]
    linarith
  -- Step 5: Bound `E₁ = false` fibers by `(probMaskCountGt N m a + probMaskCountLt M m a) * N log_2 |α|`
  have hfalse_le :
      (∑ l : Fin (N + 1),
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (false, l) *
          HighDeletionLimit.mutInfo
            (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (false, l)) X_N Y_N) ≤
      (probMaskCountGt N m a + probMaskCountLt M m a) *
        ((N : ℝ) * Real.logb 2 (Fintype.card α : ℝ)) := by
    have hfiber : ∀ l : Fin (N + 1),
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (false, l) *
          HighDeletionLimit.mutInfo
            (HighDeletionLimit.condDist μ (fun ω => (E₁ ω, L_N ω)) (false, l)) X_N Y_N ≤
        HighDeletionLimit.law μ (fun ω => (E₁ ω, L_N ω)) (false, l) *
          ((N : ℝ) * Real.logb 2 (Fintype.card α : ℝ)) := by
      intro l
      rcases eq_or_lt_of_le (HighDeletionLimit.law_nonneg hμ (fun ω => (E₁ ω, L_N ω)) (false, l))
        with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hν := HighDeletionLimit.isDist_condDist hμ (fun ω => (E₁ ω, L_N ω)) hpos
        rw [HighDeletionLimit.mutInfo_symm, HighDeletionLimit.mutInfo_eq_ent_sub_condEnt]
        have hcond_nn := HighDeletionLimit.condEnt_nonneg hν X_N Y_N
        have hent_le := HighDeletionLimit.ent_le_logb_card hν X_N Finset.univ
          (fun _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
          Real.logb_pow] at hent_le
        linarith
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun l _ => hfiber l
    rw [← Finset.sum_mul,
      HighDeletionLimit.law_pair_sum_right μ E₁ L_N Finset.univ (fun _ => Finset.mem_univ _) false]
      at hsum1
    have hE1_false : HighDeletionLimit.law μ E₁ false ≤
        probMaskCountGt N m a + probMaskCountLt M m a := by
      have hlaw_E1 : HighDeletionLimit.law μ E₁ false =
          ∑ msk : Fin M → Bool,
            if ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) then maskWeight a msk else 0 := by
        have hsum_m := HighDeletionLimit.sum_law_mul μ M_M Finset.univ (fun _ => Finset.mem_univ _)
          (fun msk => if ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) then (1 : ℝ) else 0)
        have hlawM : ∀ msk, HighDeletionLimit.law μ M_M msk = maskWeight a msk :=
          law_dmcDelJoint_M a hPX hW
        simp_rw [hlawM] at hsum_m
        have h1 : (∑ msk : Fin M → Bool,
            maskWeight a msk *
              (if ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) then (1 : ℝ) else 0)) =
            ∑ msk : Fin M → Bool,
              if ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) then maskWeight a msk else 0 :=
          Finset.sum_congr rfl fun msk _ => by split_ifs <;> simp
        rw [← h1, hsum_m]
        unfold HighDeletionLimit.law
        refine Finset.sum_congr rfl fun ω _ => by
          by_cases hc : maskCount (M_N ω) ≤ m ∧ m ≤ maskCount (M_M ω)
          · simp [E₁, hc, M_N]
          · simp [E₁, hc, M_N]
      have hproj_gt : (∑ msk : Fin M → Bool,
          if m < maskCount (projM msk) then maskWeight a msk else 0) =
          probMaskCountGt N m a := by
        let K := M - N
        have hK : N + K = M := hMN_eq
        let eM : (Fin M → Bool) ≃ (Fin N → Bool) × (Fin K → Bool) :=
          { toFun := fun msk => (projM msk, fun j => msk ⟨N + j.val, by omega⟩)
            invFun := fun p i =>
              if h : i.val < N then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - N, by omega⟩
            left_inv := fun msk => by
              funext i
              by_cases h : i.val < N
              · simp [projM, h]
              · simp only [h, ↓reduceDIte]
                exact congrArg msk (Fin.ext (by dsimp; omega))
            right_inv := fun ⟨m1, m2⟩ => by
              ext i
              · simp [projM, i.isLt]
              · have hnot : ¬ (N + i.val < N) := by omega
                simp only [hnot, ↓reduceDIte]
                exact congrArg m2 (Fin.ext (by dsimp; omega)) }
        rw [← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
        unfold probMaskCountGt
        refine Finset.sum_congr rfl fun m1 _ => ?_
        have hpm : ∀ m2 : Fin K → Bool, projM (eM.symm (m1, m2)) = m1 := fun m2 => by
          funext i; simp [projM, eM, i.isLt]
        have hmw : ∀ m2 : Fin K → Bool,
            maskWeight a (eM.symm (m1, m2)) = maskWeight a m1 * maskWeight a m2 := fun m2 => by
          unfold maskWeight
          rw [← Equiv.prod_comp (finCongr hK), Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hi : eM.symm (m1, m2) (finCongr hK (Fin.castAdd K i)) = m1 i := by
              change (if h : i.val < N then m1 ⟨i.val, h⟩ else m2 ⟨i.val - N, by omega⟩) = m1 i
              simp [i.isLt]
            rw [hi]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hj : eM.symm (m1, m2) (finCongr hK (Fin.natAdd N j)) = m2 j := by
              have hnot : ¬ (N + j.val < N) := by omega
              change (if h : N + j.val < N then m1 ⟨N + j.val, h⟩
                else m2 ⟨N + j.val - N, by omega⟩) = m2 j
              simp only [hnot, ↓reduceDIte]
              exact congrArg m2 (Fin.ext (by dsimp; omega))
            rw [hj]
        simp_rw [hpm, hmw]
        by_cases hgt : m < maskCount m1
        · simp only [hgt, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
        · simp [hgt]
      rw [hlaw_E1, ← hproj_gt]
      unfold probMaskCountLt
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun msk _ => ?_
      have hw := maskWeight_nonneg ha msk
      by_cases hgt : m < maskCount (projM msk) <;> by_cases hlt : maskCount msk < m
      · have hnot : ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) := by omega
        simp [hnot, hgt, hlt]; linarith
      · have hnot : ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) := by omega
        simp [hnot, hgt, hlt]
      · have hnot : ¬ (maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk) := by omega
        simp [hnot, hgt, hlt]
      · have hok : maskCount (projM msk) ≤ m ∧ m ≤ maskCount msk := by omega
        simp [hok, hgt, hlt]
    have hlog_nn : 0 ≤ (N : ℝ) * Real.logb 2 (Fintype.card α : ℝ) :=
      mul_nonneg (Nat.cast_nonneg N)
        (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hPX.card_pos))
    exact le_trans hsum1 (mul_le_mul_of_nonneg_right hE1_false hlog_nn)
  -- Step 6: Chain rule on `I(X_M; Y_cap, (E₁, L_N)) ≤ I(X_M; Y_cap) + log_2 2 + log_2 (N + 1)`
  have hchain :
      HighDeletionLimit.mutInfo μ X_M (fun ω => (Y_cap ω, (E₁ ω, L_N ω))) ≤
        HighDeletionLimit.mutInfo μ X_M Y_cap + 1 + Real.logb 2 ((N + 1 : ℕ) : ℝ) := by
    have hswap :
        HighDeletionLimit.mutInfo μ X_M (fun ω => (Y_cap ω, (E₁ ω, L_N ω))) =
          HighDeletionLimit.mutInfo μ X_M (fun ω => ((E₁ ω, L_N ω), Y_cap ω)) := by
      rw [HighDeletionLimit.mutInfo_symm μ X_M _, HighDeletionLimit.mutInfo_symm μ X_M _]
      exact (HighDeletionLimit.mutInfo_comp_left_eq_of_injective μ
        (fun ω => (Y_cap ω, (E₁ ω, L_N ω))) X_M (f := Prod.swap) Prod.swap_injective).symm
    rw [hswap, HighDeletionLimit.mutInfo_pair_right]
    have h1 := HighDeletionLimit.condEnt_nonneg hμ (fun ω => (E₁ ω, L_N ω)) (fun ω => (X_M ω, Y_cap ω))
    have h2 := HighDeletionLimit.condEnt_le_ent hμ (fun ω => (E₁ ω, L_N ω)) Y_cap
    have h3 := HighDeletionLimit.ent_le_logb_card hμ (fun ω => (E₁ ω, L_N ω)) Finset.univ
      (fun _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h3
    linarith
  -- Step 7: Identify `Real.log 2 * I(X_M; Y_cap)` with `truncMaskMass * KL_nats (jointLaw ...) (prodLaw ...)`
  have hcap_eq : Real.log 2 * HighDeletionLimit.mutInfo μ X_M Y_cap =
      truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) := by
    have hE2_det : HighDeletionLimit.mutInfo μ X_M Y_cap =
        HighDeletionLimit.mutInfo μ X_M (fun ω => (Y_cap ω, E₂ ω)) := by
      have hinj : Function.Injective (fun o : Option (Fin m → β) => (o, o.isSome)) :=
        fun _ _ h => (Prod.mk.inj h).1
      have hisSome : (fun ω => (Y_cap ω, E₂ ω)) = (fun ω => (Y_cap ω, (Y_cap ω).isSome)) := by
        funext ω
        simp only [Y_cap, E₂, firstMIndices]
        split_ifs with h <;> simp [h]
      rw [hisSome, HighDeletionLimit.mutInfo_symm μ X_M _, HighDeletionLimit.mutInfo_symm μ X_M _]
      exact (HighDeletionLimit.mutInfo_comp_left_eq_of_injective μ Y_cap X_M hinj).symm
    rw [hE2_det, HighDeletionLimit.mutInfo_pair_right_of_indep hμ X_M Y_cap E₂ Finset.univ
      (fun _ => Finset.mem_univ _) hind_XM_E₂, Fintype.sum_bool]
    -- `E₂ = false` term vanishes because `Y_cap = none` constantly on `E₂ = false`
    have hfalse0 : HighDeletionLimit.law μ E₂ false *
        HighDeletionLimit.mutInfo (HighDeletionLimit.condDist μ E₂ false) X_M Y_cap = 0 := by
      rcases eq_or_lt_of_le (HighDeletionLimit.law_nonneg hμ E₂ false) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hν := HighDeletionLimit.isDist_condDist hμ E₂ hpos
        have hconst : ∀ ω, HighDeletionLimit.condDist μ E₂ false ω ≠ 0 → Y_cap ω = none := by
          intro ω hω
          have hE : E₂ ω = false := by
            by_contra hne; apply hω; simp [HighDeletionLimit.condDist, hne]
          have hlt : ¬ m ≤ maskCount (M_M ω) := by simpa [E₂] using hE
          simp [Y_cap, firstMIndices, hlt]
        have hmi_nn := HighDeletionLimit.mutInfo_nonneg hν X_M Y_cap
        have hmi_le : HighDeletionLimit.mutInfo (HighDeletionLimit.condDist μ E₂ false) X_M Y_cap ≤ 0 := by
          rw [HighDeletionLimit.mutInfo_eq_ent_sub_condEnt]
          have hcond_nn := HighDeletionLimit.condEnt_nonneg hν Y_cap X_M
          have hent_le := ent_le_logb_card_of_supp hν Y_cap ({none} : Finset (Option (Fin m → β)))
            (fun ω hω => Finset.mem_singleton.mpr (hconst ω hω))
          simp only [Finset.card_singleton, Nat.cast_one, Real.logb_one] at hent_le
          linarith
        rw [le_antisymm hmi_le hmi_nn, mul_zero]
    rw [hfalse0, add_zero]
    -- Compute `law μ E₂ true = truncMaskMass M m a`
    have hlaw_E2_true : HighDeletionLimit.law μ E₂ true = truncMaskMass M m a := by
      have hsum_m := HighDeletionLimit.sum_law_mul μ M_M Finset.univ (fun _ => Finset.mem_univ _)
        (fun msk => if m ≤ maskCount msk then (1 : ℝ) else 0)
      have hlawM : ∀ msk, HighDeletionLimit.law μ M_M msk = maskWeight a msk :=
        law_dmcDelJoint_M a hPX hW
      simp_rw [hlawM] at hsum_m
      have h1 : (∑ msk : Fin M → Bool,
          maskWeight a msk * (if m ≤ maskCount msk then (1 : ℝ) else 0)) =
          truncMaskMass M m a := by
        unfold truncMaskMass
        exact Finset.sum_congr rfl fun msk _ => by split_ifs <;> simp
      rw [← h1, hsum_m]
      unfold HighDeletionLimit.law
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases hm : m ≤ maskCount (M_M ω) <;> simp [E₂, hm]
    rw [hlaw_E2_true, ← mul_assoc, mul_comm (Real.log 2), mul_assoc]
    congr 1
    let ν := HighDeletionLimit.condDist μ E₂ true
    have hν : HighDeletionLimit.IsDist ν :=
      HighDeletionLimit.isDist_condDist hμ E₂ (by rwa [hlaw_E2_true])
    obtain ⟨b₀⟩ := hW.nonempty_codomain hPX
    let Y_vec : ΩM → (Fin m → β) := fun ω => (Y_cap ω).getD (fun _ => b₀)
    have hYcap_eq : ∀ ω, ν ω ≠ 0 → Y_cap ω = some (Y_vec ω) := by
      intro ω hω
      have hE : E₂ ω = true := by
        by_contra hne; apply hω; simp [ν, HighDeletionLimit.condDist, hne]
      have hge : m ≤ maskCount (M_M ω) := by simpa [E₂] using hE
      have hfm : firstMIndices m (M_M ω) =
          some (fun j : Fin m => maskEmb (M_M ω) ⟨j.val, lt_of_lt_of_le j.isLt hge⟩) := by
        unfold firstMIndices
        simp only [hge, ↓reduceDIte]
      change (firstMIndices m (M_M ω)).map (fun t j => Z_M ω (t j)) =
        some (((firstMIndices m (M_M ω)).map (fun t j => Z_M ω (t j))).getD (fun _ => b₀))
      rw [hfm]
      rfl
    have hmi_vec : HighDeletionLimit.mutInfo ν X_M Y_cap = HighDeletionLimit.mutInfo ν X_M Y_vec := by
      have h1 : HighDeletionLimit.mutInfo ν X_M Y_cap =
          HighDeletionLimit.mutInfo ν X_M (fun ω => some (Y_vec ω)) := by
        unfold HighDeletionLimit.mutInfo
        rw [HighDeletionLimit.ent_congr_of_supp ν Y_cap (fun ω => some (Y_vec ω)) hYcap_eq,
          HighDeletionLimit.ent_congr_of_supp ν (fun ω => (X_M ω, Y_cap ω))
            (fun ω => (X_M ω, some (Y_vec ω))) (fun ω hω => Prod.ext rfl (hYcap_eq ω hω))]
      rw [h1, HighDeletionLimit.mutInfo_symm ν X_M _, HighDeletionLimit.mutInfo_symm ν X_M _]
      exact HighDeletionLimit.mutInfo_comp_left_eq_of_injective ν Y_vec X_M (Option.some_injective _)
    rw [hmi_vec, log_two_mul_mutInfo_eq_KL_nats hν X_M Y_vec]
    -- Identify joint law `(X_M, Y_vec)` under `ν` with `jointLaw PX W (truncMaskCond M m a)`
    have hjoint_eq : ∀ xy : (Fin M → α) × (Fin m → β),
        HighDeletionLimit.law ν (fun ω => (X_M ω, Y_vec ω)) xy =
          jointLaw PX W (truncMaskCond M m a) xy := by
      rintro ⟨x, y⟩
      rw [HighDeletionLimit.law_condDist, hlaw_E2_true]
      have hnum : HighDeletionLimit.law μ (fun ω => (E₂ ω, (X_M ω, Y_vec ω))) (true, (x, y)) =
          (∏ i : Fin M, PX (x i)) *
            ∑ t : Fin m → Fin M, truncMaskUnnorm M m a t * ∏ j : Fin m, W (x (t j)) (y j) := by
        unfold HighDeletionLimit.law μ dmcDelJoint
        rw [Fintype.sum_prod_type]
        have hx1 : ∀ x' : Fin M → α,
            (∑ mz : (Fin M → Bool) × (Fin M → β),
              if (E₂ (x', mz), (x', Y_vec (x', mz))) = (true, (x, y)) then
                (∏ i : Fin M, PX (x' i) * W (x' i) (mz.2 i)) * maskWeight a mz.1
              else 0) =
            if x' = x then
              (∏ i : Fin M, PX (x' i)) *
                ∑ t : Fin m → Fin M, truncMaskUnnorm M m a t * ∏ j : Fin m, W (x' (t j)) (y j)
            else 0 := by
          intro x'
          by_cases hxx : x' = x
          · subst hxx
            simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Fintype.sum_prod_type]
            have hmsk : ∀ msk : Fin M → Bool,
                (∑ z : Fin M → β,
                  if E₂ (x', (msk, z)) = true ∧ Y_vec (x', (msk, z)) = y then
                    (∏ i : Fin M, PX (x' i) * W (x' i) (z i)) * maskWeight a msk
                  else 0) =
                (∏ i : Fin M, PX (x' i)) *
                  ∑ t : Fin m → Fin M,
                    (if firstMIndices m msk = some t then maskWeight a msk else 0) *
                      ∏ j : Fin m, W (x' (t j)) (y j) := by
              intro msk
              by_cases hge : m ≤ maskCount msk
              · let t₀ : Fin m → Fin M := fun j => maskEmb msk ⟨j.val, lt_of_lt_of_le j.isLt hge⟩
                have hfM : firstMIndices m msk = some t₀ := by simp [firstMIndices, hge, t₀]
                have ht0_inj : Function.Injective t₀ := fun j₁ j₂ h => by
                  have h1 : (⟨j₁.val, lt_of_lt_of_le j₁.isLt hge⟩ : Fin (maskCount msk)) =
                      ⟨j₂.val, lt_of_lt_of_le j₂.isLt hge⟩ := (maskEmb msk).injective h
                  exact Fin.ext (congrArg (Fin.val : Fin (maskCount msk) → ℕ) h1)
                have hrhs_eq :
                    (∑ t : Fin m → Fin M,
                      (if firstMIndices m msk = some t then maskWeight a msk else 0) *
                        ∏ j : Fin m, W (x' (t j)) (y j)) =
                    maskWeight a msk * ∏ j : Fin m, W (x' (t₀ j)) (y j) := by
                  simp_rw [hfM, Option.some.injEq]
                  have hrew : ∀ t : Fin m → Fin M,
                      (if t₀ = t then maskWeight a msk else 0) * ∏ j : Fin m, W (x' (t j)) (y j) =
                      if t = t₀ then maskWeight a msk * ∏ j : Fin m, W (x' (t₀ j)) (y j) else 0 := by
                    intro t
                    by_cases ht : t = t₀
                    · subst ht; simp
                    · have ht' : t₀ ≠ t := Ne.symm ht; simp [ht, ht']
                  simp_rw [hrew]
                  simp
                rw [hrhs_eq, ← sum_prod_W_pinned hW x' ht0_inj y]
                rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                have hcond : (E₂ (x', (msk, z)) = true ∧ Y_vec (x', (msk, z)) = y) ↔
                    (fun j : Fin m => z (t₀ j)) = y := by
                  simp [E₂, Y_vec, Y_cap, M_M, Z_M, hge, hfM]
                rw [Finset.prod_mul_distrib]
                by_cases hc : (fun j : Fin m => z (t₀ j)) = y
                · have hc' := hcond.mpr hc
                  simp only [hc, hc', and_self, ↓reduceIte]; ring
                · have hc' : ¬ (E₂ (x', (msk, z)) = true ∧ Y_vec (x', (msk, z)) = y) :=
                    fun h => hc (hcond.mp h)
                  simp only [hc, hc', ↓reduceIte]; ring
              · have hfM : firstMIndices m msk = none := by
                  unfold firstMIndices
                  simp only [hge, dite_false]
                have hE2f : ∀ z, E₂ (x', (msk, z)) = false := fun z => by
                  change decide (m ≤ maskCount msk) = false
                  exact decide_eq_false hge
                have hL : (∑ z : Fin M → β,
                    if E₂ (x', (msk, z)) = true ∧ Y_vec (x', (msk, z)) = y then
                      (∏ i : Fin M, PX (x' i) * W (x' i) (z i)) * maskWeight a msk
                    else 0) = 0 :=
                  Finset.sum_eq_zero fun z _ => by rw [hE2f z]; simp
                have hR : (∑ t : Fin m → Fin M,
                    (if firstMIndices m msk = some t then maskWeight a msk else 0) *
                      ∏ j : Fin m, W (x' (t j)) (y j)) = 0 :=
                  Finset.sum_eq_zero fun t _ => by rw [hfM]; simp
                rw [hL, hR, mul_zero]
            simp_rw [hmsk, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_mul, ← truncMaskUnnorm_eq_sum_firstMIndices]
          · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, and_false, Finset.sum_const_zero]
        change (∑ x' : Fin M → α, ∑ mz : (Fin M → Bool) × (Fin M → β),
            if (E₂ (x', mz), (x', Y_vec (x', mz))) = (true, (x, y)) then
              (∏ i : Fin M, PX (x' i) * W (x' i) (mz.2 i)) * maskWeight a mz.1
            else 0) = _
        simp_rw [hx1]
        simp
      rw [hnum]
      unfold jointLaw truncMaskCond
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    have hX_eq : ∀ x : Fin M → α,
        HighDeletionLimit.law ν X_M x = ∏ i : Fin M, PX (x i) := by
      intro x
      rw [← HighDeletionLimit.law_pair_sum_right ν X_M Y_vec Finset.univ
        (fun _ => Finset.mem_univ _) x]
      simp_rw [hjoint_eq]
      exact sum_y_jointLaw_eq_prod_PX hW (isProb_truncMaskCond hmM ha0 ha1) x
    have hY_eq : ∀ y : Fin m → β,
        HighDeletionLimit.law ν Y_vec y = ∏ j : Fin m, PY PX W (y j) := by
      intro y
      rw [← HighDeletionLimit.law_pair_sum_left ν X_M Y_vec Finset.univ
        (fun _ => Finset.mem_univ _) y]
      simp_rw [hjoint_eq]
      exact sum_x_jointLaw_eq_prod_PY hPX (isProb_truncMaskCond hmM ha0 ha1)
        (fun t ht => (strictMono_of_truncMaskCond_ne_zero ht).injective) y
    unfold KL_nats prodLaw
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [hjoint_eq xy, hX_eq xy.1, hY_eq xy.2]
  -- Step 8: Assemble all pieces and multiply by `Real.log 2`
  have hbits : HighDeletionLimit.mutInfo μ X_N Y_N ≤
      HighDeletionLimit.mutInfo μ X_M Y_cap + 1 + Real.logb 2 ((N + 1 : ℕ) : ℝ) +
      (probMaskCountGt N m a + probMaskCountLt M m a) *
        ((N : ℝ) * Real.logb 2 (Fintype.card α : ℝ)) := by
    simp only [Fintype.sum_bool] at hstep1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbits hlog2_pos.le
  rw [← hmi_eq] at hmul
  have hrhs_eq :
      Real.log 2 *
        (HighDeletionLimit.mutInfo μ X_M Y_cap + 1 + Real.logb 2 ((N + 1 : ℕ) : ℝ) +
          (probMaskCountGt N m a + probMaskCountLt M m a) *
            ((N : ℝ) * Real.logb 2 (Fintype.card α : ℝ))) =
      truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) +
      (probMaskCountGt N m a + probMaskCountLt M m a) *
        ((N : ℝ) * Real.log (Fintype.card α : ℝ)) +
      Real.log 2 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have h1 : Real.log 2 * Real.logb 2 ((N + 1 : ℕ) : ℝ) = Real.log ((N + 1 : ℕ) : ℝ) := by
      unfold Real.logb; field_simp
    have h2 : Real.log 2 * Real.logb 2 (Fintype.card α : ℝ) = Real.log (Fintype.card α : ℝ) := by
      unfold Real.logb; field_simp
    calc Real.log 2 *
          (HighDeletionLimit.mutInfo μ X_M Y_cap + 1 + Real.logb 2 ((N + 1 : ℕ) : ℝ) +
            (probMaskCountGt N m a + probMaskCountLt M m a) *
              ((N : ℝ) * Real.logb 2 (Fintype.card α : ℝ)))
        = Real.log 2 * HighDeletionLimit.mutInfo μ X_M Y_cap +
          Real.log 2 + Real.log 2 * Real.logb 2 ((N + 1 : ℕ) : ℝ) +
          (probMaskCountGt N m a + probMaskCountLt M m a) *
            ((N : ℝ) * (Real.log 2 * Real.logb 2 (Fintype.card α : ℝ))) := by ring
      _ = truncMaskMass M m a * KL_nats (jointLaw PX W (truncMaskCond M m a)) (prodLaw PX W) +
          (probMaskCountGt N m a + probMaskCountLt M m a) *
            ((N : ℝ) * Real.log (Fintype.card α : ℝ)) +
          Real.log 2 + Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [hcap_eq, h1, h2]; ring
  linarith

end ShannonInvestigations.CubicDeletionRate
