import ShannonInvestigations.HighDeletion.FiniteInfo
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof of SI-06a (Subadditivity & Fekete Limit) and SI-06b (Rahmati–Duman Monotonicity & κ)

Establishes:
- Exact correspondence between `mutualInfo n p P` and `FiniteInfo.mutInfo` on `(Fin n → Bool)²`,
- Bounds `0 ≤ mutualInfo n p P ≤ n * p` and `0 ≤ blockCap n p ≤ n * p`,
- Subadditivity `blockCap (n₁ + n₂) p ≤ blockCap n₁ p + blockCap n₂ p` and Fekete convergence
  `blockCap n p / n → bdcCapacity p` (`SI-06a`),
- Channel cascade `s = (s / p) * p`, Rahmati–Duman monotonicity `bdcCapacity s / s ≤ bdcCapacity p / p`,
  and convergence `bdcCapacity p / p → highDeletionKappa` as `p → 0⁺` (`SI-06b`).
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators
open Filter Set

/-! ### Part 1: Combinatorics of `wordsOfLen`, `wordsUpTo`, `maskWeight`, and `retain` -/

lemma mem_wordsOfLen {k : ℕ} {y : List Bool} :
    y ∈ wordsOfLen k ↔ y.length = k := by
  induction k generalizing y with
  | zero =>
    simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · simp [(ih.mp hw)]
      · simp [(ih.mp hw)]
    · intro hlen
      cases y with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · left; exact ⟨rest, ih.mpr hlen, rfl⟩
        · right; exact ⟨rest, ih.mpr hlen, rfl⟩

lemma card_wordsOfLen (k : ℕ) : (wordsOfLen k).card = 2 ^ k := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    unfold wordsOfLen
    have hdisj : Disjoint ((wordsOfLen k).image (false :: ·))
        ((wordsOfLen k).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨w2, _, h⟩
      simp at h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    ring

lemma mem_wordsUpTo {n : ℕ} {y : List Bool} :
    y ∈ wordsUpTo n ↔ y.length ≤ n := by
  simp only [wordsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen]
  constructor
  · rintro ⟨k, hk, hlen⟩; omega
  · intro hlen; exact ⟨y.length, by omega, rfl⟩

/-- Hamming weight (number of surviving positions) of a retention mask `m`. -/
def maskCount {n : ℕ} (m : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => m i = true).card

lemma length_retain_eq_maskCount {n : ℕ} (x m : Fin n → Bool) :
    (retain x m).length = maskCount m := by
  unfold retain maskCount
  rw [List.length_map]
  have hnd : ((List.finRange n).filter (fun i => m i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

lemma length_retain_le {n : ℕ} (x m : Fin n → Bool) :
    (retain x m).length ≤ n := by
  rw [length_retain_eq_maskCount]
  calc maskCount m ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma retain_mem_wordsUpTo {n : ℕ} (x m : Fin n → Bool) :
    retain x m ∈ wordsUpTo n :=
  mem_wordsUpTo.mpr (length_retain_le x m)

lemma retain_mem_wordsOfLen {n : ℕ} (x m : Fin n → Bool) :
    retain x m ∈ wordsOfLen (maskCount m) :=
  mem_wordsOfLen.mpr (length_retain_eq_maskCount x m)

lemma maskWeight_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : Fin n → Bool) :
    0 ≤ maskWeight p m := by
  unfold maskWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases m i
  · simp; linarith [hp.2]
  · simp; exact hp.1

lemma sum_maskWeight (n : ℕ) (p : ℝ) :
    ∑ m : Fin n → Bool, maskWeight p m = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

lemma sum_maskWeight_indicator {n : ℕ} (p : ℝ) (i : Fin n) :
    ∑ m : Fin n → Bool, (if m i = true then maskWeight p m else 0) = p := by
  have hterm : ∀ m : Fin n → Bool,
      (if m i = true then maskWeight p m else 0) =
        ∏ j : Fin n, (if j = i then (if m j then p else 0) else (if m j then p else 1 - p)) := by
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
    if j = i then (if b then p else 0) else (if b then p else 1 - p))]
  have hfac : ∀ j : Fin n,
      (∑ b : Bool, if j = i then (if b then p else 0) else (if b then p else 1 - p)) =
        if j = i then p else 1 := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hfac]
  simp

lemma sum_maskWeight_maskCount (n : ℕ) (p : ℝ) :
    ∑ m : Fin n → Bool, maskWeight p m * (maskCount m : ℝ) = (n : ℝ) * p := by
  have hcnt : ∀ m : Fin n → Bool,
      maskWeight p m * (maskCount m : ℝ) =
        ∑ i : Fin n, if m i = true then maskWeight p m else 0 := by
    intro m
    unfold maskCount
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : m i = true <;> simp [h]
  simp_rw [hcnt]
  rw [Finset.sum_comm]
  simp_rw [sum_maskWeight_indicator]
  simp

lemma delKernel_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) (y : List Bool) : 0 ≤ delKernel n p x y :=
  Finset.sum_nonneg fun m _ => by
    split_ifs
    · exact maskWeight_nonneg hp m
    · exact le_rfl

lemma sum_delKernel_wordsUpTo (n : ℕ) (p : ℝ) (x : Fin n → Bool) :
    ∑ y ∈ wordsUpTo n, delKernel n p x y = 1 := by
  unfold delKernel
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin n → Bool,
      (∑ y ∈ wordsUpTo n, if retain x m = y then maskWeight p m else 0) = maskWeight p m := by
    intro m
    have : ∀ y ∈ wordsUpTo n, (if retain x m = y then maskWeight p m else 0) =
        if y = retain x m then maskWeight p m else 0 := fun y _ => by
      by_cases h : retain x m = y
      · subst h; simp
      · have h' : y ≠ retain x m := Ne.symm h; simp [h, h']
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (wordsUpTo n) (retain x m)]
    simp [retain_mem_wordsUpTo]
  simp_rw [hinner]
  exact sum_maskWeight n p

/-! ### Part 2: Finite-Space Representation of `mutualInfo` and Bounds `0 ≤ M_n(p) ≤ np` -/

/-- Support-aware cardinality upper bound on entropy. -/
lemma ent_le_logb_card_of_supp {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) (s : Finset α)
    (hs : ∀ ω, μ ω ≠ 0 → X ω ∈ s) :
    ent μ X ≤ Real.logb 2 (s.card : ℝ) := by
  have hzero : ∀ a, a ∉ s → law μ X a = 0 := by
    intro a ha
    unfold law
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hX : X ω = a
    · by_cases hμ0 : μ ω = 0
      · simp [hX, hμ0]
      · exact False.elim (ha (hX ▸ hs ω hμ0))
    · simp [hX]
  let u := Finset.univ.image X ∪ s
  have hent_eq : ent μ X = ∑ a ∈ s, hBit (law μ X a) := by
    rw [ent_eq_sum_of_subset μ X u
      (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ ω)))]
    symm
    exact Finset.sum_subset Finset.subset_union_right fun a _ ha => by rw [hzero a ha, hBit_zero]
  have hsum_eq : ∑ a ∈ s, law μ X a = 1 := by
    have hu : ∑ a ∈ u, law μ X a = 1 :=
      sum_law_eq_one_of_subset hμ X u
        (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ ω)))
    rw [← hu]
    exact Finset.sum_subset Finset.subset_union_right fun a _ ha => hzero a ha
  rw [hent_eq]
  exact sum_hBit_le_logb_card s (law μ X) (fun a _ => law_nonneg hμ X a) hsum_eq

/-- Joint distribution of `(X, M)` for input law `P` and independent `Bernoulli(p)` mask `M`. -/
def bdcJoint (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) :
    (Fin n → Bool) × (Fin n → Bool) → ℝ :=
  fun xm => P xm.1 * maskWeight p xm.2

lemma isDist_bdcJoint {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    IsDist (bdcJoint n p P) := by
  refine ⟨fun xm => mul_nonneg (hP.1 xm.1) (maskWeight_nonneg hp xm.2), ?_⟩
  unfold bdcJoint
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_maskWeight, mul_one]
  exact hP.2

lemma law_bdcJoint_X (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    law (bdcJoint n p P) Prod.fst x = P x := by
  unfold law bdcJoint
  rw [Fintype.sum_prod_type]
  have : ∀ x' : Fin n → Bool,
      (∑ m : Fin n → Bool, if x' = x then P x' * maskWeight p m else 0) =
        if x' = x then P x' else 0 := by
    intro x'
    by_cases h : x' = x
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
    · simp [h]
  simp_rw [this]
  simp

lemma law_bdcJoint_M (n : ℕ) (p : ℝ) {P : (Fin n → Bool) → ℝ} (hP : IsDist P)
    (m : Fin n → Bool) :
    law (bdcJoint n p P) Prod.snd m = maskWeight p m := by
  unfold law bdcJoint
  rw [Fintype.sum_prod_type_right]
  have : ∀ m' : Fin n → Bool,
      (∑ x : Fin n → Bool, if m' = m then P x * maskWeight p m' else 0) =
        if m' = m then maskWeight p m' else 0 := by
    intro m'
    by_cases h : m' = m
    · simp only [h, ↓reduceIte, ← Finset.sum_mul, hP.2, one_mul]
    · simp [h]
  simp_rw [this]
  simp

lemma law_bdcJoint_XM (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) (x m : Fin n → Bool) :
    law (bdcJoint n p P) (fun xm => (xm.1, xm.2)) (x, m) = P x * maskWeight p m := by
  unfold law bdcJoint
  have : ∀ xm : (Fin n → Bool) × (Fin n → Bool),
      (if (xm.1, xm.2) = (x, m) then P xm.1 * maskWeight p xm.2 else 0) =
        if xm = (x, m) then P x * maskWeight p m else 0 := by
    intro xm
    by_cases h : xm = (x, m)
    · subst h; simp
    · simp [h]
  simp_rw [this]
  simp

lemma law_bdcJoint_XY (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (y : List Bool) :
    law (bdcJoint n p P) (fun xm => (xm.1, retain xm.1 xm.2)) (x, y) =
      P x * delKernel n p x y := by
  unfold law bdcJoint delKernel
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have h1 : ∀ x' : Fin n → Bool,
      (∑ m : Fin n → Bool, if (x', retain x' m) = (x, y) then P x' * maskWeight p m else 0) =
        if x' = x then ∑ m : Fin n → Bool, P x' * (if retain x' m = y then maskWeight p m else 0)
        else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    · simp only [hx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
  simp_rw [h1]
  simp

lemma law_bdcJoint_Y (n : ℕ) (p : ℝ) (P : (Fin n → Bool) → ℝ) (y : List Bool) :
    law (bdcJoint n p P) (fun xm => retain xm.1 xm.2) y = outputMarginal n p P y := by
  unfold outputMarginal
  rw [← law_pair_sum_left (bdcJoint n p P) Prod.fst (fun xm => retain xm.1 xm.2)
    Finset.univ (fun _ => Finset.mem_univ _) y]
  refine Finset.sum_congr rfl fun x _ => law_bdcJoint_XY n p P x y

/-- Exact identity between `mutualInfo n p P` and `FiniteInfo.mutInfo` on `(X, M)`. -/
lemma mutualInfo_eq_mutInfo {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    mutualInfo n p P = mutInfo (bdcJoint n p P) Prod.fst (fun xm => retain xm.1 xm.2) := by
  have hμ := isDist_bdcJoint hp hP
  rw [mutInfo_eq_ent_sub_condEnt,
    ent_eq_sum_of_subset (bdcJoint n p P) (fun xm => retain xm.1 xm.2) (wordsUpTo n)
      (fun xm => retain_mem_wordsUpTo xm.1 xm.2),
    condEnt_eq_sum_of_subset hμ (fun xm => retain xm.1 xm.2) Prod.fst Finset.univ
      (fun _ => Finset.mem_univ _)]
  unfold mutualInfo
  congr 1
  · refine Finset.sum_congr rfl fun y _ => by rw [law_bdcJoint_Y]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [law_bdcJoint_X]
    rcases eq_or_lt_of_le (hP.1 x) with hx0 | hx_pos
    · rw [← hx0, zero_mul, zero_mul]
    · congr 1
      rw [ent_eq_sum_of_subset (condDist (bdcJoint n p P) Prod.fst x)
        (fun xm => retain xm.1 xm.2) (wordsUpTo n) (fun xm => retain_mem_wordsUpTo xm.1 xm.2)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [law_condDist, law_bdcJoint_XY, law_bdcJoint_X, mul_div_cancel_left₀ _ hx_pos.ne']

lemma mutualInfo_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    0 ≤ mutualInfo n p P := by
  rw [mutualInfo_eq_mutInfo hp hP]
  exact mutInfo_nonneg (isDist_bdcJoint hp hP) _ _

lemma mutualInfo_le_mul {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    mutualInfo n p P ≤ (n : ℝ) * p := by
  have hμ := isDist_bdcJoint hp hP
  rw [mutualInfo_eq_mutInfo hp hP]
  let μ := bdcJoint n p P
  let X : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) := Prod.fst
  let M : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) := Prod.snd
  let Y : (Fin n → Bool) × (Fin n → Bool) → List Bool := fun xm => retain xm.1 xm.2
  have h1 : mutInfo μ X Y ≤ mutInfo μ X (fun xm => (Y xm, M xm)) :=
    mutInfo_comp_right_le hμ X (fun xm => (Y xm, M xm)) Prod.fst
  have hind : ∀ x m, law μ (fun xm => (X xm, M xm)) (x, m) = law μ X x * law μ M m := by
    intro x m
    rw [law_bdcJoint_XM, law_bdcJoint_X, law_bdcJoint_M n p hP]
  have h2 := mutInfo_pair_right_of_indep hμ X Y M Finset.univ (fun _ => Finset.mem_univ _) hind
  have h3 : (∑ m : Fin n → Bool, law μ M m * mutInfo (condDist μ M m) X Y) ≤
      ∑ m : Fin n → Bool, maskWeight p m * (maskCount m : ℝ) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [law_bdcJoint_M n p hP]
    rcases eq_or_lt_of_le (maskWeight_nonneg hp m) with hm0 | hm_pos
    · rw [← hm0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
      have hm_law : 0 < law μ M m := by rwa [law_bdcJoint_M n p hP]
      have hν : IsDist (condDist μ M m) := isDist_condDist hμ M hm_law
      rw [mutInfo_eq_ent_sub_condEnt]
      have hcond_nonneg : 0 ≤ condEnt (condDist μ M m) Y X := condEnt_nonneg hν Y X
      have hent_le : ent (condDist μ M m) Y ≤ (maskCount m : ℝ) := by
        have hsupp : ∀ xm, condDist μ M m xm ≠ 0 → Y xm ∈ wordsOfLen (maskCount m) := by
          intro xm hne
          have hxm : xm.2 = m := by
            by_contra h
            apply hne
            simp [condDist, M, h]
          simp only [Y, hxm]
          exact retain_mem_wordsOfLen xm.1 m
        have hcard := ent_le_logb_card_of_supp hν Y (wordsOfLen (maskCount m)) hsupp
        rw [card_wordsOfLen, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hcard
        exact hcard
      linarith
  calc mutInfo μ X Y ≤ mutInfo μ X (fun xm => (Y xm, M xm)) := h1
    _ = ∑ m : Fin n → Bool, law μ M m * mutInfo (condDist μ M m) X Y := h2
    _ ≤ ∑ m : Fin n → Bool, maskWeight p m * (maskCount m : ℝ) := h3
    _ = (n : ℝ) * p := sum_maskWeight_maskCount n p

/-- Deterministic point-mass distribution on `Fin n → Bool`. -/
def pointDist (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun x => if x = (fun _ => false) then 1 else 0

lemma isDist_pointDist (n : ℕ) : IsDist (pointDist n) := by
  refine ⟨fun x => by unfold pointDist; split_ifs <;> norm_num, ?_⟩
  simp [pointDist]

lemma blockCap_set_nonempty (n : ℕ) (p : ℝ) :
    { r : ℝ | ∃ P : (Fin n → Bool) → ℝ, IsDist P ∧ r = mutualInfo n p P }.Nonempty :=
  ⟨mutualInfo n p (pointDist n), pointDist n, isDist_pointDist n, rfl⟩

lemma blockCap_set_bddAbove {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove { r : ℝ | ∃ P : (Fin n → Bool) → ℝ, IsDist P ∧ r = mutualInfo n p P } := by
  refine ⟨(n : ℝ) * p, ?_⟩
  rintro r ⟨P, hP, rfl⟩
  exact mutualInfo_le_mul hp hP

lemma mutualInfo_le_blockCap {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    mutualInfo n p P ≤ blockCap n p :=
  le_csSup (blockCap_set_bddAbove hp) ⟨P, hP, rfl⟩

lemma blockCap_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ blockCap n p :=
  le_trans (mutualInfo_nonneg hp (isDist_pointDist n))
    (mutualInfo_le_blockCap hp (isDist_pointDist n))

lemma blockCap_le_mul {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    blockCap n p ≤ (n : ℝ) * p := by
  refine csSup_le (blockCap_set_nonempty n p) ?_
  rintro r ⟨P, hP, rfl⟩
  exact mutualInfo_le_mul hp hP

lemma blockCap_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    blockCap 0 p = 0 :=
  le_antisymm (by simpa using blockCap_le_mul (n := 0) hp) (blockCap_nonneg hp)

/-! ### Part 3: Subadditivity of `blockCap` and Fekete Convergence (`SI-06a`) -/

/-- Left prefix of length `n₁` of a concatenated word of length `n₁ + n₂`. -/
def leftPart {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → Bool) : Fin n₁ → Bool :=
  fun i => v (Fin.castAdd n₂ i)

/-- Right suffix of length `n₂` of a concatenated word of length `n₁ + n₂`. -/
def rightPart {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → Bool) : Fin n₂ → Bool :=
  fun j => v (Fin.natAdd n₁ j)

/-- Equivalence splitting `Fin (n₁ + n₂) → Bool` into left and right halves. -/
def splitWordEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) where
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

lemma maskWeight_split {n₁ n₂ : ℕ} (p : ℝ) (m : Fin (n₁ + n₂) → Bool) :
    maskWeight p m = maskWeight p (leftPart m) * maskWeight p (rightPart m) := by
  unfold maskWeight leftPart rightPart
  exact Fin.prod_univ_add (fun i => if m i then p else 1 - p)

lemma finRange_add (n₁ n₂ : ℕ) :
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

lemma retain_split {n₁ n₂ : ℕ} (x m : Fin (n₁ + n₂) → Bool) :
    retain x m = retain (leftPart x) (leftPart m) ++ retain (rightPart x) (rightPart m) := by
  unfold retain leftPart rightPart
  rw [finRange_add, List.filter_append, List.map_append,
    List.filter_map, List.filter_map, List.map_map, List.map_map]
  rfl

lemma delKernel_split {n₁ n₂ : ℕ} (p : ℝ) (x : Fin (n₁ + n₂) → Bool) (y₁ y₂ : List Bool) :
    (∑ m : Fin (n₁ + n₂) → Bool,
        if retain (leftPart x) (leftPart m) = y₁ ∧ retain (rightPart x) (rightPart m) = y₂
        then maskWeight p m else 0) =
      delKernel n₁ p (leftPart x) y₁ * delKernel n₂ p (rightPart x) y₂ := by
  rw [← Equiv.sum_comp (splitWordEquiv n₁ n₂).symm]
  rw [Fintype.sum_prod_type]
  unfold delKernel
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  have hl : leftPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₁ :=
    congrArg Prod.fst ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
  have hr : rightPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₂ :=
    congrArg Prod.snd ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
  rw [maskWeight_split, hl, hr]
  by_cases h1 : retain (leftPart x) m₁ = y₁ <;> by_cases h2 : retain (rightPart x) m₂ = y₂ <;>
    simp [h1, h2]

lemma isDist_law {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsDist μ) (X : Ω → α) :
    IsDist (law μ X) :=
  ⟨fun a => law_nonneg hμ X a,
   sum_law_eq_one_of_subset hμ X Finset.univ (fun _ => Finset.mem_univ _)⟩

lemma mutualInfo_add_le {n₁ n₂ : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin (n₁ + n₂) → Bool) → ℝ} (hP : IsDist P) :
    mutualInfo (n₁ + n₂) p P ≤ blockCap n₁ p + blockCap n₂ p := by
  have hμ := isDist_bdcJoint hp hP
  rw [mutualInfo_eq_mutInfo hp hP]
  let μ := bdcJoint (n₁ + n₂) p P
  let X : (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool) → (Fin (n₁ + n₂) → Bool) := Prod.fst
  let Y₁ : (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool) → List Bool :=
    fun xm => retain (leftPart xm.1) (leftPart xm.2)
  let Y₂ : (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool) → List Bool :=
    fun xm => retain (rightPart xm.1) (rightPart xm.2)
  let P₁ : (Fin n₁ → Bool) → ℝ := law μ (fun xm => leftPart xm.1)
  let P₂ : (Fin n₂ → Bool) → ℝ := law μ (fun xm => rightPart xm.1)
  have hP₁ : IsDist P₁ := isDist_law hμ _
  have hP₂ : IsDist P₂ := isDist_law hμ _
  -- Step 1: Y = Y₁ ++ Y₂, so I(X; Y) ≤ I(X; (Y₁, Y₂)) = H(Y₁, Y₂) - H(Y₁, Y₂ | X)
  have hY_eq : (fun xm => retain xm.1 xm.2) = (fun xm => (Y₁ xm, Y₂ xm).1 ++ (Y₁ xm, Y₂ xm).2) := by
    funext xm; exact retain_split xm.1 xm.2
  have hdpi : mutInfo μ X (fun xm => retain xm.1 xm.2) ≤ mutInfo μ X (fun xm => (Y₁ xm, Y₂ xm)) := by
    rw [hY_eq]
    exact mutInfo_comp_right_le hμ X (fun xm => (Y₁ xm, Y₂ xm)) (fun q => q.1 ++ q.2)
  -- Step 2: H(Y₁, Y₂) ≤ H(Y₁) + H(Y₂)
  have hsub_ent : ent μ (fun xm => (Y₁ xm, Y₂ xm)) ≤ ent μ Y₁ + ent μ Y₂ :=
    ent_pair_le_add hμ Y₁ Y₂
  -- Step 3: H(Y₁, Y₂ | X) = H(Y₁ | X₁) + H(Y₂ | X₂) by conditional independence of M₁, M₂ given X
  have hcond_split : condEnt μ (fun xm => (Y₁ xm, Y₂ xm)) X =
      (∑ x₁ : Fin n₁ → Bool, P₁ x₁ * ∑ y₁ ∈ wordsUpTo n₁, hBit (delKernel n₁ p x₁ y₁)) +
      (∑ x₂ : Fin n₂ → Bool, P₂ x₂ * ∑ y₂ ∈ wordsUpTo n₂, hBit (delKernel n₂ p x₂ y₂)) := by
    rw [condEnt_eq_sum_of_subset hμ _ X Finset.univ (fun _ => Finset.mem_univ _)]
    have hfiber : ∀ x : Fin (n₁ + n₂) → Bool,
        law μ X x * ent (condDist μ X x) (fun xm => (Y₁ xm, Y₂ xm)) =
          P x * (∑ y₁ ∈ wordsUpTo n₁, hBit (delKernel n₁ p (leftPart x) y₁)) +
          P x * (∑ y₂ ∈ wordsUpTo n₂, hBit (delKernel n₂ p (rightPart x) y₂)) := by
      intro x
      rw [law_bdcJoint_X]
      rcases eq_or_lt_of_le (hP.1 x) with hx0 | hx_pos
      · rw [← hx0]; ring
      · have hν : IsDist (condDist μ X x) :=
          isDist_condDist hμ X (by rwa [law_bdcJoint_X])
        -- Compute joint law of (Y₁, Y₂) under condDist μ X x
        have hlaw_pair : ∀ y₁ y₂,
            law (condDist μ X x) (fun xm => (Y₁ xm, Y₂ xm)) (y₁, y₂) =
              delKernel n₁ p (leftPart x) y₁ * delKernel n₂ p (rightPart x) y₂ := by
          intro y₁ y₂
          rw [law_condDist, law_bdcJoint_X]
          have hnum : law μ (fun xm => (X xm, (Y₁ xm, Y₂ xm))) (x, (y₁, y₂)) =
              P x * (delKernel n₁ p (leftPart x) y₁ * delKernel n₂ p (rightPart x) y₂) := by
            rw [← delKernel_split]
            unfold law μ bdcJoint X Y₁ Y₂
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            have h1 : ∀ x' : Fin (n₁ + n₂) → Bool,
                (∑ m : Fin (n₁ + n₂) → Bool,
                  if (x', (retain (leftPart x') (leftPart m), retain (rightPart x') (rightPart m))) =
                     (x, (y₁, y₂))
                  then P x' * maskWeight p m else 0) =
                if x' = x then
                  ∑ m : Fin (n₁ + n₂) → Bool,
                    P x' * (if retain (leftPart x') (leftPart m) = y₁ ∧
                               retain (rightPart x') (rightPart m) = y₂
                            then maskWeight p m else 0)
                else 0 := by
              intro x'
              by_cases hxx : x' = x
              · subst hxx
                simp only [↓reduceIte, Prod.mk.injEq, true_and]
                refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
              · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
            simp_rw [h1]
            simp
          rw [hnum, mul_div_cancel_left₀ _ hx_pos.ne']
        have hlaw_Y₁ : ∀ y₁, law (condDist μ X x) Y₁ y₁ = delKernel n₁ p (leftPart x) y₁ := by
          intro y₁
          rw [← law_pair_sum_right (condDist μ X x) Y₁ Y₂ (wordsUpTo n₂)
            (fun xm => retain_mem_wordsUpTo (rightPart xm.1) (rightPart xm.2)) y₁]
          simp_rw [hlaw_pair, ← Finset.mul_sum, sum_delKernel_wordsUpTo, mul_one]
        have hlaw_Y₂ : ∀ y₂, law (condDist μ X x) Y₂ y₂ = delKernel n₂ p (rightPart x) y₂ := by
          intro y₂
          rw [← law_pair_sum_left (condDist μ X x) Y₁ Y₂ (wordsUpTo n₁)
            (fun xm => retain_mem_wordsUpTo (leftPart xm.1) (leftPart xm.2)) y₂]
          simp_rw [hlaw_pair, ← Finset.sum_mul, sum_delKernel_wordsUpTo, one_mul]
        have hind_Y : ∀ y₁ y₂,
            law (condDist μ X x) (fun xm => (Y₁ xm, Y₂ xm)) (y₁, y₂) =
              law (condDist μ X x) Y₁ y₁ * law (condDist μ X x) Y₂ y₂ := fun y₁ y₂ => by
          rw [hlaw_pair, hlaw_Y₁, hlaw_Y₂]
        rw [ent_pair_of_indep hν Y₁ Y₂ hind_Y,
          ent_eq_sum_of_subset _ Y₁ (wordsUpTo n₁)
            (fun xm => retain_mem_wordsUpTo (leftPart xm.1) (leftPart xm.2)),
          ent_eq_sum_of_subset _ Y₂ (wordsUpTo n₂)
            (fun xm => retain_mem_wordsUpTo (rightPart xm.1) (rightPart xm.2))]
        simp_rw [hlaw_Y₁, hlaw_Y₂]
        ring
    rw [Finset.sum_congr rfl fun x _ => hfiber x]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- Group P x by leftPart x = x₁
      have hP₁_eq : ∀ x₁, P₁ x₁ = ∑ x : Fin (n₁ + n₂) → Bool, if leftPart x = x₁ then P x else 0 := by
        intro x₁
        unfold P₁ law μ bdcJoint
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : leftPart x = x₁
        · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
        · simp [h]
      have hsum1 := sum_law_mul P leftPart Finset.univ (fun _ => Finset.mem_univ _)
        (fun x₁ => ∑ y₁ ∈ wordsUpTo n₁, hBit (delKernel n₁ p x₁ y₁))
      have hl : ∀ x₁, law P leftPart x₁ = P₁ x₁ := fun x₁ => (hP₁_eq x₁).symm
      simp_rw [hl] at hsum1
      exact hsum1.symm
    · have hP₂_eq : ∀ x₂, P₂ x₂ = ∑ x : Fin (n₁ + n₂) → Bool, if rightPart x = x₂ then P x else 0 := by
        intro x₂
        unfold P₂ law μ bdcJoint
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : rightPart x = x₂
        · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
        · simp [h]
      have hsum2 := sum_law_mul P rightPart Finset.univ (fun _ => Finset.mem_univ _)
        (fun x₂ => ∑ y₂ ∈ wordsUpTo n₂, hBit (delKernel n₂ p x₂ y₂))
      have hl : ∀ x₂, law P rightPart x₂ = P₂ x₂ := fun x₂ => (hP₂_eq x₂).symm
      simp_rw [hl] at hsum2
      exact hsum2.symm
  -- Step 4: Identify ent μ Y₁ with output entropy of (n₁, p, P₁), and likewise Y₂
  have hlaw_Y₁_marg : ∀ y₁, law μ Y₁ y₁ = outputMarginal n₁ p P₁ y₁ := by
    intro y₁
    unfold outputMarginal
    have hP₁_eq : ∀ x₁, P₁ x₁ = ∑ x : Fin (n₁ + n₂) → Bool, if leftPart x = x₁ then P x else 0 := by
      intro x₁
      unfold P₁ law μ bdcJoint
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : leftPart x = x₁
      · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
      · simp [h]
    have hsum1 := sum_law_mul P leftPart Finset.univ (fun _ => Finset.mem_univ _)
      (fun x₁ => delKernel n₁ p x₁ y₁)
    have hl : ∀ x₁, law P leftPart x₁ = P₁ x₁ := fun x₁ => (hP₁_eq x₁).symm
    simp_rw [hl] at hsum1
    rw [hsum1]
    unfold law μ bdcJoint Y₁
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : (∑ m : Fin (n₁ + n₂) → Bool,
        if retain (leftPart x) (leftPart m) = y₁ then P x * maskWeight p m else 0) =
        P x * (∑ m : Fin (n₁ + n₂) → Bool,
          if retain (leftPart x) (leftPart m) = y₁ then maskWeight p m else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hinner]
    congr 1
    rw [← Equiv.sum_comp (splitWordEquiv n₁ n₂).symm, Fintype.sum_prod_type]
    unfold delKernel
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    have hterm : ∀ m₂ : Fin n₂ → Bool,
        (if retain (leftPart x) (leftPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂))) = y₁
         then maskWeight p ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) else 0) =
        (if retain (leftPart x) m₁ = y₁ then maskWeight p m₁ else 0) * maskWeight p m₂ := by
      intro m₂
      have hl' : leftPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₁ :=
        congrArg Prod.fst ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
      have hr' : rightPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₂ :=
        congrArg Prod.snd ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
      rw [maskWeight_split, hl', hr']
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, sum_maskWeight, mul_one]
  have hlaw_Y₂_marg : ∀ y₂, law μ Y₂ y₂ = outputMarginal n₂ p P₂ y₂ := by
    intro y₂
    unfold outputMarginal
    have hP₂_eq : ∀ x₂, P₂ x₂ = ∑ x : Fin (n₁ + n₂) → Bool, if rightPart x = x₂ then P x else 0 := by
      intro x₂
      unfold P₂ law μ bdcJoint
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : rightPart x = x₂
      · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
      · simp [h]
    have hsum2 := sum_law_mul P rightPart Finset.univ (fun _ => Finset.mem_univ _)
      (fun x₂ => delKernel n₂ p x₂ y₂)
    have hl : ∀ x₂, law P rightPart x₂ = P₂ x₂ := fun x₂ => (hP₂_eq x₂).symm
    simp_rw [hl] at hsum2
    rw [hsum2]
    unfold law μ bdcJoint Y₂
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : (∑ m : Fin (n₁ + n₂) → Bool,
        if retain (rightPart x) (rightPart m) = y₂ then P x * maskWeight p m else 0) =
        P x * (∑ m : Fin (n₁ + n₂) → Bool,
          if retain (rightPart x) (rightPart m) = y₂ then maskWeight p m else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hinner]
    congr 1
    rw [← Equiv.sum_comp (splitWordEquiv n₁ n₂).symm, Fintype.sum_prod_type_right]
    unfold delKernel
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    have hterm : ∀ m₁ : Fin n₁ → Bool,
        (if retain (rightPart x) (rightPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂))) = y₂
         then maskWeight p ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) else 0) =
        maskWeight p m₁ * (if retain (rightPart x) m₂ = y₂ then maskWeight p m₂ else 0) := by
      intro m₁
      have hl' : leftPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₁ :=
        congrArg Prod.fst ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
      have hr' : rightPart ((splitWordEquiv n₁ n₂).symm (m₁, m₂)) = m₂ :=
        congrArg Prod.snd ((splitWordEquiv n₁ n₂).right_inv (m₁, m₂))
      rw [maskWeight_split, hl', hr']
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_mul, sum_maskWeight, one_mul]
  have hent_Y₁ : ent μ Y₁ = ∑ y₁ ∈ wordsUpTo n₁, hBit (outputMarginal n₁ p P₁ y₁) := by
    rw [ent_eq_sum_of_subset _ Y₁ (wordsUpTo n₁)
      (fun xm => retain_mem_wordsUpTo (leftPart xm.1) (leftPart xm.2))]
    exact Finset.sum_congr rfl fun y₁ _ => by rw [hlaw_Y₁_marg]
  have hent_Y₂ : ent μ Y₂ = ∑ y₂ ∈ wordsUpTo n₂, hBit (outputMarginal n₂ p P₂ y₂) := by
    rw [ent_eq_sum_of_subset _ Y₂ (wordsUpTo n₂)
      (fun xm => retain_mem_wordsUpTo (rightPart xm.1) (rightPart xm.2))]
    exact Finset.sum_congr rfl fun y₂ _ => by rw [hlaw_Y₂_marg]
  -- Combine everything
  have hmi1 : mutualInfo n₁ p P₁ ≤ blockCap n₁ p := mutualInfo_le_blockCap hp hP₁
  have hmi2 : mutualInfo n₂ p P₂ ≤ blockCap n₂ p := mutualInfo_le_blockCap hp hP₂
  rw [mutInfo_eq_ent_sub_condEnt μ X (fun xm => (Y₁ xm, Y₂ xm))] at hdpi
  unfold mutualInfo at hmi1 hmi2
  linarith

lemma blockCap_subadditive {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Subadditive (fun n => blockCap n p) := by
  intro n₁ n₂
  refine csSup_le (blockCap_set_nonempty (n₁ + n₂) p) ?_
  rintro r ⟨P, hP, rfl⟩
  exact mutualInfo_add_le hp hP

lemma bdcCapacity_bddBelow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range fun n : ℕ => blockCap n p / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (blockCap_nonneg hp) (Nat.cast_nonneg n)

lemma bdcCapacity_le_div {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    bdcCapacity p ≤ blockCap n p / (n : ℝ) :=
  csInf_le ((bdcCapacity_bddBelow hp).mono (Set.image_subset_range _ _)) ⟨n, hn, rfl⟩

lemma bdcCapacity_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bdcCapacity p := by
  refine le_csInf ⟨blockCap 1 p / (1 : ℕ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (blockCap_nonneg hp) (Nat.cast_nonneg n)

lemma bdcCapacity_le_self {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bdcCapacity p ≤ p := by
  calc bdcCapacity p ≤ blockCap 1 p / (1 : ℕ) := bdcCapacity_le_div hp le_rfl
    _ ≤ ((1 : ℕ) : ℝ) * p / (1 : ℕ) :=
      div_le_div_of_nonneg_right (blockCap_le_mul hp) (by positivity)
    _ = p := by norm_num

lemma tendsto_blockCap_div {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => blockCap n p / (n : ℝ)) atTop (nhds (bdcCapacity p)) := by
  have hsub := blockCap_subadditive hp
  have hbdd := bdcCapacity_bddBelow hp
  have ht := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = bdcCapacity p := by
    apply le_antisymm
    · refine le_csInf ⟨blockCap 1 p / (1 : ℕ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hsub.lim_le_div hbdd (by have := Set.mem_Ici.mp hn; omega)
    · exact ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun n hn => bdcCapacity_le_div hp hn⟩)
  rwa [hlim_eq] at ht

/-- Complete proof of `SI-06a`. -/
theorem bdc_capacity_limit_proof : BdcCapacityLimitProp := by
  intro p hp
  exact ⟨blockCap_subadditive hp, tendsto_blockCap_div hp,
    bdcCapacity_nonneg hp, bdcCapacity_le_self hp⟩

/-! ### Part 4: Channel Cascade, Rahmati–Duman Monotonicity, and Existence of `κ` (`SI-06b`) -/

/-- Strictly increasing enumeration of the `1`-positions of a mask `m₁ : Fin n → Bool`. -/
def maskEmb {n : ℕ} (m₁ : Fin n → Bool) : Fin (maskCount m₁) ↪o Fin n :=
  (Finset.univ.filter fun i : Fin n => m₁ i = true).orderEmbOfFin rfl

lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => False.elim (by simpa using (h b).mpr (by simp))
  | a :: _, [], _, _, h => False.elim (by simpa using (h a).mp (by simp))
  | a :: t₁, b :: t₂, h1, h2, h => by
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
    refine list_eq_of_pairwise_lt_of_mem_iff h1.2 h2.2 fun x => ?_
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

lemma maskEmb_mem {n : ℕ} (m₁ : Fin n → Bool) (j : Fin (maskCount m₁)) :
    m₁ (maskEmb m₁ j) = true :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun i : Fin n => m₁ i = true) rfl j)).2

lemma filter_finRange_eq_map_maskEmb {n : ℕ} (m₁ : Fin n → Bool) :
    (List.finRange n).filter (fun i => m₁ i) =
      (List.finRange (maskCount m₁)).map (maskEmb m₁) := by
  have h1 : ((List.finRange n).filter (fun i => m₁ i)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have h2 : (((List.finRange (maskCount m₁)).map (maskEmb m₁))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange (maskCount m₁)).imp fun h => (maskEmb m₁).strictMono h
  have hmem : ∀ i : Fin n,
      i ∈ (List.finRange n).filter (fun i => m₁ i) ↔
        i ∈ (List.finRange (maskCount m₁)).map (maskEmb m₁) := by
    intro i
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map]
    constructor
    · intro hi
      have hmemS : i ∈ Finset.univ.filter (fun i : Fin n => m₁ i = true) := by simpa using hi
      have hrange : Set.range (maskEmb m₁) =
          ↑(Finset.univ.filter fun i : Fin n => m₁ i = true) :=
        Finset.range_orderEmbOfFin _ rfl
      have : i ∈ Set.range (maskEmb m₁) := by rw [hrange]; exact hmemS
      rcases this with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact maskEmb_mem m₁ j
  exact list_eq_of_pairwise_lt_of_mem_iff h1 h2 hmem

lemma retain_and_mask {n : ℕ} (x m₁ m₂ : Fin n → Bool) :
    retain x (fun i => m₁ i && m₂ i) =
      retain (fun j => x (maskEmb m₁ j)) (fun j => m₂ (maskEmb m₁ j)) := by
  unfold retain
  have hfilt : (List.finRange n).filter (fun i => m₁ i && m₂ i) =
      ((List.finRange n).filter (fun i => m₁ i)).filter (fun i => m₂ i) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => by rw [Bool.and_comm]
  rw [hfilt, filter_finRange_eq_map_maskEmb, List.filter_map, List.map_map]
  rfl

lemma sum_maskWeight_restrict {n : ℕ} (p : ℝ) (m₁ : Fin n → Bool)
    (m' : Fin (maskCount m₁) → Bool) :
    (∑ m₂ : Fin n → Bool,
        if (fun j => m₂ (maskEmb m₁ j)) = m' then maskWeight p m₂ else 0) =
      maskWeight p m' := by
  let f : Fin n → Bool → ℝ := fun i b =>
    if h : ∃ j : Fin (maskCount m₁), maskEmb m₁ j = i then
      if b = m' (Classical.choose h) then (if b then p else 1 - p) else 0
    else
      (if b then p else 1 - p)
  have hterm : ∀ m₂ : Fin n → Bool,
      (if (fun j => m₂ (maskEmb m₁ j)) = m' then maskWeight p m₂ else 0) =
        ∏ i : Fin n, f i (m₂ i) := by
    intro m₂
    by_cases heq : (fun j => m₂ (maskEmb m₁ j)) = m'
    · simp only [heq, ↓reduceIte, maskWeight, f]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h1 : ∃ j : Fin (maskCount m₁), maskEmb m₁ j = i
      · simp only [h1, ↓reduceDIte]
        have hspec := Classical.choose_spec h1
        have hval : m₂ i = m' (Classical.choose h1) := by
          have := congrFun heq (Classical.choose h1)
          rwa [hspec] at this
        simp [hval]
      · simp [h1]
    · simp only [heq, ↓reduceIte]
      have hex : ∃ j, m₂ (maskEmb m₁ j) ≠ m' j := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      rcases hex with ⟨j, hj⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (maskEmb m₁ j)) ?_
      have h1 : ∃ j', maskEmb m₁ j' = maskEmb m₁ j := ⟨j, rfl⟩
      simp only [f, h1, ↓reduceDIte]
      have hch : Classical.choose h1 = j := (maskEmb m₁).injective (Classical.choose_spec h1)
      rw [hch]
      simp [hj]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, f i b) =
      if h : ∃ j : Fin (maskCount m₁), maskEmb m₁ j = i then
        (if m' (Classical.choose h) then p else 1 - p)
      else 1 := by
    intro i
    simp only [f]
    by_cases h : ∃ j : Fin (maskCount m₁), maskEmb m₁ j = i
    · simp only [h, ↓reduceDIte]
      cases hm : m' (Classical.choose h) <;> simp
    · simp [h]
  simp_rw [hfac]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (maskEmb m₁)))]
  · rw [Finset.prod_image (fun a _ b _ hab => (maskEmb m₁).injective hab)]
    unfold maskWeight
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : ∃ j', maskEmb m₁ j' = maskEmb m₁ j := ⟨j, rfl⟩
    simp only [h1, ↓reduceDIte]
    have hch : Classical.choose h1 = j := (maskEmb m₁).injective (Classical.choose_spec h1)
    rw [hch]
  · intro i _ hi
    have hnot : ¬ ∃ j, maskEmb m₁ j = i := by
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [hnot]

/-- Cascade identity: retaining with `q` then independently with `p` equals retaining with `q * p`. -/
lemma sum_maskWeight_cascade (n : ℕ) (q p : ℝ) (m : Fin n → Bool) :
    (∑ m₁ : Fin n → Bool, ∑ m₂ : Fin n → Bool,
        if (fun i => m₁ i && m₂ i) = m then maskWeight q m₁ * maskWeight p m₂ else 0) =
      maskWeight (q * p) m := by
  let g : Fin n → Bool × Bool → ℝ := fun i bb =>
    if (bb.1 && bb.2) = m i then (if bb.1 then q else 1 - q) * (if bb.2 then p else 1 - p) else 0
  have hterm : ∀ m₁ m₂ : Fin n → Bool,
      (if (fun i => m₁ i && m₂ i) = m then maskWeight q m₁ * maskWeight p m₂ else 0) =
        ∏ i : Fin n, g i (m₁ i, m₂ i) := by
    intro m₁ m₂
    by_cases h : (fun i => m₁ i && m₂ i) = m
    · simp only [h, ↓reduceIte, maskWeight, g, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by simp [← h]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i, (m₁ i && m₂ i) ≠ m i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type (f := fun mm : (Fin n → Bool) × (Fin n → Bool) =>
    ∏ i : Fin n, g i (mm.1 i, mm.2 i))]
  let eqv : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun mm i => (mm.1 i, mm.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hpi : (∑ mm : (Fin n → Bool) × (Fin n → Bool), ∏ i : Fin n, g i (mm.1 i, mm.2 i)) =
      ∑ f : Fin n → Bool × Bool, ∏ i : Fin n, g i (f i) :=
    (Equiv.sum_comp eqv.symm (fun mm => ∏ i : Fin n, g i (mm.1 i, mm.2 i))).symm
  rw [hpi, ← Fintype.prod_sum g]
  unfold maskWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  cases hm : m i
  · simp [g, hm]; ring
  · simp [g, hm]

/-- Finite-block Rahmati–Duman cascade bound:
for `0 < s ≤ p ≤ 1`, `blockCap n s ≤ ∑ m₁, maskWeight (s / p) m₁ * blockCap (maskCount m₁) p`. -/
lemma blockCap_cascade_le (n : ℕ) {s p : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hp1 : p ≤ 1) :
    blockCap n s ≤ ∑ m₁ : Fin n → Bool, maskWeight (s / p) m₁ * blockCap (maskCount m₁) p := by
  have hp_pos : 0 < p := lt_of_lt_of_le hs hsp
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp1⟩
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.le, le_trans hsp hp1⟩
  set q := s / p
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.le hp_pos.le, (div_le_one hp_pos).mpr hsp⟩
  have hqp : q * p = s := div_mul_cancel₀ s hp_pos.ne'
  refine csSup_le (blockCap_set_nonempty n s) ?_
  rintro r ⟨P, hP, rfl⟩
  -- Build the 3-component finite probability space Ω = (X, M₁, M₂)
  let Ω := (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)
  let μ : Ω → ℝ := fun ω => P ω.1 * maskWeight q ω.2.1 * maskWeight p ω.2.2
  have hμ : IsDist μ := by
    refine ⟨fun ω => mul_nonneg (mul_nonneg (hP.1 ω.1) (maskWeight_nonneg hq_mem ω.2.1))
      (maskWeight_nonneg hp_mem ω.2.2), ?_⟩
    simp only [μ]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, sum_maskWeight, mul_one]
    simp_rw [← Finset.mul_sum, sum_maskWeight, mul_one]
    exact hP.2
  let X : Ω → (Fin n → Bool) := fun ω => ω.1
  let M₁ : Ω → (Fin n → Bool) := fun ω => ω.2.1
  let Y : Ω → List Bool := fun ω => retain ω.1 (fun i => ω.2.1 i && ω.2.2 i)
  -- Step 1: (X, Y) has the exact same joint law as BDC(n, s, P)
  have hjoint_eq : ∀ x y,
      law (bdcJoint n s P) (fun xm => (xm.1, retain xm.1 xm.2)) (x, y) =
        law μ (fun ω => (X ω, Y ω)) (x, y) := by
    intro x y
    rw [law_bdcJoint_XY]
    unfold law μ X Y delKernel
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : Fin n → Bool,
        (∑ mm : (Fin n → Bool) × (Fin n → Bool),
          if (x', retain x' (fun i => mm.1 i && mm.2 i)) = (x, y)
          then P x' * maskWeight q mm.1 * maskWeight p mm.2 else 0) =
        if x' = x then
          P x' * ∑ m : Fin n → Bool, if retain x' m = y then maskWeight (q * p) m else 0
        else 0 := by
      intro x'
      by_cases hxx : x' = x
      · subst hxx
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hgroup : ∀ m : Fin n → Bool,
            P x' * (if retain x' m = y then maskWeight (q * p) m else 0) =
              ∑ m₁ : Fin n → Bool, ∑ m₂ : Fin n → Bool,
                if (fun i => m₁ i && m₂ i) = m then
                  (if retain x' (fun i => m₁ i && m₂ i) = y
                   then P x' * maskWeight q m₁ * maskWeight p m₂ else 0)
                else 0 := by
          intro m
          by_cases hret : retain x' m = y
          · simp only [hret, ↓reduceIte]
            rw [← sum_maskWeight_cascade n q p m, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            by_cases hm : (fun i => m₁ i && m₂ i) = m
            · simp only [hm, ↓reduceIte, hret]; ring
            · simp [hm]
          · simp only [hret, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
            by_cases hm : (fun i => m₁ i && m₂ i) = m
            · simp [hm, hret]
            · simp [hm]
        symm
        simp_rw [hgroup]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
    simp_rw [h1, hqp]
    simp
  have hmi_eq : mutualInfo n s P = mutInfo μ X Y := by
    rw [mutualInfo_eq_mutInfo hs_mem hP]
    exact mutInfo_eq_of_joint_law_eq _ _ _ _ _ _ hjoint_eq
  -- Step 2: Reveal M₁ to the decoder; X and M₁ are independent
  have hlaw_X : ∀ x, law μ X x = P x := by
    intro x
    unfold law μ X
    rw [Fintype.sum_prod_type]
    have : ∀ x' : Fin n → Bool,
        (∑ mm : (Fin n → Bool) × (Fin n → Bool),
          if x' = x then P x' * maskWeight q mm.1 * maskWeight p mm.2 else 0) =
        if x' = x then P x' else 0 := by
      intro x'
      by_cases h : x' = x
      · subst h
        simp only [↓reduceIte, Fintype.sum_prod_type, ← Finset.mul_sum, sum_maskWeight, mul_one]
      · simp [h]
    simp_rw [this]; simp
  have hlaw_M₁ : ∀ m₁, law μ M₁ m₁ = maskWeight q m₁ := by
    intro m₁
    unfold law μ M₁
    rw [Fintype.sum_prod_type]
    have : ∀ x : Fin n → Bool,
        (∑ mm : (Fin n → Bool) × (Fin n → Bool),
          if mm.1 = m₁ then P x * maskWeight q mm.1 * maskWeight p mm.2 else 0) =
        P x * maskWeight q m₁ := by
      intro x
      rw [Fintype.sum_prod_type]
      have h2 : ∀ m₁' : Fin n → Bool,
          (∑ m₂ : Fin n → Bool,
            if m₁' = m₁ then P x * maskWeight q m₁' * maskWeight p m₂ else 0) =
          if m₁' = m₁ then P x * maskWeight q m₁' else 0 := by
        intro m₁'
        by_cases h : m₁' = m₁
        · subst h; simp only [↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
        · simp [h]
      simp_rw [h2]; simp
    simp_rw [this, ← Finset.sum_mul, hP.2, one_mul]
  have hlaw_XM₁ : ∀ x m₁, law μ (fun ω => (X ω, M₁ ω)) (x, m₁) = P x * maskWeight q m₁ := by
    intro x m₁
    unfold law μ X M₁
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : Fin n → Bool,
        (∑ mm : (Fin n → Bool) × (Fin n → Bool),
          if (x', mm.1) = (x, m₁) then P x' * maskWeight q mm.1 * maskWeight p mm.2 else 0) =
        if x' = x then P x' * maskWeight q m₁ else 0 := by
      intro x'
      by_cases hxx : x' = x
      · subst hxx
        simp only [↓reduceIte, Prod.mk.injEq, true_and, Fintype.sum_prod_type]
        have h2 : ∀ m₁' : Fin n → Bool,
            (∑ m₂ : Fin n → Bool,
              if m₁' = m₁ then P x' * maskWeight q m₁' * maskWeight p m₂ else 0) =
            if m₁' = m₁ then P x' * maskWeight q m₁' else 0 := by
          intro m₁'
          by_cases hm : m₁' = m₁
          · subst hm; simp only [↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
          · simp [hm]
        simp_rw [h2]; simp
      · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
    simp_rw [h1]; simp
  have hind : ∀ x m₁, law μ (fun ω => (X ω, M₁ ω)) (x, m₁) = law μ X x * law μ M₁ m₁ := by
    intro x m₁; rw [hlaw_XM₁, hlaw_X, hlaw_M₁]
  have hstep : mutInfo μ X Y ≤ ∑ m₁ : Fin n → Bool, maskWeight q m₁ * mutInfo (condDist μ M₁ m₁) X Y := by
    calc mutInfo μ X Y ≤ mutInfo μ X (fun ω => (Y ω, M₁ ω)) :=
          mutInfo_comp_right_le hμ X (fun ω => (Y ω, M₁ ω)) Prod.fst
      _ = ∑ m₁ : Fin n → Bool, law μ M₁ m₁ * mutInfo (condDist μ M₁ m₁) X Y :=
          mutInfo_pair_right_of_indep hμ X Y M₁ Finset.univ (fun _ => Finset.mem_univ _) hind
      _ = ∑ m₁ : Fin n → Bool, maskWeight q m₁ * mutInfo (condDist μ M₁ m₁) X Y := by
          refine Finset.sum_congr rfl fun m₁ _ => by rw [hlaw_M₁]
  -- Step 3: For each m₁ with maskWeight q m₁ > 0, show I(X; Y | M₁ = m₁) ≤ blockCap (maskCount m₁) p
  rw [hmi_eq]
  refine le_trans hstep (Finset.sum_le_sum fun m₁ _ => ?_)
  rcases eq_or_lt_of_le (maskWeight_nonneg hq_mem m₁) with hm0 | hm_pos
  · rw [← hm0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    have hν : IsDist (condDist μ M₁ m₁) := isDist_condDist hμ M₁ (by rwa [hlaw_M₁])
    let ℓ := maskCount m₁
    let subX : Ω → (Fin ℓ → Bool) := fun ω j => ω.1 (maskEmb m₁ j)
    let Psub : (Fin ℓ → Bool) → ℝ := law (condDist μ M₁ m₁) subX
    have hPsub : IsDist Psub := isDist_law hν subX
    -- Given M₁ = m₁ and X = x, the law of Y depends only on subX(x) via delKernel ℓ p
    have hlaw_XY_cond : ∀ x y,
        law (condDist μ M₁ m₁) (fun ω => (X ω, Y ω)) (x, y) =
          P x * delKernel ℓ p (fun j => x (maskEmb m₁ j)) y := by
      intro x y
      rw [law_condDist, hlaw_M₁]
      have hnum : law μ (fun ω => (M₁ ω, (X ω, Y ω))) (m₁, (x, y)) =
          maskWeight q m₁ * (P x * delKernel ℓ p (fun j => x (maskEmb m₁ j)) y) := by
        unfold law μ M₁ X Y
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x' : Fin n → Bool,
            (∑ mm : (Fin n → Bool) × (Fin n → Bool),
              if (mm.1, (x', retain x' (fun i => mm.1 i && mm.2 i))) = (m₁, (x, y))
              then P x' * maskWeight q mm.1 * maskWeight p mm.2 else 0) =
            if x' = x then
              maskWeight q m₁ * (P x' * delKernel ℓ p (fun j => x' (maskEmb m₁ j)) y)
            else 0 := by
          intro x'
          by_cases hxx : x' = x
          · subst hxx
            simp only [↓reduceIte, Prod.mk.injEq, true_and, Fintype.sum_prod_type]
            have h2 : ∀ m₁' : Fin n → Bool,
                (∑ m₂ : Fin n → Bool,
                  if m₁' = m₁ ∧ retain x' (fun i => m₁' i && m₂ i) = y
                  then P x' * maskWeight q m₁' * maskWeight p m₂ else 0) =
                if m₁' = m₁ then
                  maskWeight q m₁' * (P x' *
                    ∑ m₂ : Fin n → Bool,
                      if retain (fun j => x' (maskEmb m₁' j)) (fun j => m₂ (maskEmb m₁' j)) = y
                      then maskWeight p m₂ else 0)
                else 0 := by
              intro m₁'
              by_cases hm : m₁' = m₁
              · subst hm
                simp only [↓reduceIte, true_and, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m₂ _ => ?_
                rw [retain_and_mask]
                split_ifs <;> ring
              · simp [hm]
            simp_rw [h2]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            congr 2
            -- Group m₂ by its restriction m' = m₂ ∘ maskEmb m₁
            unfold delKernel
            have hgroup : ∀ m' : Fin ℓ → Bool,
                (if retain (fun j => x' (maskEmb m₁ j)) m' = y then maskWeight p m' else 0) =
                  ∑ m₂ : Fin n → Bool,
                    if (fun j => m₂ (maskEmb m₁ j)) = m' then
                      (if retain (fun j => x' (maskEmb m₁ j)) (fun j => m₂ (maskEmb m₁ j)) = y
                       then maskWeight p m₂ else 0)
                    else 0 := by
              intro m'
              by_cases hret : retain (fun j => x' (maskEmb m₁ j)) m' = y
              · simp only [hret, ↓reduceIte]
                rw [← sum_maskWeight_restrict p m₁ m']
                refine Finset.sum_congr rfl fun m₂ _ => ?_
                by_cases hres : (fun j => m₂ (maskEmb m₁ j)) = m'
                · simp [hres, hret]
                · simp [hres]
              · simp only [hret, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun m₂ _ => ?_
                by_cases hres : (fun j => m₂ (maskEmb m₁ j)) = m'
                · simp [hres, hret]
                · simp [hres]
            symm
            refine (Finset.sum_congr rfl fun m' _ => hgroup m').trans ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₂ _ => by
              rw [Finset.sum_ite_eq]
              simp only [Finset.mem_univ, ↓reduceIte]
          · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, and_false, Finset.sum_const_zero]
        simp_rw [h1]; simp
      rw [hnum, mul_div_cancel_left₀ _ hm_pos.ne']
    have hlaw_X_cond : ∀ x, law (condDist μ M₁ m₁) X x = P x := by
      intro x
      rw [law_condDist, hlaw_M₁]
      have hnum : law μ (fun ω => (M₁ ω, X ω)) (m₁, x) = P x * maskWeight q m₁ := by
        rw [← hlaw_XM₁ x m₁]
        unfold law
        refine Finset.sum_congr rfl fun ω _ => by
          by_cases h1 : M₁ ω = m₁ <;> by_cases h2 : X ω = x <;> simp [h1, h2]
      rw [hnum, mul_div_cancel_right₀ _ hm_pos.ne']
    -- Identify condEnt (condDist μ M₁ m₁) Y X with the channel conditional entropy of (ℓ, p, Psub)
    have hPsub_eq : ∀ u : Fin ℓ → Bool, Psub u = ∑ x : Fin n → Bool, if (fun j => x (maskEmb m₁ j)) = u then P x else 0 := by
      intro u
      unfold Psub
      have h := sum_law_mul (condDist μ M₁ m₁) X Finset.univ (fun _ => Finset.mem_univ _)
        (fun x => if (fun j => x (maskEmb m₁ j)) = u then (1 : ℝ) else 0)
      have hl : (∑ ω : Ω, condDist μ M₁ m₁ ω *
          (if (fun j => ω.1 (maskEmb m₁ j)) = u then (1 : ℝ) else 0)) =
          law (condDist μ M₁ m₁) subX u := by
        unfold law subX
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [← hl, ← h]
      refine Finset.sum_congr rfl fun x _ => by rw [hlaw_X_cond]; split_ifs <;> ring
    have hlaw_Y_cond : ∀ y, law (condDist μ M₁ m₁) Y y = outputMarginal ℓ p Psub y := by
      intro y
      rw [← law_pair_sum_left (condDist μ M₁ m₁) X Y Finset.univ (fun _ => Finset.mem_univ _) y]
      simp_rw [hlaw_XY_cond]
      have h := sum_law_mul P (fun x : Fin n → Bool => fun j : Fin ℓ => x (maskEmb m₁ j))
        Finset.univ (fun _ => Finset.mem_univ _) (fun u => delKernel ℓ p u y)
      have hl : ∀ u, law P (fun x => fun j => x (maskEmb m₁ j)) u = Psub u :=
        fun u => (hPsub_eq u).symm
      rw [Finset.sum_congr rfl fun u _ => by rw [hl u]] at h
      exact h.symm
    have hmi_cond_eq : mutInfo (condDist μ M₁ m₁) X Y = mutualInfo ℓ p Psub := by
      rw [mutInfo_eq_ent_sub_condEnt,
        ent_eq_sum_of_subset _ Y (wordsUpTo n) (fun ω => retain_mem_wordsUpTo _ _)]
      have hent_Y : (∑ y ∈ wordsUpTo n, hBit (law (condDist μ M₁ m₁) Y y)) =
          ∑ y ∈ wordsUpTo ℓ, hBit (outputMarginal ℓ p Psub y) := by
        have hsub_len : ℓ ≤ n := by
          unfold ℓ maskCount
          calc (Finset.univ.filter fun i : Fin n => m₁ i = true).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := Fintype.card_fin n
        have hsubset : wordsUpTo ℓ ⊆ wordsUpTo n := fun y hy =>
          mem_wordsUpTo.mpr (le_trans (mem_wordsUpTo.mp hy) hsub_len)
        simp_rw [hlaw_Y_cond]
        symm
        refine Finset.sum_subset hsubset fun y _ hy => ?_
        have h0 : outputMarginal ℓ p Psub y = 0 := by
          unfold outputMarginal delKernel
          refine Finset.sum_eq_zero fun u _ => ?_
          have hk0 : (∑ m' : Fin ℓ → Bool, if retain u m' = y then maskWeight p m' else 0) = 0 :=
            Finset.sum_eq_zero fun m' _ => by
              have hne : retain u m' ≠ y := fun h => hy (h ▸ retain_mem_wordsUpTo u m')
              simp [hne]
          rw [hk0, mul_zero]
        rw [h0, hBit_zero]
      rw [hent_Y, condEnt_eq_sum_of_subset hν Y X Finset.univ (fun _ => Finset.mem_univ _)]
      unfold mutualInfo
      congr 1
      have hcond_fiber : ∀ x : Fin n → Bool,
          law (condDist μ M₁ m₁) X x * ent (condDist (condDist μ M₁ m₁) X x) Y =
            P x * ∑ y ∈ wordsUpTo ℓ, hBit (delKernel ℓ p (fun j => x (maskEmb m₁ j)) y) := by
        intro x
        rw [hlaw_X_cond]
        rcases eq_or_lt_of_le (hP.1 x) with hx0 | hx_pos
        · rw [← hx0, zero_mul, zero_mul]
        · congr 1
          have hlaw_inner : ∀ y,
              law (condDist (condDist μ M₁ m₁) X x) Y y =
                delKernel ℓ p (fun j => x (maskEmb m₁ j)) y := by
            intro y
            rw [law_condDist, hlaw_XY_cond, hlaw_X_cond, mul_div_cancel_left₀ _ hx_pos.ne']
          have hsupp : ∀ ω, condDist (condDist μ M₁ m₁) X x ω ≠ 0 → Y ω ∈ wordsUpTo ℓ := by
            intro ω hne
            have hω1 : ω.2.1 = m₁ := by
              by_contra h
              apply hne
              simp [condDist, M₁, h]
            simp only [Y]
            rw [hω1, retain_and_mask]
            exact retain_mem_wordsUpTo _ _
          have hzero : ∀ y, y ∉ wordsUpTo ℓ →
              law (condDist (condDist μ M₁ m₁) X x) Y y = 0 := by
            intro y hy
            unfold law
            refine Finset.sum_eq_zero fun ω _ => ?_
            by_cases hY : Y ω = y
            · by_cases hc0 : condDist (condDist μ M₁ m₁) X x ω = 0
              · simp [hY, hc0]
              · exact False.elim (hy (hY ▸ hsupp ω hc0))
            · simp [hY]
          let u := Finset.univ.image Y ∪ wordsUpTo ℓ
          rw [ent_eq_sum_of_subset _ Y u
            (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem Y (Finset.mem_univ ω)))]
          have hsum_eq : (∑ y ∈ u, hBit (law (condDist (condDist μ M₁ m₁) X x) Y y)) =
              ∑ y ∈ wordsUpTo ℓ, hBit (law (condDist (condDist μ M₁ m₁) X x) Y y) := by
            symm
            exact Finset.sum_subset Finset.subset_union_right fun y _ hy => by
              rw [hzero y hy, hBit_zero]
          rw [hsum_eq]
          exact Finset.sum_congr rfl fun y _ => by rw [hlaw_inner]
      simp_rw [hcond_fiber]
      have h := sum_law_mul P (fun x : Fin n → Bool => fun j : Fin ℓ => x (maskEmb m₁ j))
        Finset.univ (fun _ => Finset.mem_univ _)
        (fun u => ∑ y ∈ wordsUpTo ℓ, hBit (delKernel ℓ p u y))
      have hl : ∀ u, law P (fun x => fun j => x (maskEmb m₁ j)) u = Psub u :=
        fun u => (hPsub_eq u).symm
      rw [Finset.sum_congr rfl fun u _ => by rw [hl u]] at h
      exact h.symm
    rw [hmi_cond_eq]
    exact mutualInfo_le_blockCap hp_mem hPsub

/-- Rahmati–Duman monotonicity: `C(s) / s ≤ C(p) / p` for `0 < s ≤ p ≤ 1`. -/
theorem bdcCapacity_div_mono {s p : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hp1 : p ≤ 1) :
    bdcCapacity s / s ≤ bdcCapacity p / p := by
  have hp_pos : 0 < p := lt_of_lt_of_le hs hsp
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp1⟩
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.le, le_trans hsp hp1⟩
  rw [div_le_div_iff₀ hs hp_pos]
  -- Equivalent to `bdcCapacity s ≤ (s / p) * bdcCapacity p`
  suffices h : bdcCapacity s ≤ (s / p) * bdcCapacity p by
    have h1 : bdcCapacity s * p ≤ (s / p) * bdcCapacity p * p :=
      mul_le_mul_of_nonneg_right h hp_pos.le
    have h2 : (s / p) * bdcCapacity p * p = bdcCapacity p * s := by
      field_simp
    linarith
  -- Show `bdcCapacity s ≤ (s / p) * (bdcCapacity p + ε)` for every `ε > 0`
  suffices hε : ∀ ε : ℝ, 0 < ε → bdcCapacity s ≤ (s / p) * (bdcCapacity p + ε) by
    by_contra hlt
    push Not at hlt
    set δ := bdcCapacity s - (s / p) * bdcCapacity p
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hsp_pos : 0 < s / p := div_pos hs hp_pos
    have h1 := hε (δ / (2 * (s / p))) (div_pos hδ (by positivity))
    have h2 : (s / p) * (bdcCapacity p + δ / (2 * (s / p))) =
        (s / p) * bdcCapacity p + δ / 2 := by
      field_simp
    linarith
  intro ε hε
  have ht := tendsto_blockCap_div hp_mem
  have hev : ∀ᶠ ℓ in atTop, blockCap ℓ p / (ℓ : ℝ) < bdcCapacity p + ε :=
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  rcases eventually_atTop.mp hev with ⟨L₀, hL₀⟩
  -- For all ℓ : ℕ, blockCap ℓ p ≤ (bdcCapacity p + ε) * ℓ + L₀
  have hlin : ∀ ℓ : ℕ, blockCap ℓ p ≤ (bdcCapacity p + ε) * (ℓ : ℝ) + (L₀ : ℝ) := by
    intro ℓ
    by_cases hℓ : L₀ ≤ ℓ
    · rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ_pos
      · rw [blockCap_zero hp_mem]
        have : 0 ≤ bdcCapacity p + ε := by linarith [bdcCapacity_nonneg hp_mem]
        positivity
      · have hlt := hL₀ ℓ hℓ
        have hmul := (div_lt_iff₀ (Nat.cast_pos.mpr hℓ_pos)).mp hlt
        linarith [Nat.cast_nonneg (α := ℝ) L₀]
    · have hℓ_lt : (ℓ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast le_of_not_ge hℓ
      have hcap : blockCap ℓ p ≤ (ℓ : ℝ) := by
        calc blockCap ℓ p ≤ (ℓ : ℝ) * p := blockCap_le_mul hp_mem
          _ ≤ (ℓ : ℝ) * 1 := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg ℓ)
          _ = (ℓ : ℝ) := mul_one _
      have hnonneg : 0 ≤ (bdcCapacity p + ε) * (ℓ : ℝ) :=
        mul_nonneg (by linarith [bdcCapacity_nonneg hp_mem]) (Nat.cast_nonneg ℓ)
      linarith
  -- Plug into blockCap_cascade_le for all n ≥ 1
  have hbound : ∀ n : ℕ, 1 ≤ n →
      blockCap n s / (n : ℝ) ≤ (s / p) * (bdcCapacity p + ε) + (L₀ : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_mem : s / p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.le hp_pos.le, (div_le_one hp_pos).mpr hsp⟩
    have hcas : blockCap n s ≤ (bdcCapacity p + ε) * ((n : ℝ) * (s / p)) + (L₀ : ℝ) := by
      calc blockCap n s
          ≤ ∑ m₁ : Fin n → Bool, maskWeight (s / p) m₁ * blockCap (maskCount m₁) p :=
            blockCap_cascade_le n hs hsp hp1
        _ ≤ ∑ m₁ : Fin n → Bool,
              maskWeight (s / p) m₁ * ((bdcCapacity p + ε) * (maskCount m₁ : ℝ) + (L₀ : ℝ)) := by
            refine Finset.sum_le_sum fun m₁ _ =>
              mul_le_mul_of_nonneg_left (hlin (maskCount m₁)) (maskWeight_nonneg hq_mem m₁)
        _ = (bdcCapacity p + ε) *
              (∑ m₁ : Fin n → Bool, maskWeight (s / p) m₁ * (maskCount m₁ : ℝ)) +
            (L₀ : ℝ) * (∑ m₁ : Fin n → Bool, maskWeight (s / p) m₁) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => by ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => by ring
        _ = (bdcCapacity p + ε) * ((n : ℝ) * (s / p)) + (L₀ : ℝ) := by
            rw [sum_maskWeight_maskCount, sum_maskWeight, mul_one]
    have hdiv := div_le_div_of_nonneg_right hcas hn_pos.le
    have hrhs : ((bdcCapacity p + ε) * ((n : ℝ) * (s / p)) + (L₀ : ℝ)) / (n : ℝ) =
        (s / p) * (bdcCapacity p + ε) + (L₀ : ℝ) / (n : ℝ) := by
      field_simp
    linarith
  have ht_lhs := tendsto_blockCap_div hs_mem
  have ht_rhs : Tendsto (fun n : ℕ => (s / p) * (bdcCapacity p + ε) + (L₀ : ℝ) / (n : ℝ))
      atTop (nhds ((s / p) * (bdcCapacity p + ε) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht_rhs
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (eventually_atTop.mpr ⟨1, hbound⟩)

lemma highDeletionKappa_bddBelow :
    BddBelow ((fun p : ℝ => bdcCapacity p / p) '' Set.Ioc 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact div_nonneg (bdcCapacity_nonneg ⟨hp.1.le, hp.2⟩) hp.1.le

lemma highDeletionKappa_le_div {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    highDeletionKappa ≤ bdcCapacity p / p :=
  csInf_le highDeletionKappa_bddBelow ⟨p, hp, rfl⟩

lemma highDeletionKappa_nonneg : 0 ≤ highDeletionKappa := by
  refine le_csInf ⟨bdcCapacity 1 / 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact div_nonneg (bdcCapacity_nonneg ⟨hp.1.le, hp.2⟩) hp.1.le

lemma highDeletionKappa_le_one : highDeletionKappa ≤ 1 := by
  calc highDeletionKappa ≤ bdcCapacity 1 / 1 := highDeletionKappa_le_div ⟨by norm_num, le_rfl⟩
    _ ≤ 1 / 1 := div_le_div_of_nonneg_right (bdcCapacity_le_self ⟨by norm_num, le_rfl⟩) zero_le_one
    _ = 1 := by norm_num

lemma tendsto_bdcCapacity_div_kappa :
    Tendsto (fun p : ℝ => bdcCapacity p / p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds highDeletionKappa) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : ((fun p : ℝ => bdcCapacity p / p) '' Set.Ioc (0 : ℝ) 1).Nonempty :=
    ⟨bdcCapacity 1 / 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  rcases exists_lt_of_csInf_lt hne (lt_add_of_pos_right highDeletionKappa hε) with
    ⟨_, ⟨p₀, hp₀, rfl⟩, hp₀_lt⟩
  have hmem : Set.Ioo (0 : ℝ) p₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT hp₀.1
  filter_upwards [hmem] with p hp
  have hp_ioc : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp.1, le_trans hp.2.le hp₀.2⟩
  have hlo : highDeletionKappa ≤ bdcCapacity p / p := highDeletionKappa_le_div hp_ioc
  have hhi : bdcCapacity p / p ≤ bdcCapacity p₀ / p₀ :=
    bdcCapacity_div_mono hp.1 hp.2.le hp₀.2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Complete proof of `SI-06b`. -/
theorem rahmati_duman_mono_and_kappa_proof : RahmatiDumanMonoAndKappaProp :=
  ⟨fun _ _ hs hsp hp1 => bdcCapacity_div_mono hs hsp hp1,
   highDeletionKappa_nonneg,
   highDeletionKappa_le_one,
   tendsto_bdcCapacity_div_kappa⟩

end ShannonInvestigations.HighDeletionLimit
