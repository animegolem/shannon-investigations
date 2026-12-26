import ShannonInvestigations.HighDeletion.DuplicationAnalytic

/-!
# Proof of SI-06c: Sharpened Duplication-Loss Bound (Zhang–Yang Lemma 12 with `4e²`)

Proves `DuplicationLossProp`: for every `n ≥ 1`, `s ∈ (0, 1)`, and input distribution `P` on
`Fin n → Bool`,
`mutualInfo n (2 * s - s ^ 2) P - mutualInfo (2 * n) s (doubleDist P) ≤ n * s ^ 2 * log₂(4e² + 2e² / (n * s))`.

Proof outline:
1. Couple `(X, M)` on `(Fin n → Bool) × (Fin (2 * n) → Bool)` with `μ(x, m) = P x * maskWeight s m`.
2. Define `Z = retain (doubleWord x) m`, `Y = retain x (pairMask m)`, `F = dupFlags m`.
   Show `Y = stripFlagged Z F`, `I(X; Y) = mutualInfo n (2s - s²) P`,
   `I(X; Z) = mutualInfo (2n) s (doubleDist P)`, hence `I(X; Y) - I(X; Z) ≤ H(F | Z) - H(F | X, Z)`.
3. Cross-entropy upper bound: `H(F | Z) ≤ H(F | |Z|) ≤ 2ns · h₂(s/2) ≤ ns² log₂(2e / s)`.
4. Leave-one-out lower bound on `H(F | X, Z)`: given `(x, z)`, `m` is uniform on the embedding
   fiber `E(x, z)`; dropping the `i`-th surviving position yields `m_{-i}`, which determines
   `F_{<i}` and has fiber size `M ≥ candCount x m j` with at most one flagged element.
   Hence `H(F | X, Z) ≥ ∑_x P(x) · s² ∑_j ∑_m maskWeight s m · log₂(candCount x m j)`.
5. Apply `expected_logb_candCount_ge` from `DuplicationAnalytic.lean` to cancel `log₂(1/s)` and
   obtain `n * s^2 * log₂(4e² + 2e² / (ns))`.
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators
open Set

/-! ### Part 1: `doubleWord`, `doubleDist`, `pairMask`, `dupFlags`, and `stripFlagged` -/

lemma doubleWord_injective {n : ℕ} : Function.Injective (@doubleWord n) := by
  intro x y h
  funext j
  have hv := congrFun h ⟨2 * j.1, by omega⟩
  unfold doubleWord at hv
  have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin n) = j := by ext; simp
  simpa [hj] using hv

lemma isDist_doubleDist {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    IsDist (doubleDist P) := by
  refine ⟨fun w => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hP.1 x; exact le_rfl], ?_⟩
  unfold doubleDist
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      (∑ w : Fin (2 * n) → Bool, if doubleWord x = w then P x else 0) = P x := fun x => by
    rw [Finset.sum_ite_eq Finset.univ (doubleWord x)]
    simp
  simp_rw [hinner]
  exact hP.2

lemma doubleDist_doubleWord {n : ℕ} (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    doubleDist P (doubleWord x) = P x := by
  unfold doubleDist
  have : ∀ x' : Fin n → Bool,
      (if doubleWord x' = doubleWord x then P x' else 0) = if x' = x then P x' else 0 := fun x' => by
    by_cases h : x' = x
    · subst h; simp
    · have h' : doubleWord x' ≠ doubleWord x := fun heq => h (doubleWord_injective heq)
      simp [h, h']
  simp_rw [this]
  simp

/-- Pair-survival mask: pair `j` survives iff either `2*j` or `2*j + 1` survives. -/
def pairMask {n : ℕ} (m : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun j => m ⟨2 * j.1, by omega⟩ || m ⟨2 * j.1 + 1, by omega⟩

/-- Equivalence grouping `Fin (2 * n) → Bool` into `n` pairs of booleans. -/
def pairEquiv (n : ℕ) : (Fin (2 * n) → Bool) ≃ (Fin n → Bool × Bool) where
  toFun m := fun j => (m ⟨2 * j.1, by omega⟩, m ⟨2 * j.1 + 1, by omega⟩)
  invFun f := fun i =>
    if i.1 % 2 = 0 then (f ⟨i.1 / 2, by omega⟩).1 else (f ⟨i.1 / 2, by omega⟩).2
  left_inv m := by
    funext i
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega
    · simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega
  right_inv f := by
    funext j
    apply Prod.ext
    · simp
    · have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := by ext; simp; omega
      simp [hdiv]

lemma maskWeight_pairEquiv {n : ℕ} (s : ℝ) (f : Fin n → Bool × Bool) :
    maskWeight s ((pairEquiv n).symm f) =
      ∏ j : Fin n, (if (f j).1 then s else 1 - s) * (if (f j).2 then s else 1 - s) := by
  -- Prove by induction on n via splitting `Fin (2 * n)` into pairs
  have hprod : ∀ k (hk : k ≤ n),
      (∏ i ∈ (Finset.range (2 * k)).attach,
          if (pairEquiv n).symm f ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ then s else 1 - s) =
        ∏ j ∈ (Finset.range k).attach,
          (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).1 then s else 1 - s) *
          (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).2 then s else 1 - s) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : ∀ (m : ℕ) (hm : m ≤ 2 * n),
          (∏ i ∈ (Finset.range m).attach,
              if (pairEquiv n).symm f ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ then s else 1 - s) =
            ∏ i ∈ Finset.range m,
              if hi : i < 2 * n then (if (pairEquiv n).symm f ⟨i, hi⟩ then s else 1 - s) else 1 := by
        intro m hm
        rw [← Finset.prod_attach (Finset.range m)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : i.1 < 2 * n := by have := Finset.mem_range.mp i.2; omega
        simp [hi]
      have h2 : ∀ (m : ℕ) (hm : m ≤ n),
          (∏ j ∈ (Finset.range m).attach,
              (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).1 then s else 1 - s) *
              (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).2 then s else 1 - s)) =
            ∏ j ∈ Finset.range m,
              if hj : j < n then
                (if (f ⟨j, hj⟩).1 then s else 1 - s) * (if (f ⟨j, hj⟩).2 then s else 1 - s)
              else 1 := by
        intro m hm
        rw [← Finset.prod_attach (Finset.range m)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.1 < n := by have := Finset.mem_range.mp j.2; omega
        simp [hj]
      rw [h1 (2 * (k + 1)) (by omega), h2 (k + 1) hk]
      have hih := ih (Nat.le_of_succ_le hk)
      rw [h1 (2 * k) (by omega), h2 k (Nat.le_of_succ_le hk)] at hih
      have heq2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [heq2, Finset.prod_range_succ, Finset.prod_range_succ, hih, Finset.prod_range_succ]
      have hlt1 : 2 * k < 2 * n := by omega
      have hlt2 : 2 * k + 1 < 2 * n := by omega
      have hltk : k < n := by omega
      simp only [hlt1, hlt2, hltk, ↓reduceDIte, pairEquiv, Equiv.coe_fn_symm_mk]
      have hmod0 : (2 * k) % 2 = 0 := by omega
      have hmod1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv0 : (⟨(2 * k) / 2, by omega⟩ : Fin n) = ⟨k, hltk⟩ := by ext; simp
      have hdiv1 : (⟨(2 * k + 1) / 2, by omega⟩ : Fin n) = ⟨k, hltk⟩ := by ext; simp; omega
      simp only [hmod0, hmod1, ↓reduceIte, hdiv0, hdiv1]
      ring
  have hmain := hprod n le_rfl
  -- Convert Finset.range.attach products to Finset.univ products over Fin (2*n) and Fin n
  have hlhs : maskWeight s ((pairEquiv n).symm f) =
      ∏ i ∈ (Finset.range (2 * n)).attach,
        if (pairEquiv n).symm f ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ then s else 1 - s := by
    unfold maskWeight
    let g1 : ℕ → ℝ := fun i =>
      if hi : i < 2 * n then (if (pairEquiv n).symm f ⟨i, hi⟩ then s else 1 - s) else 1
    have h1 : (∏ i : Fin (2 * n), if (pairEquiv n).symm f i then s else 1 - s) =
        ∏ i : Fin (2 * n), g1 i.1 :=
      Finset.prod_congr rfl fun i _ => by simp [g1, i.2]
    rw [h1, Fin.prod_univ_eq_prod_range g1 (2 * n), ← Finset.prod_attach (Finset.range (2 * n))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.1 < 2 * n := Finset.mem_range.mp i.2
    simp [g1, hi]
  have hrhs : (∏ j : Fin n, (if (f j).1 then s else 1 - s) * (if (f j).2 then s else 1 - s)) =
      ∏ j ∈ (Finset.range n).attach,
        (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).1 then s else 1 - s) *
        (if (f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).2 then s else 1 - s) := by
    let g2 : ℕ → ℝ := fun j =>
      if hj : j < n then
        (if (f ⟨j, hj⟩).1 then s else 1 - s) * (if (f ⟨j, hj⟩).2 then s else 1 - s)
      else 1
    have h2 : (∏ j : Fin n, (if (f j).1 then s else 1 - s) * (if (f j).2 then s else 1 - s)) =
        ∏ j : Fin n, g2 j.1 :=
      Finset.prod_congr rfl fun j _ => by simp [g2, j.2]
    rw [h2, Fin.prod_univ_eq_prod_range g2 n, ← Finset.prod_attach (Finset.range n)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 < n := Finset.mem_range.mp j.2
    simp [g2, hj]
  rw [hlhs, hrhs, hmain]

lemma sum_maskWeight_pairMask (n : ℕ) (s : ℝ) (pm : Fin n → Bool) :
    (∑ m : Fin (2 * n) → Bool, if pairMask m = pm then maskWeight s m else 0) =
      maskWeight (2 * s - s ^ 2) pm := by
  rw [← Equiv.sum_comp (pairEquiv n).symm]
  let g : Fin n → Bool × Bool → ℝ := fun j bb =>
    if (bb.1 || bb.2) = pm j then
      (if bb.1 then s else 1 - s) * (if bb.2 then s else 1 - s)
    else 0
  have hterm : ∀ f : Fin n → Bool × Bool,
      (if pairMask ((pairEquiv n).symm f) = pm then maskWeight s ((pairEquiv n).symm f) else 0) =
        ∏ j : Fin n, g j (f j) := by
    intro f
    have hpm : pairMask ((pairEquiv n).symm f) = fun j => (f j).1 || (f j).2 := by
      funext j
      unfold pairMask
      have h0 : (pairEquiv n).symm f ⟨2 * j.1, by omega⟩ = (f j).1 := by
        have := congrFun ((pairEquiv n).right_inv f) j
        exact congrArg Prod.fst this
      have h1 : (pairEquiv n).symm f ⟨2 * j.1 + 1, by omega⟩ = (f j).2 := by
        have := congrFun ((pairEquiv n).right_inv f) j
        exact congrArg Prod.snd this
      rw [h0, h1]
    rw [hpm, maskWeight_pairEquiv]
    by_cases h : (fun j => (f j).1 || (f j).2) = pm
    · simp only [h, ↓reduceIte, g]
      refine Finset.prod_congr rfl fun j _ => by simp [← h]
    · simp only [h, ↓reduceIte]
      have hex : ∃ j, ((f j).1 || (f j).2) ≠ pm j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨j, hj⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj])
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  unfold maskWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  cases hpm : pm j
  · simp [g, hpm]; ring
  · simp [g, hpm]; ring

/-- Strictly increasing list of retained positions of a mask `m : Fin (2 * n) → Bool`. -/
def posList {n : ℕ} (m : Fin (2 * n) → Bool) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (fun i => m i)

lemma pairwise_lt_posList {n : ℕ} (m : Fin (2 * n) → Bool) :
    (posList m).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange (2 * n)).filter _

lemma mem_posList {n : ℕ} (m : Fin (2 * n) → Bool) (pos : Fin (2 * n)) :
    pos ∈ posList m ↔ m pos = true := by
  simp [posList]

lemma length_posList {n : ℕ} (m : Fin (2 * n) → Bool) :
    (posList m).length = maskCount m := by
  have h := length_retain_eq_maskCount (fun _ : Fin (2 * n) => false) m
  simpa [retain, posList] using h

/-- Duplication flag for a single position `pos`: `true` iff `pos = 2*j + 1` and `m (2*j) = true`. -/
def isDupPos {n : ℕ} (m : Fin (2 * n) → Bool) (pos : Fin (2 * n)) : Bool :=
  decide (pos.1 % 2 = 1) && m ⟨pos.1 - 1, by omega⟩

/-- Duplication flag sequence `F` aligned with `Z = retain (doubleWord x) m`. -/
def dupFlags {n : ℕ} (m : Fin (2 * n) → Bool) : List Bool :=
  (posList m).map (isDupPos m)

lemma length_dupFlags {n : ℕ} (m : Fin (2 * n) → Bool) :
    (dupFlags m).length = (posList m).length := by
  simp [dupFlags]

/-- Deterministic decoder stripping flagged positions from `Z` to recover `Y`. -/
def stripFlagged : List Bool → List Bool → List Bool
  | b :: bs, f :: fs => if f then stripFlagged bs fs else b :: stripFlagged bs fs
  | _, _ => []

lemma stripFlagged_map_map {α : Type*} (L : List α) (g h : α → Bool) :
    stripFlagged (L.map g) (L.map h) = (L.filter (fun a => !h a)).map g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, stripFlagged, List.filter_cons]
    cases ha : h a <;> simp [ih]

lemma finRange_two_mul (n : ℕ) :
    List.finRange (2 * n) =
      (List.finRange n).flatMap (fun j => [⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩]) := by
  apply list_eq_of_pairwise_lt_of_mem_iff (List.pairwise_lt_finRange (2 * n))
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => by simp [List.pairwise_cons], ?_⟩
    exact (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hlt x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact Fin.lt_def.mpr (by have : j₁.1 < j₂.1 := hlt; dsimp; omega)
  · intro pos
    simp only [List.mem_finRange, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, true_iff]
    refine ⟨⟨pos.1 / 2, by omega⟩, trivial, ?_⟩
    by_cases h : pos.1 % 2 = 0
    · left; ext; dsimp; omega
    · right; ext; dsimp; omega

/-- Key deterministic recovery identity: `stripFlagged (retain (doubleWord x) m) (dupFlags m) = retain x (pairMask m)`. -/
lemma stripFlagged_retain_doubleWord {n : ℕ} (x : Fin n → Bool) (m : Fin (2 * n) → Bool) :
    stripFlagged (retain (doubleWord x) m) (dupFlags m) = retain x (pairMask m) := by
  unfold retain dupFlags posList
  rw [stripFlagged_map_map, List.filter_filter, finRange_two_mul,
    List.filter_flatMap, List.map_flatMap]
  have hstep : ∀ j : Fin n,
      (([⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩] : List (Fin (2 * n))).filter
          (fun pos => m pos && !isDupPos m pos)).map (doubleWord x) =
        if pairMask m j then [x j] else [] := by
    intro j
    have hd0 : doubleWord x ⟨2 * j.1, by omega⟩ = x j := by
      unfold doubleWord; congr 1; ext; simp
    have hd1 : doubleWord x ⟨2 * j.1 + 1, by omega⟩ = x j := by
      unfold doubleWord; congr 1; ext; simp; omega
    have his0 : isDupPos m ⟨2 * j.1, by omega⟩ = false := by
      unfold isDupPos
      simp
    have his1 : isDupPos m ⟨2 * j.1 + 1, by omega⟩ = m ⟨2 * j.1, by omega⟩ := by
      unfold isDupPos
      have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
      simp [hmod]
    unfold pairMask
    cases hm0 : m ⟨2 * j.1, by omega⟩ <;> cases hm1 : m ⟨2 * j.1 + 1, by omega⟩ <;>
      simp [his0, his1, hd0, hd1, hm0, hm1]
  have hcomm_all : (fun pos : Fin (2 * n) => !isDupPos m pos && m pos) =
      (fun pos : Fin (2 * n) => m pos && !isDupPos m pos) := by
    funext pos; exact Bool.and_comm _ _
  rw [hcomm_all]
  change (List.finRange n).flatMap
      (fun j => (([⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩] : List (Fin (2 * n))).filter
        (fun pos => m pos && !isDupPos m pos)).map (doubleWord x)) = _
  rw [List.flatMap_congr fun j _ => hstep j]
  -- `L.flatMap (fun j => if p j then [x j] else []) = (L.filter p).map x`
  have haux : ∀ L : List (Fin n),
      L.flatMap (fun j => if pairMask m j then [x j] else []) =
        (L.filter (fun j => pairMask m j)).map x := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases pairMask m a <;> simp [ih]
  exact haux (List.finRange n)

/-! ### Part 2: Cross-Entropy Upper Bound on `H(F | Z)` (`eq:cross`) -/

lemma sum_bernoulli_wordsOfLen (r : ℕ) (a : ℝ) :
    ∑ f ∈ wordsOfLen r, a ^ (f.count true) * (1 - a) ^ (r - f.count true) = 1 := by
  induction r with
  | zero => simp [wordsOfLen]
  | succ r ih =>
    unfold wordsOfLen
    have hdisj : Disjoint ((wordsOfLen r).image (false :: ·))
        ((wordsOfLen r).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨w2, _, h⟩
      simp at h
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    have hf : (∑ w ∈ wordsOfLen r,
          a ^ ((false :: w).count true) * (1 - a) ^ (r + 1 - (false :: w).count true)) =
        (1 - a) * ∑ w ∈ wordsOfLen r, a ^ (w.count true) * (1 - a) ^ (r - w.count true) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hlen : w.length = r := mem_wordsOfLen.mp hw
      have hcle : w.count true ≤ r := hlen ▸ List.count_le_length
      have hsub : r + 1 - w.count true = (r - w.count true) + 1 := by omega
      have hcf : (false :: w).count true = w.count true := by simp
      rw [hcf, hsub, pow_succ]
      ring
    have ht : (∑ w ∈ wordsOfLen r,
          a ^ ((true :: w).count true) * (1 - a) ^ (r + 1 - (true :: w).count true)) =
        a * ∑ w ∈ wordsOfLen r, a ^ (w.count true) * (1 - a) ^ (r - w.count true) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hsub : r + 1 - (w.count true + 1) = r - w.count true := by omega
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hsub, pow_succ]
      ring
    rw [hf, ht, ih]
    ring

lemma count_true_dupFlags {n : ℕ} (m : Fin (2 * n) → Bool) :
    (dupFlags m).count true =
      (Finset.univ.filter fun j : Fin n =>
        m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true).card := by
  unfold dupFlags posList
  rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
  have hnd : ((List.finRange (2 * n)).filter
      (fun a => ((fun x => x == true) ∘ isDupPos m) a && m a)).Nodup :=
    (List.nodup_finRange (2 * n)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let emb : Fin n → Fin (2 * n) := fun j => ⟨2 * j.1 + 1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h; have := congrArg Fin.val h; dsimp [emb] at this; ext; omega
  rw [← Finset.card_image_of_injective _ hemb_inj]
  congr 1
  ext pos
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, Function.comp_apply, beq_iff_eq, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro ⟨hdup, hm⟩
    unfold isDupPos at hdup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup
    refine ⟨⟨pos.1 / 2, by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · have h0 : (⟨2 * (pos.1 / 2), by omega⟩ : Fin (2 * n)) = ⟨pos.1 - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [h0]; exact hdup.2
    · have h1 : (⟨2 * (pos.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = pos := by
        ext; dsimp; omega
      rw [h1]; exact hm
    · ext; dsimp [emb]; omega
  · rintro ⟨j, ⟨h0, h1⟩, rfl⟩
    refine ⟨?_, h1⟩
    unfold isDupPos
    have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
    simp [emb, hmod, h0]

lemma sum_maskWeight_count_dupFlags (n : ℕ) (s : ℝ) :
    (∑ m : Fin (2 * n) → Bool, maskWeight s m * ((dupFlags m).count true : ℝ)) =
      (n : ℝ) * s ^ 2 := by
  have hterm : ∀ m : Fin (2 * n) → Bool,
      maskWeight s m * ((dupFlags m).count true : ℝ) =
        ∑ j : Fin n,
          if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
          then maskWeight s m * 1 else 0 := by
    intro m
    rw [count_true_dupFlags, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n,
      (∑ m : Fin (2 * n) → Bool,
          if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
          then maskWeight s m * 1 else 0) = s ^ 2 := by
    intro j
    rw [sum_maskWeight_pair_mul s j (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)]
    simp [sum_maskWeight]
  simp_rw [hpair]
  simp

/-! ### Part 3: Leave-One-Out Mask `dropSurv` and Embedding Fiber Lower Bound (`eq:candidates`) -/

/-- Drop the `i`-th surviving position from mask `m`. -/
def dropSurv {n r : ℕ} (hn : 0 < n) (i : Fin r) (m : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  Function.update m ((posList m).getD i.1 ⟨0, by omega⟩) false

/-- Fixed-length view of `dupFlags m` as a tuple `Fin r → Bool`. -/
def flagVec {n : ℕ} (r : ℕ) (m : Fin (2 * n) → Bool) : Fin r → Bool :=
  fun i => (dupFlags m).getD i.1 false

lemma posList_dropSurv {n r : ℕ} (hn : 0 < n) (i : Fin r) (m : Fin (2 * n) → Bool)
    (hr : (posList m).length = r) :
    posList (dropSurv hn i m) = (posList m).eraseIdx i.1 := by
  have hi_lt : i.1 < (posList m).length := hr.symm ▸ i.2
  have hget : (posList m).getD i.1 ⟨0, by omega⟩ = (posList m)[i.1]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, hi_lt]
  set p := (posList m)[i.1]'hi_lt
  apply list_eq_of_pairwise_lt_of_mem_iff (pairwise_lt_posList _)
  · exact (pairwise_lt_posList m).sublist (List.eraseIdx_sublist (posList m) i.1)
  · intro q
    rw [mem_posList]
    have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_posList m)
    have hget_inj : ∀ {a b : ℕ} (ha : a < (posList m).length) (hb : b < (posList m).length),
        (posList m)[a]'ha = (posList m)[b]'hb → a = b := by
      intro a b ha hb hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso; exact ne_of_lt (hpw a b ha hb hlt) hab
      · rfl
      · exfalso; exact ne_of_lt (hpw b a hb ha hgt) hab.symm
    have hmem_erase : q ∈ (posList m).eraseIdx i.1 ↔ q ≠ p ∧ q ∈ posList m := by
      constructor
      · intro hq
        rw [List.mem_iff_getElem] at hq
        rcases hq with ⟨u, hu, rfl⟩
        have hlen_e : ((posList m).eraseIdx i.1).length = (posList m).length - 1 :=
          List.length_eraseIdx_of_lt hi_lt
        rw [List.getElem_eraseIdx]
        split_ifs with hlt
        · refine ⟨?_, List.getElem_mem (by omega)⟩
          intro heq
          have := hget_inj (by omega) hi_lt heq
          omega
        · refine ⟨?_, List.getElem_mem (by omega)⟩
          intro heq
          have := hget_inj (by omega) hi_lt heq
          omega
      · rintro ⟨hne, hq⟩
        rw [List.mem_iff_getElem] at hq
        rcases hq with ⟨u, hu, rfl⟩
        have hui : u ≠ i.1 := fun h => hne (by subst h; rfl)
        rw [List.mem_iff_getElem]
        have hlen_e : ((posList m).eraseIdx i.1).length = (posList m).length - 1 :=
          List.length_eraseIdx_of_lt hi_lt
        by_cases hlt : u < i.1
        · refine ⟨u, by omega, ?_⟩
          rw [List.getElem_eraseIdx]; simp [hlt]
        · refine ⟨u - 1, by omega, ?_⟩
          rw [List.getElem_eraseIdx]
          have hnot : ¬ (u - 1 < i.1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; omega
    rw [hmem_erase, mem_posList]
    unfold dropSurv
    rw [hget]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [Function.update, hqp]

/-- The leave-one-out mask `dropSurv hn i m` deterministically determines all prior flags `F_{<i}`. -/
lemma tuplePrefix_flagVec_of_dropSurv {n r : ℕ} (hn : 0 < n) (i : Fin r)
    (m : Fin (2 * n) → Bool) (hr : (posList m).length = r) :
    tuplePrefix i.1 (Nat.le_of_lt i.2) (flagVec r m) =
      fun j : Fin i.1 => isDupPos (dropSurv hn i m)
        ((posList (dropSurv hn i m)).getD j.1 ⟨0, by omega⟩) := by
  funext j
  have hi_lt : i.1 < (posList m).length := hr.symm ▸ i.2
  have hj_lt : j.1 < (posList m).length := lt_trans j.2 hi_lt
  have hlen_e : (posList (dropSurv hn i m)).length = (posList m).length - 1 := by
    rw [posList_dropSurv hn i m hr, List.length_eraseIdx_of_lt hi_lt]
  have hj_lt_e : j.1 < (posList (dropSurv hn i m)).length := by omega
  have hpos_eq : (posList (dropSurv hn i m)).getD j.1 ⟨0, by omega⟩ = (posList m)[j.1]'hj_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt_e]
    simp only [Option.getD_some, posList_dropSurv hn i m hr, List.getElem_eraseIdx, j.2, ↓reduceDIte]
  have hflag_lhs : tuplePrefix i.1 (Nat.le_of_lt i.2) (flagVec r m) j =
      isDupPos m ((posList m)[j.1]'hj_lt) := by
    unfold tuplePrefix flagVec dupFlags
    have hj_df : j.1 < ((posList m).map (isDupPos m)).length := by simpa using hj_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_df]
    simp
  rw [hflag_lhs, hpos_eq]
  -- Compare isDupPos m T_j and isDupPos (dropSurv hn i m) T_j: T_j - 1 < T_j < T_i!
  have hlt_ji : (posList m)[j.1]'hj_lt < (posList m)[i.1]'hi_lt :=
    (List.pairwise_iff_getElem.mp (pairwise_lt_posList m)) j.1 i.1 hj_lt hi_lt j.2
  have hget_i : (posList m).getD i.1 ⟨0, by omega⟩ = (posList m)[i.1]'hi_lt := by
    simp [List.getD_eq_getElem?_getD, hi_lt]
  unfold isDupPos dropSurv
  rw [hget_i]
  have hne : (⟨((posList m)[j.1]'hj_lt).1 - 1, by omega⟩ : Fin (2 * n)) ≠ (posList m)[i.1]'hi_lt := by
    intro h
    have hv := congrArg Fin.val h
    have : ((posList m)[j.1]'hj_lt).1 < ((posList m)[i.1]'hi_lt).1 := hlt_ji
    dsimp at hv
    omega
  simp [Function.update, hne]

/-- At most one mask in a `dropSurv` fiber has `flagVec r m i = true`. -/
lemma unique_flagged_in_fiber {n r : ℕ} (hn : 0 < n) (i : Fin r)
    {m₁ m₂ : Fin (2 * n) → Bool}
    (hr₁ : (posList m₁).length = r) (hr₂ : (posList m₂).length = r)
    (hdrop : dropSurv hn i m₁ = dropSurv hn i m₂)
    (hf₁ : flagVec r m₁ i = true) (hf₂ : flagVec r m₂ i = true) :
    m₁ = m₂ := by
  have hi₁ : i.1 < (posList m₁).length := hr₁.symm ▸ i.2
  have hi₂ : i.1 < (posList m₂).length := hr₂.symm ▸ i.2
  set p₁ := (posList m₁)[i.1]'hi₁
  set p₂ := (posList m₂)[i.1]'hi₂
  have hdup₁ : isDupPos m₁ p₁ = true := by
    unfold flagVec dupFlags at hf₁
    have hlt : i.1 < ((posList m₁).map (isDupPos m₁)).length := by simpa using hi₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hf₁
    simpa [p₁] using hf₁
  have hdup₂ : isDupPos m₂ p₂ = true := by
    unfold flagVec dupFlags at hf₂
    have hlt : i.1 < ((posList m₂).map (isDupPos m₂)).length := by simpa using hi₂
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hf₂
    simpa [p₂] using hf₂
  unfold isDupPos at hdup₁ hdup₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup₁ hdup₂
  -- Helper: if p = T[i] has p.1 ≥ 1 and m (p - 1) = true, then i > 0 and T[i - 1] = p - 1
  have hprev : ∀ (m : Fin (2 * n) → Bool) (hi : i.1 < (posList m).length),
      1 ≤ ((posList m)[i.1]'hi).1 →
      m ⟨((posList m)[i.1]'hi).1 - 1, by omega⟩ = true →
      0 < i.1 ∧ ∀ hpred : i.1 - 1 < (posList m).length,
        (posList m)[i.1 - 1]'hpred = ⟨((posList m)[i.1]'hi).1 - 1, by omega⟩ := by
    intro m hi hp1 hm_prev
    let prev : Fin (2 * n) := ⟨((posList m)[i.1]'hi).1 - 1, by omega⟩
    have hmem : prev ∈ posList m := (mem_posList m prev).mpr hm_prev
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨u, hu, hu_eq⟩
    have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_posList m)
    have hlt_ui : u < i.1 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have := congrArg Fin.val hu_eq; dsimp [prev] at this; omega
      · have := hpw i.1 u hi hu hgt
        have hv : ((posList m)[u]'hu).1 = ((posList m)[i.1]'hi).1 - 1 := congrArg Fin.val hu_eq
        have : ((posList m)[i.1]'hi).1 < ((posList m)[u]'hu).1 := this
        omega
    have hu_eq_pred : u = i.1 - 1 := by
      by_contra hne
      have hlt_u : u + 1 < i.1 := by omega
      have h1 := hpw u (u + 1) hu (by omega) (by omega)
      have h2 := hpw (u + 1) i.1 (by omega) hi hlt_u
      have hv : ((posList m)[u]'hu).1 = ((posList m)[i.1]'hi).1 - 1 := congrArg Fin.val hu_eq
      have : ((posList m)[u]'hu).1 < ((posList m)[u + 1]'(by omega)).1 := h1
      have : ((posList m)[u + 1]'(by omega)).1 < ((posList m)[i.1]'hi).1 := h2
      omega
    refine ⟨by omega, fun hpred => ?_⟩
    subst hu_eq_pred
    exact hu_eq
  have hp1_ge : 1 ≤ p₁.1 := by omega
  have hp2_ge : 1 ≤ p₂.1 := by omega
  have hpr₁ := hprev m₁ hi₁ hp1_ge hdup₁.2
  have hpr₂ := hprev m₂ hi₂ hp2_ge hdup₂.2
  have hi_pos : 0 < i.1 := hpr₁.1
  -- Both p₁ - 1 and p₂ - 1 equal the (i - 1)-th entry of posList (dropSurv hn i m₁)
  have hlen_e : (posList (dropSurv hn i m₁)).length = r - 1 := by
    rw [posList_dropSurv hn i m₁ hr₁, List.length_eraseIdx_of_lt hi₁, hr₁]
  have hi1_lt : i.1 - 1 < (posList (dropSurv hn i m₁)).length := by omega
  have heq_prev₁ : (posList (dropSurv hn i m₁))[i.1 - 1]'hi1_lt = ⟨p₁.1 - 1, by omega⟩ := by
    have hlt_i : i.1 - 1 < i.1 := by omega
    simp only [posList_dropSurv hn i m₁ hr₁, List.getElem_eraseIdx, hlt_i, ↓reduceDIte]
    exact hpr₁.2 (by omega)
  have heq_prev₂ : (posList (dropSurv hn i m₁))[i.1 - 1]'hi1_lt = ⟨p₂.1 - 1, by omega⟩ := by
    have hlen_e₂ : i.1 - 1 < (posList (dropSurv hn i m₂)).length := by rwa [← hdrop]
    have h1 : (posList (dropSurv hn i m₁))[i.1 - 1]'hi1_lt =
        (posList (dropSurv hn i m₂))[i.1 - 1]'hlen_e₂ := by
      congr 1; rw [hdrop]
    rw [h1]
    have hlt_i : i.1 - 1 < i.1 := by omega
    simp only [posList_dropSurv hn i m₂ hr₂, List.getElem_eraseIdx, hlt_i, ↓reduceDIte]
    exact hpr₂.2 (by omega)
  have hp_eq : p₁ = p₂ := by
    have hsub := congrArg Fin.val (heq_prev₁.symm.trans heq_prev₂)
    dsimp at hsub
    ext; omega
  -- Reconstruct m₁ and m₂ from dropSurv and p₁ = p₂
  have hm₁_p : m₁ p₁ = true := (mem_posList m₁ p₁).mp (List.getElem_mem hi₁)
  have hm₂_p : m₂ p₂ = true := (mem_posList m₂ p₂).mp (List.getElem_mem hi₂)
  have hget₁ : (posList m₁).getD i.1 ⟨0, by omega⟩ = p₁ := by
    simp [p₁, List.getD_eq_getElem?_getD, hi₁]
  have hget₂ : (posList m₂).getD i.1 ⟨0, by omega⟩ = p₂ := by
    simp [p₂, List.getD_eq_getElem?_getD, hi₂]
  funext q
  by_cases hq : q = p₁
  · subst hq; rw [hm₁_p, hp_eq, hm₂_p]
  · have hq2 : q ≠ p₂ := hp_eq ▸ hq
    have h := congrFun hdrop q
    unfold dropSurv at h
    rw [hget₁, hget₂] at h
    simpa [Function.update, hq, hq2] using h

/-- Embedding `candSet x m j` injectively into the `dropSurv` fiber of `m` when `m` is flagged at `i`. -/
lemma card_candSet_le_fiber {n r : ℕ} (hn : 0 < n) (x : Fin n → Bool) (z : List Bool)
    (i : Fin r) (m : Fin (2 * n) → Bool)
    (hm_ret : retain (doubleWord x) m = z)
    (hr : (posList m).length = r)
    (hf : flagVec r m i = true) :
    let hi : i.1 < (posList m).length := hr.symm ▸ i.2
    let j : Fin n := ⟨((posList m)[i.1]'hi).1 / 2, by omega⟩
    candCount x m j ≤
      (Finset.univ.filter fun m₁ : Fin (2 * n) → Bool =>
        retain (doubleWord x) m₁ = z ∧ dropSurv hn i m₁ = dropSurv hn i m).card := by
  intro hi j
  set p := (posList m)[i.1]'hi
  set m' := dropSurv hn i m
  have hdup : isDupPos m p = true := by
    unfold flagVec dupFlags at hf
    have hlt : i.1 < ((posList m).map (isDupPos m)).length := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hf
    simpa [p] using hf
  unfold isDupPos at hdup
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup
  have hp_val : p.1 = 2 * j.1 + 1 := by
    dsimp [j]; omega
  have hget_m : (posList m).getD i.1 ⟨0, by omega⟩ = p := by
    simp [p, List.getD_eq_getElem?_getD, hi]
  -- Define injection pos ↦ Function.update m' pos true
  let φ : Fin (2 * n) → (Fin (2 * n) → Bool) := fun pos => Function.update m' pos true
  have hposList_φ : ∀ pos ∈ candSet x m j, posList (φ pos) = (posList m).set i.1 pos := by
    intro pos hpos
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
    rcases hpos with ⟨hge, hall_false, _⟩
    apply list_eq_of_pairwise_lt_of_mem_iff (pairwise_lt_posList _)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [List.length_set] at ha hb
      rw [List.getElem_set, List.getElem_set]
      have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_posList m)
      split_ifs with h1 h2 h3
      · omega
      · -- a = i, b > i: pos < (posList m)[b]
        have hlt_ib : p < (posList m)[b]'hb := hpw i.1 b hi hb (by omega)
        have hmb : m ((posList m)[b]'hb) = true := (mem_posList m _).mp (List.getElem_mem hb)
        by_contra hnot
        push Not at hnot
        have hfalse := hall_false ((posList m)[b]'hb)
          (by have : p.1 < ((posList m)[b]'hb).1 := hlt_ib; omega)
          (by exact hnot)
        rw [hmb] at hfalse; simp at hfalse
      · -- a < i, b = i: (posList m)[a] < p ≤ pos
        have hlt_ai : (posList m)[a]'ha < p := hpw a i.1 ha hi (by omega)
        exact Fin.lt_def.mpr (by have : ((posList m)[a]'ha).1 < p.1 := hlt_ai; omega)
      · exact hpw a b ha hb hab
    · intro q
      rw [mem_posList]
      have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_posList m)
      have hget_inj : ∀ {a b : ℕ} (ha : a < (posList m).length) (hb : b < (posList m).length),
          (posList m)[a]'ha = (posList m)[b]'hb → a = b := by
        intro a b ha hb hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso; exact ne_of_lt (hpw a b ha hb hlt) hab
        · rfl
        · exfalso; exact ne_of_lt (hpw b a hb ha hgt) hab.symm
      have hmem_set : q ∈ (posList m).set i.1 pos ↔ q = pos ∨ (q ≠ p ∧ q ∈ posList m) := by
        constructor
        · intro hq
          rw [List.mem_iff_getElem] at hq
          rcases hq with ⟨u, hu, rfl⟩
          rw [List.length_set] at hu
          rw [List.getElem_set]
          split_ifs with hui
          · exact Or.inl rfl
          · right
            refine ⟨?_, List.getElem_mem hu⟩
            intro heq
            have := hget_inj hu hi heq
            omega
        · rintro (rfl | ⟨hne, hq⟩)
          · rw [List.mem_iff_getElem]
            exact ⟨i.1, by rw [List.length_set]; exact hi, by rw [List.getElem_set_self]⟩
          · rw [List.mem_iff_getElem] at hq
            rcases hq with ⟨u, hu, rfl⟩
            have hui : u ≠ i.1 := fun h => hne (by subst h; rfl)
            rw [List.mem_iff_getElem]
            exact ⟨u, by rw [List.length_set]; exact hu, by rw [List.getElem_set_ne (Ne.symm hui)]⟩
      rw [hmem_set, mem_posList]
      simp only [φ, m', dropSurv, hget_m]
      by_cases hqp : q = pos
      · subst hqp; simp
      · by_cases hqp0 : q = p
        · subst hqp0; simp [hqp]
        · simp [Function.update, hqp, hqp0]
  have hmem_fiber : ∀ pos ∈ candSet x m j,
      φ pos ∈ Finset.univ.filter fun m₁ : Fin (2 * n) → Bool =>
        retain (doubleWord x) m₁ = z ∧ dropSurv hn i m₁ = dropSurv hn i m := by
    intro pos hpos
    have hpos_list := hposList_φ pos hpos
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
    rcases hpos with ⟨hge, hall_false, hdw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · -- retain (doubleWord x) (φ pos) = z
      rw [← hm_ret]
      change (posList (φ pos)).map (doubleWord x) = (posList m).map (doubleWord x)
      rw [hpos_list, List.map_set]
      have hdw_p : doubleWord x p = x j := rfl
      have hset_self : ((posList m).map (doubleWord x)).set i.1 (doubleWord x pos) =
          (posList m).map (doubleWord x) := by
        apply List.ext_getElem
        · simp
        · intro u h1 h2
          by_cases hui : u = i.1
          · subst hui
            rw [List.getElem_set_self, List.getElem_map, hdw, ← hdw_p]
          · rw [List.getElem_set_ne (Ne.symm hui)]
      exact hset_self
    · -- dropSurv hn i (φ pos) = m'
      unfold dropSurv
      have hi_φ : i.1 < (posList (φ pos)).length := by rw [hpos_list, List.length_set]; exact hi
      have hget_φ : (posList (φ pos)).getD i.1 ⟨0, by omega⟩ = pos := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_φ]
        simp [hpos_list]
      rw [hget_φ]
      change Function.update (Function.update m' pos true) pos false = m'
      funext q
      by_cases hq : q = pos
      · subst q
        simp only [Function.update_self]
        symm
        simp only [m', dropSurv, hget_m]
        by_cases hqp : pos = p
        · subst hqp; simp
        · have hgt : 2 * j.1 + 1 < pos.1 := by
            have hne_val : pos.1 ≠ p.1 := fun hv => hqp (Fin.ext hv)
            omega
          simp [Function.update, hall_false pos hgt le_rfl]
      · simp [Function.update, hq]
  have hinj_on : Set.InjOn φ ↑(candSet x m j) := by
    intro pos₁ h₁ pos₂ h₂ heq
    have hL₁ := hposList_φ pos₁ h₁
    have hL₂ := hposList_φ pos₂ h₂
    have hset_eq : (posList m).set i.1 pos₁ = (posList m).set i.1 pos₂ := by
      rw [← hL₁, ← hL₂, heq]
    have hget := congrArg (fun L : List (Fin (2 * n)) => L.getD i.1 ⟨0, by omega⟩) hset_eq
    have hi_s : i.1 < ((posList m).set i.1 pos₁).length := by rw [List.length_set]; exact hi
    have hi_s2 : i.1 < ((posList m).set i.1 pos₂).length := by rw [List.length_set]; exact hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_s,
      List.getElem?_eq_getElem hi_s2, Option.getD_some, List.getElem_set_self] at hget
    exact hget
  unfold candCount
  calc (candSet x m j).card
      = ((candSet x m j).image φ).card := (Finset.card_image_of_injOn hinj_on).symm
    _ ≤ (Finset.univ.filter fun m₁ : Fin (2 * n) → Bool =>
          retain (doubleWord x) m₁ = z ∧ dropSurv hn i m₁ = dropSurv hn i m).card :=
      Finset.card_le_card fun m₁ hm₁ => by
        rcases Finset.mem_image.mp hm₁ with ⟨pos, hpos, rfl⟩
        exact hmem_fiber pos hpos

/-- Fiber-level entropy lower bound for a fixed `(x, z)` of positive probability:
if `E = {m | retain (doubleWord x) m = z}` is nonempty, then under the uniform distribution on `E`,
`H(dupFlags) ≥ (1 / |E|) ∑_{m ∈ E} ∑_{j : Fin n} 1_{m(2j) ∧ m(2j+1)} log₂(candCount x m j)`. -/
lemma uniform_fiber_ent_ge {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) (z : List Bool)
    (hE_ne : (Finset.univ.filter fun m : Fin (2 * n) → Bool => retain (doubleWord x) m = z).Nonempty) :
    let E := Finset.univ.filter fun m : Fin (2 * n) → Bool => retain (doubleWord x) m = z
    let unifE : (Fin (2 * n) → Bool) → ℝ := fun m => if m ∈ E then (E.card : ℝ)⁻¹ else 0
    (E.card : ℝ)⁻¹ * ∑ m ∈ E, ∑ j : Fin n,
        (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
         then Real.logb 2 (candCount x m j : ℝ) else 0) ≤
      ent unifE dupFlags := by
  intro E unifE
  have hn_pos : 0 < n := hn
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
  have hunif : IsDist unifE := by
    refine ⟨fun m => by unfold unifE; split_ifs <;> positivity, ?_⟩
    unfold unifE
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [hE_pos.ne']
  set r := z.length
  have hlen_E : ∀ m ∈ E, (posList m).length = r := by
    intro m hm
    have hret : retain (doubleWord x) m = z := (Finset.mem_filter.mp hm).2
    have := congrArg List.length hret
    simpa [retain, posList, r] using this
  -- Step 1: ent unifE dupFlags = ent unifE (flagVec r)
  have hent_vec : ent unifE dupFlags = ent unifE (flagVec r) := by
    have hsupp : ∀ m, unifE m ≠ 0 → dupFlags m = List.ofFn (flagVec r m) := by
      intro m hm
      have hmE : m ∈ E := by by_contra h; apply hm; simp [unifE, h]
      apply List.ext_getElem
      · simp [dupFlags, hlen_E m hmE]
      · intro u h1 h2
        simp only [List.getElem_ofFn, flagVec]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        simp
    rw [ent_congr_of_supp unifE dupFlags (fun m => List.ofFn (flagVec r m)) hsupp]
    exact ent_comp_eq_of_injective unifE (flagVec r) List.ofFn_injective
  -- Step 2: Chain rule on Fin r → Bool
  rw [hent_vec, ent_fin_eq_sum_condEnt hunif (flagVec r)]
  -- Step 3: For each i : Fin r, replace F_{<i} by dropSurv hn_pos i and bound each dropSurv-fiber
  have hcoord_ge : ∀ i : Fin r,
      (E.card : ℝ)⁻¹ * ∑ m ∈ E,
          (if flagVec r m i = true then
             Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
           else 0) ≤
        condEnt unifE (fun m => flagVec r m i)
          (fun m => tuplePrefix i.1 (Nat.le_of_lt i.2) (flagVec r m)) := by
    intro i
    let g_i : (Fin (2 * n) → Bool) → (Fin i.1 → Bool) := fun m' j =>
      isDupPos m' ((posList m').getD j.1 ⟨0, by omega⟩)
    have hcongr : condEnt unifE (fun m => flagVec r m i)
          (fun m => tuplePrefix i.1 (Nat.le_of_lt i.2) (flagVec r m)) =
        condEnt unifE (fun m => flagVec r m i) (fun m => g_i (dropSurv hn_pos i m)) := by
      refine condEnt_congr_of_supp unifE _ _ _ _ (fun _ _ => rfl) fun m hm => ?_
      have hmE : m ∈ E := by by_contra h; apply hm; simp [unifE, h]
      exact tuplePrefix_flagVec_of_dropSurv hn_pos i m (hlen_E m hmE)
    rw [hcongr]
    have hcond_le : condEnt unifE (fun m => flagVec r m i) (dropSurv hn_pos i) ≤
        condEnt unifE (fun m => flagVec r m i) (fun m => g_i (dropSurv hn_pos i m)) :=
      condEnt_le_of_comp hunif (fun m => flagVec r m i) (dropSurv hn_pos i) g_i
    refine le_trans ?_ hcond_le
    rw [condEnt_eq_sum_of_subset hunif (fun m => flagVec r m i) (dropSurv hn_pos i)
      Finset.univ (fun _ => Finset.mem_univ _)]
    -- Partition the sum over E by m' = dropSurv hn_pos i m
    have hpart : (E.card : ℝ)⁻¹ * ∑ m ∈ E,
          (if flagVec r m i = true then
             Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
           else 0) =
        ∑ m' : Fin (2 * n) → Bool,
          (E.card : ℝ)⁻¹ * ∑ m ∈ E.filter (fun m => dropSurv hn_pos i m = m'),
            (if flagVec r m i = true then
               Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
             else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      have hfib : (∑ m' : Fin (2 * n) → Bool,
            ∑ m ∈ E.filter (fun m => dropSurv hn_pos i m = m'),
              if flagVec r m i = true then
                Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
              else 0) =
          ∑ m' : Fin (2 * n) → Bool, ∑ m ∈ E,
            if dropSurv hn_pos i m = m' then
              (if flagVec r m i = true then
                Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
               else 0)
            else 0 :=
        Finset.sum_congr rfl fun m' _ => Finset.sum_filter _ _
      rw [hfib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_ite_eq Finset.univ (dropSurv hn_pos i m)]
      simp
    rw [hpart]
    refine Finset.sum_le_sum fun m' _ => ?_
    let F_m' := E.filter (fun m => dropSurv hn_pos i m = m')
    have hlaw_m' : law unifE (dropSurv hn_pos i) m' = (F_m'.card : ℝ) * (E.card : ℝ)⁻¹ := by
      unfold law unifE
      have h1 : (∑ m : Fin (2 * n) → Bool,
            if dropSurv hn_pos i m = m' then (if m ∈ E then (E.card : ℝ)⁻¹ else 0) else 0) =
          ∑ m : Fin (2 * n) → Bool, if m ∈ F_m' then (E.card : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h1 : dropSurv hn_pos i m = m' <;> by_cases h2 : m ∈ E <;>
          simp [F_m', h1, h2]
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    by_cases hex : ∃ m₀ ∈ F_m', flagVec r m₀ i = true
    · rcases hex with ⟨m₀, hm₀F, hf₀⟩
      have hm₀E : m₀ ∈ E := (Finset.mem_filter.mp hm₀F).1
      have hm₀_drop : dropSurv hn_pos i m₀ = m' := (Finset.mem_filter.mp hm₀F).2
      have hF_pos : (0 : ℝ) < (F_m'.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨m₀, hm₀F⟩)
      have hF_ge1 : 1 ≤ F_m'.card := Finset.card_pos.mpr ⟨m₀, hm₀F⟩
      -- Every other m ∈ F_m' has flagVec r m i = false by unique_flagged_in_fiber
      have huniq : ∀ m ∈ F_m', flagVec r m i = true ↔ m = m₀ := by
        intro m hmF
        constructor
        · intro hf
          have hmE := (Finset.mem_filter.mp hmF).1
          have hm_drop := (Finset.mem_filter.mp hmF).2
          exact unique_flagged_in_fiber hn_pos i (hlen_E m hmE) (hlen_E m₀ hm₀E)
            (hm_drop.trans hm₀_drop.symm) hf hf₀
        · rintro rfl; exact hf₀
      have hsum_single : (∑ m ∈ F_m',
            if flagVec r m i = true then
              Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
            else 0) =
          Real.logb 2 (candCount x m₀ ⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ) := by
        have : ∀ m ∈ F_m',
            (if flagVec r m i = true then
              Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
             else 0) =
            if m = m₀ then
              Real.logb 2 (candCount x m₀ ⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
            else 0 := fun m hmF => by
          by_cases heq : m = m₀
          · subst heq; simp [hf₀]
          · have hnf : flagVec r m i ≠ true := fun h => heq ((huniq m hmF).mp h)
            simp [heq, hnf]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' F_m' m₀]
        simp [hm₀F]
      rw [hsum_single, hlaw_m']
      -- Compute law of (fun m => flagVec r m i) under condDist unifE (dropSurv hn_pos i) m'
      have hlaw_true : law (condDist unifE (dropSurv hn_pos i) m') (fun m => flagVec r m i) true =
          1 / (F_m'.card : ℝ) := by
        rw [law_condDist, hlaw_m']
        have hnum : law unifE (fun m => (dropSurv hn_pos i m, flagVec r m i)) (m', true) =
            (E.card : ℝ)⁻¹ := by
          unfold law unifE
          have : ∀ m : Fin (2 * n) → Bool,
              (if (dropSurv hn_pos i m, flagVec r m i) = (m', true) then
                (if m ∈ E then (E.card : ℝ)⁻¹ else 0) else 0) =
              if m = m₀ then (E.card : ℝ)⁻¹ else 0 := by
            intro m
            by_cases hm : m = m₀
            · subst hm; simp [hm₀_drop, hf₀, hm₀E]
            · simp only [hm, ↓reduceIte]
              by_cases hcond : (dropSurv hn_pos i m, flagVec r m i) = (m', true)
              · rcases Prod.mk.inj hcond with ⟨hd, hf⟩
                by_cases hmE : m ∈ E
                · exfalso
                  have hmF : m ∈ F_m' := Finset.mem_filter.mpr ⟨hmE, hd⟩
                  exact hm ((huniq m hmF).mp hf)
                · simp [hmE]
              · simp [hcond]
          simp_rw [this]
          simp
        rw [hnum]
        field_simp
      have hlaw_false : law (condDist unifE (dropSurv hn_pos i) m') (fun m => flagVec r m i) false =
          1 - 1 / (F_m'.card : ℝ) := by
        have hlaw_pos : 0 < law unifE (dropSurv hn_pos i) m' := by
          rw [hlaw_m']; positivity
        have hsum1 := sum_law_eq_one_of_subset (isDist_condDist hunif (dropSurv hn_pos i) hlaw_pos)
          (fun m => flagVec r m i) Finset.univ (fun _ => Finset.mem_univ _)
        rw [Fintype.sum_bool, hlaw_true] at hsum1
        linarith
      have hent_bin : ent (condDist unifE (dropSurv hn_pos i) m') (fun m => flagVec r m i) =
          hBit (1 / (F_m'.card : ℝ)) + hBit (1 - 1 / (F_m'.card : ℝ)) := by
        rw [ent_eq_sum_of_subset _ _ Finset.univ (fun _ => Finset.mem_univ _),
          Fintype.sum_bool, hlaw_true, hlaw_false]
      rw [hent_bin]
      -- Apply logb_div_le_binary_entropy and card_candSet_le_fiber!
      have hbin_ge := logb_div_le_binary_entropy hF_ge1
      have hcand_le : candCount x m₀ ⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ ≤
          F_m'.card := by
        have hi₀ : i.1 < (posList m₀).length := (hlen_E m₀ hm₀E).symm ▸ i.2
        have hget₀ : (posList m₀).getD i.1 ⟨0, by omega⟩ = (posList m₀)[i.1]'hi₀ := by
          simp [List.getD_eq_getElem?_getD, hi₀]
        have hj_eq : (⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : Fin n) =
            ⟨((posList m₀)[i.1]'hi₀).1 / 2, by omega⟩ := by
          ext; dsimp; rw [hget₀]
        rw [hj_eq]
        have hfib_eq : F_m' = Finset.univ.filter fun m₁ : Fin (2 * n) → Bool =>
            retain (doubleWord x) m₁ = z ∧ dropSurv hn_pos i m₁ = dropSurv hn_pos i m₀ := by
          ext m₁
          simp only [F_m', E, Finset.mem_filter, Finset.mem_univ, true_and, hm₀_drop]
        rw [hfib_eq]
        exact card_candSet_le_fiber hn_pos x z i m₀ (Finset.mem_filter.mp hm₀E).2 (hlen_E m₀ hm₀E) hf₀
      have hlog_le : Real.logb 2 (candCount x m₀ ⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ) ≤
          Real.logb 2 (F_m'.card : ℝ) := by
        refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast hcand_le)
        exact Nat.cast_pos.mpr (one_le_candCount x m₀ _)
      have h1 : (E.card : ℝ)⁻¹ * Real.logb 2 (F_m'.card : ℝ) =
          ((F_m'.card : ℝ) * (E.card : ℝ)⁻¹) * (Real.logb 2 (F_m'.card : ℝ) / (F_m'.card : ℝ)) := by
        field_simp
      calc (E.card : ℝ)⁻¹ * Real.logb 2 (candCount x m₀ ⟨((posList m₀).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
          ≤ (E.card : ℝ)⁻¹ * Real.logb 2 (F_m'.card : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hE_pos.le)
        _ = ((F_m'.card : ℝ) * (E.card : ℝ)⁻¹) * (Real.logb 2 (F_m'.card : ℝ) / (F_m'.card : ℝ)) := h1
        _ ≤ ((F_m'.card : ℝ) * (E.card : ℝ)⁻¹) *
              (hBit (1 / (F_m'.card : ℝ)) + hBit (1 - 1 / (F_m'.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hbin_ge (by positivity)
    · -- No flagged mask in F_m': LHS = 0 ≤ RHS
      push Not at hex
      have hzero : (∑ m ∈ F_m',
            if flagVec r m i = true then
              Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
            else 0) = 0 :=
        Finset.sum_eq_zero fun m hmF => by simp [hex m hmF]
      rw [hzero, mul_zero]
      rcases eq_or_lt_of_le (law_nonneg hunif (dropSurv hn_pos i) m') with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le (ent_nonneg (isDist_condDist hunif _ hpos) _)
  -- Step 4: Sum hcoord_ge over i : Fin r and match ∑_{i : Fin r} with ∑_{j : Fin n}
  have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun i _ => hcoord_ge i
  refine le_trans (le_of_eq ?_) hsum_i
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hmE => ?_
  have hlen : (posList m).length = r := hlen_E m hmE
  -- Exact bijection between flagged i : Fin r and surviving pairs j : Fin n!
  have hmatch_j : ∀ j : Fin n,
      (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
       then Real.logb 2 (candCount x m j : ℝ) else 0) =
      ∑ i : Fin r,
        if (posList m).getD i.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ ∧ flagVec r m i = true
        then Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
        else 0 := by
    intro j
    by_cases hpair : m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
    · simp only [hpair, and_self, ↓reduceIte]
      have hmem : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n)) ∈ posList m :=
        (mem_posList m _).mpr hpair.2
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨u, hu, hu_eq⟩
      let i₀ : Fin r := ⟨u, hlen ▸ hu⟩
      have hget₀ : (posList m).getD i₀.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ := by
        simp [i₀, List.getD_eq_getElem?_getD, hu, hu_eq]
      have hf₀ : flagVec r m i₀ = true := by
        unfold flagVec dupFlags
        have hlt : i₀.1 < ((posList m).map (isDupPos m)).length := by simpa [i₀] using hu
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp only [Option.getD_some, List.getElem_map, i₀, hu_eq, isDupPos]
        have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
        simp [hmod, hpair.1]
      have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_posList m)
      have hterm : ∀ i : Fin r,
          (if (posList m).getD i.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ ∧ flagVec r m i = true
           then Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
           else 0) =
          if i = i₀ then Real.logb 2 (candCount x m j : ℝ) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hj_eq : (⟨((posList m).getD i₀.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : Fin n) = j := by
            ext; dsimp; rw [hget₀]; dsimp; omega
          rw [hj_eq]
          simp only [hget₀, hf₀, and_self, ↓reduceIte]
        · have hne_pos : (posList m).getD i.1 ⟨0, by omega⟩ ≠ ⟨2 * j.1 + 1, by omega⟩ := by
            intro heq
            have hi_lt : i.1 < (posList m).length := hlen.symm ▸ i.2
            have hget_i : (posList m).getD i.1 ⟨0, by omega⟩ = (posList m)[i.1]'hi_lt := by
              simp [List.getD_eq_getElem?_getD, hi_lt]
            rw [hget_i, ← hu_eq] at heq
            have hval : i.1 = u := by
              rcases lt_trichotomy i.1 u with hlt | rfl | hgt
              · exfalso; exact ne_of_lt (hpw i.1 u hi_lt hu hlt) heq
              · rfl
              · exfalso; exact ne_of_lt (hpw u i.1 hu hi_lt hgt) heq.symm
            exact hi (Fin.ext hval)
          simp only [hi, hne_pos, false_and, ↓reduceIte]
      simp_rw [hterm]
      simp
    · simp only [hpair, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((posList m).getD i.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ ∧
          flagVec r m i = true) := by
        rintro ⟨hpos, hf⟩
        have hi_lt : i.1 < (posList m).length := hlen.symm ▸ i.2
        have hget_i : (posList m).getD i.1 ⟨0, by omega⟩ = (posList m)[i.1]'hi_lt := by
          simp [List.getD_eq_getElem?_getD, hi_lt]
        rw [hget_i] at hpos
        have hm1 : m ⟨2 * j.1 + 1, by omega⟩ = true := by
          rw [← hpos]; exact (mem_posList m _).mp (List.getElem_mem hi_lt)
        unfold flagVec dupFlags at hf
        have hlt : i.1 < ((posList m).map (isDupPos m)).length := by simpa using hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hf
        simp only [Option.getD_some, List.getElem_map, hpos, isDupPos, Bool.and_eq_true,
          decide_eq_true_eq] at hf
        have hsub : (⟨2 * j.1 + 1 - 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.1, by omega⟩ := by
          ext; simp
        rw [hsub] at hf
        exact hpair ⟨hf.2, hm1⟩
      simp only [hnot, ↓reduceIte]
  simp_rw [hmatch_j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hf : flagVec r m i = true
  · simp only [hf, and_true, ↓reduceIte]
    have hi_lt : i.1 < (posList m).length := hlen.symm ▸ i.2
    have hget_i : (posList m).getD i.1 ⟨0, by omega⟩ = (posList m)[i.1]'hi_lt := by
      simp [List.getD_eq_getElem?_getD, hi_lt]
    have hodd : ((posList m).getD i.1 ⟨0, by omega⟩).1 % 2 = 1 := by
      unfold flagVec dupFlags at hf
      have hlt : i.1 < ((posList m).map (isDupPos m)).length := by simpa using hi_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hf
      simp only [Option.getD_some, List.getElem_map, isDupPos, Bool.and_eq_true,
        decide_eq_true_eq] at hf
      rw [hget_i]; exact hf.1
    let j₀ : Fin n := ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩
    have hterm : ∀ j : Fin n,
        (if (posList m).getD i.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩
         then Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
         else 0) =
        if j = j₀ then
          Real.logb 2 (candCount x m ⟨((posList m).getD i.1 ⟨0, by omega⟩).1 / 2, by omega⟩ : ℝ)
        else 0 := fun j => by
      have hiff : (posList m).getD i.1 ⟨0, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ ↔ j = j₀ := by
        constructor
        · intro h
          have hv : ((posList m).getD i.1 ⟨0, by omega⟩).1 = 2 * j.1 + 1 := congrArg Fin.val h
          ext; dsimp [j₀]; omega
        · rintro rfl
          ext; dsimp [j₀]; omega
      simp only [hiff]
    simp_rw [hterm]
    simp
  · simp [hf]

/-! ### Part 4: Assembly of Sharpened Lemma 12 (`SI-06c`) -/

/-- Complete proof of `SI-06c` (Sharpened Zhang–Yang Lemma 12 with `4e²`). -/
theorem duplication_loss_proof : DuplicationLossProp := by
  intro n hn s hs P hP
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set p := 2 * s - s ^ 2
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  -- Build the coupled finite probability space Ω = (X, M)
  let Ω := (Fin n → Bool) × (Fin (2 * n) → Bool)
  let μ : Ω → ℝ := fun xm => P xm.1 * maskWeight s xm.2
  have hμ : IsDist μ := by
    refine ⟨fun xm => mul_nonneg (hP.1 xm.1) (maskWeight_nonneg hs_mem xm.2), ?_⟩
    change ∑ xm : (Fin n → Bool) × (Fin (2 * n) → Bool), P xm.1 * maskWeight s xm.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_maskWeight, mul_one]
    exact hP.2
  let X : Ω → (Fin n → Bool) := Prod.fst
  let Z : Ω → List Bool := fun xm => retain (doubleWord xm.1) xm.2
  let F : Ω → List Bool := fun xm => dupFlags xm.2
  let Y : Ω → List Bool := fun xm => retain xm.1 (pairMask xm.2)
  -- Step 1: Identify I(X; Y) = mutualInfo n p P and I(X; Z) = mutualInfo (2*n) s (doubleDist P)
  have hmi_Y : mutualInfo n p P = mutInfo μ X Y := by
    rw [mutualInfo_eq_mutInfo hp_mem hP]
    refine mutInfo_eq_of_joint_law_eq _ _ _ _ _ _ fun x y => ?_
    rw [law_bdcJoint_XY]
    unfold law μ X Y delKernel
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : Fin n → Bool,
        (∑ m : Fin (2 * n) → Bool,
          if (x', retain x' (pairMask m)) = (x, y) then P x' * maskWeight s m else 0) =
        if x' = x then
          P x' * ∑ pm : Fin n → Bool, if retain x' pm = y then maskWeight p pm else 0
        else 0 := by
      intro x'
      by_cases hxx : x' = x
      · subst hxx
        simp only [↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
        have hgroup : ∀ pm : Fin n → Bool,
            P x' * (if retain x' pm = y then maskWeight p pm else 0) =
              ∑ m : Fin (2 * n) → Bool,
                if pairMask m = pm then
                  (if retain x' (pairMask m) = y then P x' * maskWeight s m else 0)
                else 0 := by
          intro pm
          by_cases hret : retain x' pm = y
          · simp only [hret, ↓reduceIte, p, ← sum_maskWeight_pairMask n s pm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hpm : pairMask m = pm
            · simp only [hpm, ↓reduceIte, hret]
            · simp [hpm]
          · simp only [hret, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun m _ => ?_
            by_cases hpm : pairMask m = pm
            · simp [hpm, hret]
            · simp [hpm]
        simp_rw [hgroup]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_ite_eq Finset.univ (pairMask m)]
          simp
      · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
    simp_rw [h1]
    simp
  have hmi_Z : mutualInfo (2 * n) s (doubleDist P) = mutInfo μ X Z := by
    rw [mutualInfo_eq_mutInfo hs_mem (isDist_doubleDist hP),
      ← mutInfo_comp_left_eq_of_injective μ X Z doubleWord_injective]
    refine mutInfo_eq_of_joint_law_eq _ _ _ _ _ _ fun w z => ?_
    rw [law_bdcJoint_XY]
    unfold law μ X Z delKernel doubleDist
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hdw : doubleWord x = w
    · subst hdw
      simp only [↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    · simp only [hdw, ↓reduceIte, zero_mul, Prod.mk.injEq, false_and, Finset.sum_const_zero]
  -- Step 2: Y = stripFlagged Z F implies I(X; Y) - I(X; Z) ≤ H(F | Z) - H(F | X, Z)
  have hdiff_le : mutInfo μ X Y - mutInfo μ X Z ≤
      condEnt μ F Z - condEnt μ F (fun ω => (X ω, Z ω)) := by
    have hY_eq : Y = fun ω => stripFlagged (F ω, Z ω).2 (F ω, Z ω).1 := by
      funext ω; exact (stripFlagged_retain_doubleWord ω.1 ω.2).symm
    have hdpi : mutInfo μ X Y ≤ mutInfo μ X (fun ω => (F ω, Z ω)) := by
      rw [hY_eq]
      exact mutInfo_comp_right_le hμ X (fun ω => (F ω, Z ω)) (fun fz => stripFlagged fz.2 fz.1)
    rw [mutInfo_pair_right] at hdpi
    linarith
  -- Step 3: Upper bound H(F | Z) ≤ n * s^2 * logb 2 (2 * exp 1 / s)
  have hFZ_le : condEnt μ F Z ≤ (n : ℝ) * s ^ 2 * Real.logb 2 (2 * Real.exp 1 / s) := by
    let R : Ω → ℕ := fun ω => (Z ω).length
    have hle_R : condEnt μ F Z ≤ condEnt μ F R := condEnt_le_of_comp hμ F Z List.length
    have hR_mem : ∀ ω : Ω, R ω ∈ Finset.range (2 * n + 1) := fun ω =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (length_retain_le (doubleWord ω.1) ω.2))
    rw [condEnt_eq_sum_of_subset hμ F R (Finset.range (2 * n + 1)) hR_mem] at hle_R
    set a := s / 2
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := by simp only [a]; linarith
    have h1ma : 0 < 1 - a := sub_pos.mpr ha1
    -- Bound each fiber ent (condDist μ R r) F by cross-entropy against Bern(a)^r
    have hfiber_cross : ∀ r ∈ Finset.range (2 * n + 1),
        law μ R r * ent (condDist μ R r) F ≤
          (∑ ω : Ω, if R ω = r then μ ω * ((F ω).count true : ℝ) else 0) * (-Real.logb 2 a) +
          (∑ ω : Ω, if R ω = r then μ ω * (((R ω : ℝ) - ((F ω).count true : ℝ))) else 0) *
            (-Real.logb 2 (1 - a)) := by
      intro r _
      rcases eq_or_lt_of_le (law_nonneg hμ R r) with hr0 | hr_pos
      · have hzero : ∀ ω : Ω, R ω = r → μ ω = 0 := by
          intro ω hRω
          by_contra hne
          have hpos : 0 < μ ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hne)
          have hle_law : μ ω ≤ law μ R r := by
            unfold law
            calc μ ω = (if R ω = r then μ ω else 0) := by simp [hRω]
              _ ≤ ∑ ω' : Ω, if R ω' = r then μ ω' else 0 :=
                Finset.single_le_sum (f := fun ω' => if R ω' = r then μ ω' else 0)
                  (fun ω' _ => by split_ifs <;> [exact hμ.1 ω'; exact le_rfl])
                  (Finset.mem_univ ω)
          linarith
        have hs1' : (∑ ω : Ω, if R ω = r then μ ω * ((F ω).count true : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun ω _ => by
            by_cases h : R ω = r
            · simp [h, hzero ω h]
            · simp [h]
        have hs2' : (∑ ω : Ω, if R ω = r then μ ω * (((R ω : ℝ) - ((F ω).count true : ℝ))) else 0) = 0 :=
          Finset.sum_eq_zero fun ω _ => by
            by_cases h : R ω = r
            · simp [h, hzero ω h]
            · simp [h]
        rw [← hr0, zero_mul, hs1', hs2', zero_mul, zero_mul, add_zero]
      · have hν : IsDist (condDist μ R r) := isDist_condDist hμ R hr_pos
        have hsupp_F : ∀ ω, condDist μ R r ω ≠ 0 → F ω ∈ wordsOfLen r := by
          intro ω hne
          have hRω : R ω = r := by by_contra h; apply hne; simp [condDist, h]
          rw [mem_wordsOfLen]
          simpa [F, R, Z, retain, dupFlags, posList] using hRω
        have hzero_F : ∀ f, f ∉ wordsOfLen r → law (condDist μ R r) F f = 0 := by
          intro f hf
          unfold law
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases hFω : F ω = f
          · by_cases h0 : condDist μ R r ω = 0
            · simp [hFω, h0]
            · exact False.elim (hf (hFω ▸ hsupp_F ω h0))
          · simp [hFω]
        let u := Finset.univ.image F ∪ wordsOfLen r
        have hent_eq : ent (condDist μ R r) F = ∑ f ∈ wordsOfLen r, hBit (law (condDist μ R r) F f) := by
          rw [ent_eq_sum_of_subset _ F u
            (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem F (Finset.mem_univ ω)))]
          symm
          exact Finset.sum_subset Finset.subset_union_right fun f _ hf => by
            rw [hzero_F f hf, hBit_zero]
        have hsum_eq : ∑ f ∈ wordsOfLen r, law (condDist μ R r) F f = 1 := by
          have hu := sum_law_eq_one_of_subset hν F u
            (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem F (Finset.mem_univ ω)))
          rw [← hu]
          exact Finset.sum_subset Finset.subset_union_right fun f _ hf => hzero_F f hf
        let q_r : List Bool → ℝ := fun f => a ^ (f.count true) * (1 - a) ^ (r - f.count true)
        have hq_pos : ∀ f, 0 < q_r f := fun f => mul_pos (pow_pos ha0 _) (pow_pos h1ma _)
        have hcross := sum_hBit_le_crossEnt (wordsOfLen r) (law (condDist μ R r) F) q_r
          (fun f _ => law_nonneg hν F f)
          (fun f _ => (hq_pos f).le)
          (fun f _ _ => (hq_pos f).ne')
          (by rw [hsum_eq, sum_bernoulli_wordsOfLen])
        rw [← hent_eq] at hcross
        -- Expand cross-entropy explicitly
        have hexp : (∑ f ∈ wordsOfLen r, -law (condDist μ R r) F f * Real.logb 2 (q_r f)) =
            (∑ f ∈ wordsOfLen r, law (condDist μ R r) F f * (f.count true : ℝ)) * (-Real.logb 2 a) +
            (∑ f ∈ wordsOfLen r, law (condDist μ R r) F f * ((r : ℝ) - (f.count true : ℝ))) *
              (-Real.logb 2 (1 - a)) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f hf => ?_
          have hlen : f.length = r := mem_wordsOfLen.mp hf
          have hcle : f.count true ≤ r := hlen ▸ List.count_le_length
          have hlogq : Real.logb 2 (q_r f) =
              (f.count true : ℝ) * Real.logb 2 a + ((r : ℝ) - (f.count true : ℝ)) * Real.logb 2 (1 - a) := by
            unfold q_r
            rw [Real.logb_mul (pow_pos ha0 _).ne' (pow_pos h1ma _).ne',
              Real.logb_pow, Real.logb_pow, Nat.cast_sub hcle]
          rw [hlogq]; ring
        rw [hexp] at hcross
        -- Convert sums over wordsOfLen r back to sums over Ω
        have hsum_expect : ∀ g : List Bool → ℝ,
            law μ R r * (∑ f ∈ wordsOfLen r, law (condDist μ R r) F f * g f) =
              ∑ ω : Ω, if R ω = r then μ ω * g (F ω) else 0 := by
          intro g
          have hu_sum : (∑ f ∈ wordsOfLen r, law (condDist μ R r) F f * g f) =
              ∑ f ∈ u, law (condDist μ R r) F f * g f :=
            Finset.sum_subset Finset.subset_union_right fun f _ hf => by
              rw [hzero_F f hf, zero_mul]
          rw [hu_sum, sum_law_mul (condDist μ R r) F u
            (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem F (Finset.mem_univ ω))) g,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          unfold condDist
          by_cases hRω : R ω = r
          · simp only [hRω, ↓reduceIte]
            field_simp [hr_pos.ne']
          · simp [hRω]
        have hmul := mul_le_mul_of_nonneg_left hcross hr_pos.le
        rw [mul_add, ← mul_assoc, ← mul_assoc, hsum_expect (fun f => (f.count true : ℝ)),
          hsum_expect (fun f => (r : ℝ) - (f.count true : ℝ))] at hmul
        have hcongr2 : (∑ ω : Ω, if R ω = r then μ ω * ((r : ℝ) - ((F ω).count true : ℝ)) else 0) =
            ∑ ω : Ω, if R ω = r then μ ω * (((R ω : ℝ) - ((F ω).count true : ℝ))) else 0 :=
          Finset.sum_congr rfl fun ω _ => by by_cases h : R ω = r <;> simp [h]
        rwa [hcongr2] at hmul
    -- Sum hfiber_cross over r ∈ Finset.range (2*n + 1)
    have hsum_cross := Finset.sum_le_sum hfiber_cross
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_cross
    have htot1 : (∑ r ∈ Finset.range (2 * n + 1),
          ∑ ω : Ω, if R ω = r then μ ω * ((F ω).count true : ℝ) else 0) = (n : ℝ) * s ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ ω : Ω,
          (∑ r ∈ Finset.range (2 * n + 1), if R ω = r then μ ω * ((F ω).count true : ℝ) else 0) =
            μ ω * ((F ω).count true : ℝ) := fun ω => by
        rw [Finset.sum_ite_eq (Finset.range (2 * n + 1)) (R ω)]
        simp [hR_mem ω]
      simp_rw [h1]
      unfold μ F
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_maskWeight_count_dupFlags, ← Finset.sum_mul,
        hP.2, one_mul]
    have htot2 : (∑ r ∈ Finset.range (2 * n + 1),
          ∑ ω : Ω, if R ω = r then μ ω * (((R ω : ℝ) - ((F ω).count true : ℝ))) else 0) =
        2 * (n : ℝ) * s - (n : ℝ) * s ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ ω : Ω,
          (∑ r ∈ Finset.range (2 * n + 1),
            if R ω = r then μ ω * (((R ω : ℝ) - ((F ω).count true : ℝ))) else 0) =
            μ ω * (R ω : ℝ) - μ ω * ((F ω).count true : ℝ) := fun ω => by
        rw [Finset.sum_ite_eq (Finset.range (2 * n + 1)) (R ω)]
        simp only [hR_mem ω, ↓reduceIte]
        ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hER : (∑ ω : Ω, μ ω * (R ω : ℝ)) = 2 * (n : ℝ) * s := by
        unfold μ R Z
        rw [Fintype.sum_prod_type]
        have hlen : ∀ (x : Fin n → Bool) (m : Fin (2 * n) → Bool),
            ((retain (doubleWord x) m).length : ℝ) = (maskCount m : ℝ) :=
          fun x m => by rw [length_retain_eq_maskCount]
        simp_rw [hlen, mul_assoc, ← Finset.mul_sum, sum_maskWeight_maskCount, Nat.cast_mul,
          Nat.cast_ofNat, ← Finset.sum_mul, hP.2, one_mul]
        ring
      have hEF : (∑ ω : Ω, μ ω * ((F ω).count true : ℝ)) = (n : ℝ) * s ^ 2 := by
        unfold μ F
        rw [Fintype.sum_prod_type]
        simp_rw [mul_assoc, ← Finset.mul_sum, sum_maskWeight_count_dupFlags, ← Finset.sum_mul,
          hP.2, one_mul]
      rw [hER, hEF]
    rw [htot1, htot2] at hsum_cross
    -- Combine with binary_entropy_le_mul_logb at a = s / 2
    have hbin := binary_entropy_le_mul_logb ha0 ha1
    have hident : (n : ℝ) * s ^ 2 * (-Real.logb 2 a) +
        (2 * (n : ℝ) * s - (n : ℝ) * s ^ 2) * (-Real.logb 2 (1 - a)) =
        2 * (n : ℝ) * s * (hBit a + hBit (1 - a)) := by
      unfold hBit; simp only [a]; ring
    have hrhs_id : 2 * (n : ℝ) * s * (a * Real.logb 2 (Real.exp 1 / a)) =
        (n : ℝ) * s ^ 2 * Real.logb 2 (2 * Real.exp 1 / s) := by
      have hdiv : Real.exp 1 / a = 2 * Real.exp 1 / s := by simp only [a]; field_simp
      rw [hdiv]; simp only [a]; ring
    have hmul_bin := mul_le_mul_of_nonneg_left hbin (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * s)
    linarith
  -- Step 4: Lower bound H(F | X, Z) ≥ n * s^2 * logb 2 (2 / (exp 1 * (4s + 2/n)))
  have hFXZ_ge : (n : ℝ) * s ^ 2 * Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) ≤
      condEnt μ F (fun ω => (X ω, Z ω)) := by
    let sXZ := (Finset.univ : Finset (Fin n → Bool)) ×ˢ wordsUpTo (2 * n)
    have hsXZ : ∀ ω : Ω, (X ω, Z ω) ∈ sXZ := fun ω =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, retain_mem_wordsUpTo _ _⟩
    rw [condEnt_eq_sum_of_subset hμ F (fun ω => (X ω, Z ω)) sXZ hsXZ, Finset.sum_product]
    -- For each (x, z), identify condDist μ (X, Z) (x, z) with unifE on E(x, z)
    have hfiber_ge : ∀ x : Fin n → Bool, ∀ z ∈ wordsUpTo (2 * n),
        (∑ m : Fin (2 * n) → Bool,
          if retain (doubleWord x) m = z then
            P x * maskWeight s m * ∑ j : Fin n,
              (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
               then Real.logb 2 (candCount x m j : ℝ) else 0)
          else 0) ≤
        law μ (fun ω => (X ω, Z ω)) (x, z) * ent (condDist μ (fun ω => (X ω, Z ω)) (x, z)) F := by
      intro x z _
      let E := Finset.univ.filter fun m : Fin (2 * n) → Bool => retain (doubleWord x) m = z
      -- Constant mask weight on E: maskWeight s m = s ^ z.length * (1 - s) ^ (2*n - z.length)
      have hwt_const : ∀ m ∈ E,
          maskWeight s m = s ^ z.length * (1 - s) ^ (2 * n - z.length) := by
        intro m hm
        have hret : retain (doubleWord x) m = z := (Finset.mem_filter.mp hm).2
        have hcnt : maskCount m = z.length := by
          rw [← length_retain_eq_maskCount (doubleWord x) m, hret]
        unfold maskWeight
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hc1 : (Finset.univ.filter fun i : Fin (2 * n) => m i = true).card = z.length := hcnt
        have hc2 : (Finset.univ.filter fun i : Fin (2 * n) => ¬ m i = true).card = 2 * n - z.length := by
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * n)))) (p := fun i => m i = true)
          rw [Finset.card_univ, Fintype.card_fin, hc1] at hsum
          omega
        rw [hc1, hc2]
      set c := s ^ z.length * (1 - s) ^ (2 * n - z.length)
      have hc_pos : 0 < c := mul_pos (pow_pos hs0 _) (pow_pos (sub_pos.mpr hs1) _)
      have hlaw_xz : law μ (fun ω => (X ω, Z ω)) (x, z) = P x * c * (E.card : ℝ) := by
        unfold law μ X Z
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x' : Fin n → Bool,
            (∑ m : Fin (2 * n) → Bool,
              if (x', retain (doubleWord x') m) = (x, z) then P x' * maskWeight s m else 0) =
            if x' = x then ∑ m ∈ E, P x' * c else 0 := by
          intro x'
          by_cases hxx : x' = x
          · subst hxx
            simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hwt_const m hm]
          · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
        simp_rw [h1]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      by_cases hpos : 0 < P x ∧ E.Nonempty
      · rcases hpos with ⟨hPx_pos, hE_ne⟩
        have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
        let unifE : (Fin (2 * n) → Bool) → ℝ := fun m => if m ∈ E then (E.card : ℝ)⁻¹ else 0
        have hent_eq : ent (condDist μ (fun ω => (X ω, Z ω)) (x, z)) F = ent unifE dupFlags := by
          refine ent_eq_of_law_eq _ _ _ _ fun fl => ?_
          rw [law_condDist, hlaw_xz]
          unfold law μ X Z F unifE
          rw [Fintype.sum_prod_type]
          have h1 : ∀ x' : Fin n → Bool,
              (∑ m : Fin (2 * n) → Bool,
                if ((x', retain (doubleWord x') m), dupFlags m) = ((x, z), fl)
                then P x' * maskWeight s m else 0) =
              if x' = x then
                (P x' * c) * ∑ m : Fin (2 * n) → Bool,
                  if dupFlags m = fl then (if m ∈ E then 1 else 0) else 0
              else 0 := by
            intro x'
            by_cases hxx : x' = x
            · subst hxx
              simp only [↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hmE : m ∈ E
              · have hret : retain (doubleWord x') m = z := (Finset.mem_filter.mp hmE).2
                by_cases hfl : dupFlags m = fl
                · simp only [hret, hfl, hmE, and_self, ↓reduceIte, mul_one, hwt_const m hmE]
                · simp [hret, hfl]
              · have hret : retain (doubleWord x') m ≠ z := fun h =>
                  hmE (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
                simp [hret, hmE]
            · simp only [hxx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hrhs : (∑ m : Fin (2 * n) → Bool,
                if dupFlags m = fl then (if m ∈ E then (E.card : ℝ)⁻¹ else 0) else 0) =
              (E.card : ℝ)⁻¹ * ∑ m : Fin (2 * n) → Bool,
                if dupFlags m = fl then (if m ∈ E then 1 else 0) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
          rw [hrhs]
          field_simp [hPx_pos.ne', hc_pos.ne', hE_pos.ne']
        rw [hent_eq, hlaw_xz]
        have hfib := uniform_fiber_ent_ge hn x z hE_ne
        have hmul := mul_le_mul_of_nonneg_left hfib (by positivity : (0 : ℝ) ≤ P x * c * (E.card : ℝ))
        have hlhs_eq : (∑ m : Fin (2 * n) → Bool,
              if retain (doubleWord x) m = z then
                P x * maskWeight s m * ∑ j : Fin n,
                  (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
                   then Real.logb 2 (candCount x m j : ℝ) else 0)
              else 0) =
            P x * c * (E.card : ℝ) *
              ((E.card : ℝ)⁻¹ * ∑ m ∈ E, ∑ j : Fin n,
                if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
                then Real.logb 2 (candCount x m j : ℝ) else 0) := by
          rw [← Finset.sum_filter]
          have hcanc : P x * c * (E.card : ℝ) * (E.card : ℝ)⁻¹ = P x * c := by
            field_simp [hE_pos.ne']
          rw [← mul_assoc, hcanc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => by rw [hwt_const m hm]
        linarith
      · -- Either P x = 0 or E = ∅: LHS = 0 and RHS = 0
        have hlhs0 : (∑ m : Fin (2 * n) → Bool,
              if retain (doubleWord x) m = z then
                P x * maskWeight s m * ∑ j : Fin n,
                  (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
                   then Real.logb 2 (candCount x m j : ℝ) else 0)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hret : retain (doubleWord x) m = z
          · have hPx0 : P x = 0 := by
              by_contra hne
              exact hpos ⟨lt_of_le_of_ne (hP.1 x) (Ne.symm hne),
                ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hret⟩⟩⟩
            simp [hret, hPx0]
          · simp [hret]
        have hrhs0 : law μ (fun ω => (X ω, Z ω)) (x, z) = 0 := by
          rw [hlaw_xz]
          by_cases hE_ne : E.Nonempty
          · have hPx0 : P x = 0 := by
              by_contra hne
              exact hpos ⟨lt_of_le_of_ne (hP.1 x) (Ne.symm hne), hE_ne⟩
            simp [hPx0]
          · rw [Finset.not_nonempty_iff_eq_empty] at hE_ne
            simp [hE_ne]
        rw [hlhs0, hrhs0, zero_mul]
    have hsum_xz := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool))) fun x _ =>
      Finset.sum_le_sum fun z hz => hfiber_ge x z hz
    -- Simplify LHS double sum over x and z ∈ wordsUpTo (2 * n)
    have hlhs_simp : (∑ x : Fin n → Bool, ∑ z ∈ wordsUpTo (2 * n),
          ∑ m : Fin (2 * n) → Bool,
            if retain (doubleWord x) m = z then
              P x * maskWeight s m * ∑ j : Fin n,
                (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
                 then Real.logb 2 (candCount x m j : ℝ) else 0)
            else 0) =
        ∑ x : Fin n → Bool, P x *
          (s ^ 2 * ∑ j : Fin n, ∑ m : Fin (2 * n) → Bool,
            maskWeight s m * Real.logb 2 (candCount x m j : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      have h1 : ∀ m : Fin (2 * n) → Bool,
          (∑ z ∈ wordsUpTo (2 * n),
            if retain (doubleWord x) m = z then
              P x * maskWeight s m * ∑ j : Fin n,
                (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
                 then Real.logb 2 (candCount x m j : ℝ) else 0)
            else 0) =
          P x * ∑ j : Fin n,
            (if m ⟨2 * j.1, by omega⟩ = true ∧ m ⟨2 * j.1 + 1, by omega⟩ = true
             then maskWeight s m * Real.logb 2 (candCount x m j : ℝ) else 0) := by
        intro m
        rw [Finset.sum_ite_eq (wordsUpTo (2 * n)) (retain (doubleWord x) m)]
        simp only [retain_mem_wordsUpTo, ↓reduceIte, mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact sum_maskWeight_pair_mul s j (fun m => Real.logb 2 (candCount x m j : ℝ))
        (fun m₁ m₂ h => by unfold candCount; rw [candSet_congr_gt x j h])
    rw [hlhs_simp] at hsum_xz
    -- Apply expected_logb_candCount_ge for each x : Fin n → Bool!
    have hlow : (n : ℝ) * s ^ 2 * Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) ≤
        ∑ x : Fin n → Bool, P x *
          (s ^ 2 * ∑ j : Fin n, ∑ m : Fin (2 * n) → Bool,
            maskWeight s m * Real.logb 2 (candCount x m j : ℝ)) := by
      have hconst : (n : ℝ) * s ^ 2 * Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) =
          ∑ x : Fin n → Bool, P x *
            ((n : ℝ) * s ^ 2 * Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ))))) := by
        rw [← Finset.sum_mul, hP.2, one_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP.1 x)
      have hcand := expected_logb_candCount_ge hn hs x
      have hmul := mul_le_mul_of_nonneg_left hcand (by positivity : (0 : ℝ) ≤ (n : ℝ) * s ^ 2)
      have hrhs_eq : (n : ℝ) * s ^ 2 *
          ((1 / (n : ℝ)) * ∑ j : Fin n, ∑ m : Fin (2 * n) → Bool,
            maskWeight s m * Real.logb 2 (candCount x m j : ℝ)) =
          s ^ 2 * ∑ j : Fin n, ∑ m : Fin (2 * n) → Bool,
            maskWeight s m * Real.logb 2 (candCount x m j : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  -- Step 5: Combine Steps 1–4 and cancel log₂(1 / s) identically!
  have hlog_comb :
      Real.logb 2 (2 * Real.exp 1 / s) - Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) =
        Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)) := by
    have ha : 0 < 2 * Real.exp 1 / s := by positivity
    have hb : 0 < 2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ))) := by positivity
    rw [← Real.logb_div ha.ne' hb.ne']
    congr 1
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    have hα : 4 * s + 2 / (n : ℝ) ≠ 0 := by positivity
    field_simp [hs0.ne', hn_pos.ne', (Real.exp_pos 1).ne', hα]
    rw [show Real.exp 1 ^ 2 = Real.exp 1 * Real.exp 1 by ring, hexp2]
  have hfinal : (n : ℝ) * s ^ 2 * Real.logb 2 (2 * Real.exp 1 / s) -
      (n : ℝ) * s ^ 2 * Real.logb 2 (2 / (Real.exp 1 * (4 * s + 2 / (n : ℝ)))) =
      (n : ℝ) * s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)) := by
    rw [← mul_sub, hlog_comb]
  rw [hmi_Y, hmi_Z]
  linarith

end ShannonInvestigations.HighDeletionLimit
