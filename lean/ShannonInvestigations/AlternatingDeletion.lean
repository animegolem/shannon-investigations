import ShannonInvestigations.Statements.AlternatingDeletionStatement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of SI-05: Alternating Signs Maximize Clipped Range After Independent Deletions

Zero-`sorry`, `-DwarningAsError=true` Lean 4.34.1 proof of:
- `SI-05a` (`mask_strip_identity_verified`): equality of the direct sum over `2^n` masks and `1ᵀ K_w 1`,
- `SI-05b` (`strict_fold_gain_verified`): strict increase of `L_m` under any strict interior fold (`m ≥ 2`),
- `SI-05c` (`alternating_unique_max_verified`): unique optimality of alternating words for every `m ≥ 2`,
- `SI-05d` (`expected_range_unique_min_verified`): unique minimization of `E[D_w]` for every `0 < r < 1`.

All linear algebra uses the unnormalized rational orthogonal basis `E_i = e_i + e_{m-1-i}`,
`O_i = e_i - e_{m-1-i}` and elementary polynomial factorization (no `Real.sqrt`, `sinh`, or `cosh`).
-/

namespace ShannonInvestigations.AlternatingDeletion

open scoped BigOperators

/-! ### Part 0: Matrix Algebra Helpers and Mask-to-Strip Identity (`SI-05a`) -/

private lemma matMul_assoc {m : ℕ} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma matId_mul {m : ℕ} (A : Mat m) : matMul (matId m) A = A := by
  funext i j
  simp [matMul, matId]

private lemma mul_matId {m : ℕ} (A : Mat m) : matMul A (matId m) = A := by
  funext i j
  simp [matMul, matId]

private lemma stripMat_append (m : ℕ) (a c : ℝ) (u v : List Bool) :
    stripMat m a c (u ++ v) = matMul (stripMat m a c u) (stripMat m a c v) := by
  induction u with
  | nil => simp [stripMat, matId_mul]
  | cons s rest ih =>
    simp only [List.cons_append, stripMat, ih, matMul_assoc]

private def flipWord (w : List Bool) : List Bool :=
  w.map (fun s => !s)

private lemma flipWord_length (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord]

private lemma flipWord_append (u v : List Bool) :
    flipWord (u ++ v) = flipWord u ++ flipWord v := by
  simp [flipWord]

private def revIdx {m : ℕ} (i : Fin m) : Fin m :=
  ⟨m - 1 - i.1, by omega⟩

private lemma revIdx_involutive {m : ℕ} (i : Fin m) : revIdx (revIdx i) = i := by
  ext; simp only [revIdx]; omega

private lemma revIdx_injective {m : ℕ} : Function.Injective (@revIdx m) := by
  intro i j h
  have := congrArg revIdx h
  simpa [revIdx_involutive] using this

private def revEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := revIdx
  invFun := revIdx
  left_inv := revIdx_involutive
  right_inv := revIdx_involutive

private def revMat {m : ℕ} (M : Mat m) : Mat m :=
  fun i j => M (revIdx i) (revIdx j)

private lemma revMat_matId (m : ℕ) : revMat (matId m) = matId m := by
  funext i j
  simp only [revMat, matId]
  by_cases h : i = j
  · subst h; simp
  · have h' : revIdx i ≠ revIdx j := fun heq => h (revIdx_injective heq)
    simp [h, h']

private lemma revMat_matMul {m : ℕ} (M N : Mat m) :
    revMat (matMul M N) = matMul (revMat M) (revMat N) := by
  funext i j
  simp only [revMat, matMul]
  exact (Equiv.sum_comp (revEquiv m) (fun k => M (revIdx i) k * N k (revIdx j))).symm

private lemma revMat_stepMat (m : ℕ) (a c : ℝ) (s : Bool) :
    revMat (stepMat m a c s) = stepMat m a c (!s) := by
  funext i j
  simp only [revMat, stepMat, revIdx]
  have h1 : (⟨m - 1 - i.1, by omega⟩ : Fin m) = ⟨m - 1 - j.1, by omega⟩ ↔ i = j := by
    constructor
    · intro h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; subst h; rfl
  have h2 : m - 1 - i.1 + 1 = m - 1 - j.1 ↔ j.1 + 1 = i.1 := by omega
  have h3 : m - 1 - j.1 + 1 = m - 1 - i.1 ↔ i.1 + 1 = j.1 := by omega
  cases s <;> simp [h1, h2, h3]

private lemma stripMat_flipWord (m : ℕ) (a c : ℝ) (w : List Bool) :
    stripMat m a c (flipWord w) = revMat (stripMat m a c w) := by
  induction w with
  | nil => simp [flipWord, stripMat, revMat_matId]
  | cons s rest ih =>
    simp only [flipWord, List.map_cons, stripMat, revMat_matMul, ← revMat_stepMat]
    rw [← flipWord, ih]

private lemma stripSum_flipWord (m : ℕ) (a c : ℝ) (w : List Bool) :
    stripSum m a c (flipWord w) = stripSum m a c w := by
  simp only [stripSum, stripMat_flipWord, revMat]
  calc ∑ i : Fin m, ∑ j : Fin m, stripMat m a c w (revIdx i) (revIdx j)
      = ∑ i : Fin m, ∑ j : Fin m, stripMat m a c w i (revIdx j) :=
        Equiv.sum_comp (revEquiv m) (fun i => ∑ j : Fin m, stripMat m a c w i (revIdx j))
    _ = ∑ i : Fin m, ∑ j : Fin m, stripMat m a c w i j :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c w i j)

private def transMat {m : ℕ} (M : Mat m) : Mat m :=
  fun i j => M j i

private lemma transMat_matId (m : ℕ) : transMat (matId m) = matId m := by
  funext i j
  simp only [transMat, matId]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h; simp [h, h']

private lemma transMat_matMul {m : ℕ} (M N : Mat m) :
    transMat (matMul M N) = matMul (transMat N) (transMat M) := by
  funext i j
  simp only [transMat, matMul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma transMat_stepMat (m : ℕ) (a c : ℝ) (s : Bool) :
    transMat (stepMat m a c s) = stepMat m a c (!s) := by
  funext i j
  simp only [transMat, stepMat]
  have h1 : (j = i) ↔ (i = j) := eq_comm
  cases s <;> simp [h1]

private lemma stripMat_transpose (m : ℕ) (a c : ℝ) (w : List Bool) :
    transMat (stripMat m a c w) = stripMat m a c (flipWord w.reverse) := by
  induction w with
  | nil => simp [flipWord, stripMat, transMat_matId]
  | cons s rest ih =>
    simp only [stripMat, transMat_matMul, transMat_stepMat, List.reverse_cons,
      flipWord_append, stripMat_append]
    rw [ih]
    simp [flipWord, stripMat, mul_matId]

/-- Deterministic single-step matrix for letter `s` and retention bit `kept`. -/
private def detStepMat (m : ℕ) (s kept : Bool) : Mat m :=
  if kept then
    fun i j => if s then (if i.1 + 1 = j.1 then 1 else 0) else (if j.1 + 1 = i.1 then 1 else 0)
  else
    matId m

private lemma stepMat_eq_det (m : ℕ) (a c : ℝ) (s : Bool) (i j : Fin m) :
    stepMat m a c s i j =
      a * detStepMat m s false i j + c * detStepMat m s true i j := by
  cases s <;> simp only [stepMat, detStepMat, matId, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> ring

/-- Deterministic strip matrix for a fixed word `w` and mask `mask`. -/
private def maskMat (m : ℕ) : (w : List Bool) → (Fin w.length → Bool) → Mat m
  | [], _ => matId m
  | s :: rest, mask =>
    matMul (detStepMat m s (mask 0)) (maskMat m rest (fun i => mask i.succ))

private lemma maskWeight_cons (a c : ℝ) {n : ℕ} (mask : Fin (n + 1) → Bool) :
    maskWeight a c mask =
      (if mask 0 then c else a) * maskWeight a c (fun i : Fin n => mask i.succ) := by
  simp only [maskWeight, Fin.prod_univ_succ]

private def maskConsEquiv (n : ℕ) :
    (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨b, g⟩
    ext
    · simp
    · simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

private lemma stripMat_eq_sum_maskMat (m : ℕ) (a c : ℝ) (w : List Bool) (i j : Fin m) :
    stripMat m a c w i j =
      ∑ mask : Fin w.length → Bool, maskWeight a c mask * maskMat m w mask i j := by
  induction w generalizing i j with
  | nil =>
    simp [stripMat, maskMat, maskWeight]
  | cons s rest ih =>
    simp only [stripMat, matMul]
    have hstep : ∀ k : Fin m,
        stepMat m a c s i k * stripMat m a c rest k j =
        ∑ mask' : Fin rest.length → Bool,
          ((a * maskWeight a c mask') * (detStepMat m s false i k * maskMat m rest mask' k j) +
           (c * maskWeight a c mask') * (detStepMat m s true i k * maskMat m rest mask' k j)) := by
      intro k
      rw [ih k j, stepMat_eq_det, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mask' _ => ?_
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hrhs : (∑ mask : Fin (s :: rest).length → Bool,
          maskWeight a c mask * maskMat m (s :: rest) mask i j) =
        ∑ p : Bool × (Fin rest.length → Bool),
          maskWeight a c (maskConsEquiv rest.length p) *
            maskMat m (s :: rest) (maskConsEquiv rest.length p) i j :=
      (Equiv.sum_comp (maskConsEquiv rest.length)
        (fun mask => maskWeight a c mask * maskMat m (s :: rest) mask i j)).symm
    rw [hrhs, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, maskConsEquiv, Equiv.coe_fn_mk]
    rw [add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mask' _ => ?_
    simp only [maskWeight_cons, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte,
      maskMat, matMul, Finset.mul_sum]

private lemma retainedHeight_zero (w : List Bool) (mask : Fin w.length → Bool) :
    retainedHeight w mask 0 = 0 := by
  simp [retainedHeight]

private lemma retainedHeight_cons_succ (s : Bool) (rest : List Bool)
    (mask : Fin (s :: rest).length → Bool) (k : Fin (rest.length + 1)) :
    retainedHeight (s :: rest) mask k.succ =
      (if mask 0 then signStep s else 0) +
        retainedHeight rest (fun i => mask i.succ) k := by
  simp only [retainedHeight, List.length_cons, Fin.sum_univ_succ]
  congr 1
  · simp [Fin.succ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.succ]

private lemma maskMat_entry (m : ℕ) (w : List Bool) (mask : Fin w.length → Bool) (i j : Fin m) :
    maskMat m w mask i j =
      if (∀ k : Fin (w.length + 1),
          0 ≤ (i.1 : ℤ) + retainedHeight w mask k ∧
          (i.1 : ℤ) + retainedHeight w mask k < (m : ℤ)) ∧
        (i.1 : ℤ) + retainedHeight w mask ⟨w.length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)
      then 1 else 0 := by
  induction w generalizing i j with
  | nil =>
    simp only [maskMat, matId, List.length_nil]
    have h0 : ∀ k : Fin 1, retainedHeight [] mask k = 0 := fun k => by
      have : k = 0 := Subsingleton.elim _ _
      rw [this]; exact retainedHeight_zero _ _
    have hbounds : ∀ k : Fin 1,
        0 ≤ (i.1 : ℤ) + retainedHeight [] mask k ∧
        (i.1 : ℤ) + retainedHeight [] mask k < (m : ℤ) := fun k => by
      rw [h0 k]; omega
    have hiff : (i = j) ↔
        ((∀ k : Fin 1, 0 ≤ (i.1 : ℤ) + retainedHeight [] mask k ∧
          (i.1 : ℤ) + retainedHeight [] mask k < (m : ℤ)) ∧
         (i.1 : ℤ) + retainedHeight [] mask ⟨0, Nat.lt_succ_self 0⟩ = (j.1 : ℤ)) := by
      rw [h0 ⟨0, Nat.lt_succ_self 0⟩]
      constructor
      · intro h; subst h; exact ⟨hbounds, by omega⟩
      · intro ⟨_, heq⟩; ext; omega
    by_cases h : i = j
    · subst h; simp [h0]
    · simp only [h, ↓reduceIte]
      rw [eq_comm, ite_eq_right_iff]
      rintro ⟨_, heq⟩
      rw [h0] at heq
      exfalso; apply h; ext; omega
  | cons s rest ih =>
    simp only [maskMat, matMul]
    set step : ℤ := if mask 0 then signStep s else 0
    have hstep_iff : ∀ l : Fin m, detStepMat m s (mask 0) i l =
        if (i.1 : ℤ) + step = (l.1 : ℤ) then 1 else 0 := by
      intro l
      cases hm0 : mask 0 <;> cases s <;>
        simp only [detStepMat, matId, step, hm0, signStep, Bool.false_eq_true, ↓reduceIte]
      · by_cases h : i = l
        · subst h; simp
        · have hne : (i.1 : ℤ) ≠ (l.1 : ℤ) := by intro heq; apply h; ext; omega
          simp [h, hne]
      · by_cases h : i = l
        · subst h; simp
        · have hne : (i.1 : ℤ) ≠ (l.1 : ℤ) := by intro heq; apply h; ext; omega
          simp [h, hne]
      · by_cases h : l.1 + 1 = i.1
        · have heq : (i.1 : ℤ) + -1 = (l.1 : ℤ) := by omega
          simp [h, heq]
        · have hne : (i.1 : ℤ) + -1 ≠ (l.1 : ℤ) := by omega
          simp [h, hne]
      · by_cases h : i.1 + 1 = l.1
        · have heq : (i.1 : ℤ) + 1 = (l.1 : ℤ) := by omega
          simp [h, heq]
        · have hne : (i.1 : ℤ) + 1 ≠ (l.1 : ℤ) := by omega
          simp [h, hne]
    simp_rw [hstep_iff]
    by_cases hvalid : 0 ≤ (i.1 : ℤ) + step ∧ (i.1 : ℤ) + step < (m : ℤ)
    · let l₀ : Fin m := ⟨((i.1 : ℤ) + step).toNat, by omega⟩
      have hl₀ : (l₀.1 : ℤ) = (i.1 : ℤ) + step := by simp only [l₀]; omega
      have hsum : ∑ l : Fin m, (if (i.1 : ℤ) + step = (l.1 : ℤ) then (1 : ℝ) else 0) *
            maskMat m rest (fun r => mask r.succ) l j =
          maskMat m rest (fun r => mask r.succ) l₀ j := by
        rw [Finset.sum_eq_single l₀]
        · simp [hl₀]
        · intro l _ hne
          have : (i.1 : ℤ) + step ≠ (l.1 : ℤ) := by
            intro h; apply hne; ext; omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ l₀) h
      rw [hsum, ih (fun r => mask r.succ) l₀ j]
      have hiff :
          ((∀ k : Fin (rest.length + 1),
              0 ≤ (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k ∧
              (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k < (m : ℤ)) ∧
            (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) ⟨rest.length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)) ↔
          ((∀ k : Fin ((s :: rest).length + 1),
              0 ≤ (i.1 : ℤ) + retainedHeight (s :: rest) mask k ∧
              (i.1 : ℤ) + retainedHeight (s :: rest) mask k < (m : ℤ)) ∧
            (i.1 : ℤ) + retainedHeight (s :: rest) mask ⟨(s :: rest).length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)) := by
        constructor
        · rintro ⟨hb, hend⟩
          refine ⟨fun k => ?_, ?_⟩
          · refine Fin.cases ?_ ?_ k
            · rw [retainedHeight_zero]; omega
            · intro k'
              rw [retainedHeight_cons_succ]
              have hk' := hb k'
              have : (i.1 : ℤ) + (step + retainedHeight rest (fun r => mask r.succ) k') =
                     (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k' := by omega
              simpa [step, this] using hk'
          · have hsucc : (⟨(s :: rest).length, Nat.lt_succ_self _⟩ : Fin ((s :: rest).length + 1)) =
                Fin.succ ⟨rest.length, Nat.lt_succ_self _⟩ := rfl
            rw [hsucc, retainedHeight_cons_succ]
            omega
        · rintro ⟨hb, hend⟩
          refine ⟨fun k' => ?_, ?_⟩
          · have hk' := hb k'.succ
            rw [retainedHeight_cons_succ] at hk'
            have : (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k' =
                   (i.1 : ℤ) + (step + retainedHeight rest (fun r => mask r.succ) k') := by omega
            simpa [step, this] using hk'
          · have hsucc : (⟨(s :: rest).length, Nat.lt_succ_self _⟩ : Fin ((s :: rest).length + 1)) =
                Fin.succ ⟨rest.length, Nat.lt_succ_self _⟩ := rfl
            rw [hsucc, retainedHeight_cons_succ] at hend
            omega
      by_cases hc :
          (∀ k : Fin (rest.length + 1),
              0 ≤ (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k ∧
              (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) k < (m : ℤ)) ∧
          (l₀.1 : ℤ) + retainedHeight rest (fun r => mask r.succ) ⟨rest.length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)
      · have hc' := hiff.mp hc
        simp only [List.length_cons] at hc' ⊢
        simp [hc, hc']
      · have hc' : ¬((∀ k : Fin ((s :: rest).length + 1),
              0 ≤ (i.1 : ℤ) + retainedHeight (s :: rest) mask k ∧
              (i.1 : ℤ) + retainedHeight (s :: rest) mask k < (m : ℤ)) ∧
            (i.1 : ℤ) + retainedHeight (s :: rest) mask ⟨(s :: rest).length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)) :=
          fun h' => hc (hiff.mpr h')
        simp only [List.length_cons] at hc' ⊢
        simp [hc, hc']
    · have hzero : ∀ l : Fin m, (i.1 : ℤ) + step ≠ (l.1 : ℤ) := by
        intro l heq; apply hvalid; omega
      have hfail : ¬ ((∀ k : Fin ((s :: rest).length + 1),
          0 ≤ (i.1 : ℤ) + retainedHeight (s :: rest) mask k ∧
          (i.1 : ℤ) + retainedHeight (s :: rest) mask k < (m : ℤ)) ∧
        (i.1 : ℤ) + retainedHeight (s :: rest) mask ⟨(s :: rest).length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)) := by
        rintro ⟨hb, _⟩
        have h1 := hb (Fin.succ 0)
        rw [retainedHeight_cons_succ, retainedHeight_zero] at h1
        apply hvalid
        simpa [step] using h1
      simp only [List.length_cons] at hfail ⊢
      simp [hzero, hfail]

private lemma retainedMin_le (w : List Bool) (mask : Fin w.length → Bool)
    (k : Fin (w.length + 1)) :
    retainedMin w mask ≤ retainedHeight w mask k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private lemma le_retainedMax (w : List Bool) (mask : Fin w.length → Bool)
    (k : Fin (w.length + 1)) :
    retainedHeight w mask k ≤ retainedMax w mask :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private lemma retainedMin_nonpos (w : List Bool) (mask : Fin w.length → Bool) :
    retainedMin w mask ≤ 0 := by
  have h := retainedMin_le w mask 0
  rwa [retainedHeight_zero] at h

private lemma retainedMax_nonneg (w : List Bool) (mask : Fin w.length → Bool) :
    0 ≤ retainedMax w mask := by
  have h := le_retainedMax w mask 0
  rwa [retainedHeight_zero] at h

private lemma retainedRange_nonneg (w : List Bool) (mask : Fin w.length → Bool) :
    0 ≤ retainedRange w mask := by
  have h1 := retainedMin_nonpos w mask
  have h2 := retainedMax_nonneg w mask
  simp only [retainedRange]; omega

private lemma maskMat_total (m : ℕ) (w : List Bool) (mask : Fin w.length → Bool) :
    (∑ i : Fin m, ∑ j : Fin m, maskMat m w mask i j) =
      (((m : ℤ) - retainedRange w mask).toNat : ℝ) := by
  have hrow : ∀ i : Fin m, (∑ j : Fin m, maskMat m w mask i j) =
      if -retainedMin w mask ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (m : ℤ) - 1 - retainedMax w mask
      then (1 : ℝ) else 0 := by
    intro i
    simp_rw [maskMat_entry]
    have hiff : (∀ k : Fin (w.length + 1),
        0 ≤ (i.1 : ℤ) + retainedHeight w mask k ∧
        (i.1 : ℤ) + retainedHeight w mask k < (m : ℤ)) ↔
        (-retainedMin w mask ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (m : ℤ) - 1 - retainedMax w mask) := by
      constructor
      · intro h
        have hmin_mem : retainedMin w mask ∈ Finset.univ.image (retainedHeight w mask) :=
          Finset.min'_mem _ _
        have hmax_mem : retainedMax w mask ∈ Finset.univ.image (retainedHeight w mask) :=
          Finset.max'_mem _ _
        rcases Finset.mem_image.mp hmin_mem with ⟨k₁, _, hk₁⟩
        rcases Finset.mem_image.mp hmax_mem with ⟨k₂, _, hk₂⟩
        have h1 := (h k₁).1; rw [hk₁] at h1
        have h2 := (h k₂).2; rw [hk₂] at h2
        omega
      · rintro ⟨h1, h2⟩ k
        have hmin := retainedMin_le w mask k
        have hmax := le_retainedMax w mask k
        omega
    by_cases h : -retainedMin w mask ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (m : ℤ) - 1 - retainedMax w mask
    · have hb := hiff.mpr h
      have hend_bounds := hb ⟨w.length, Nat.lt_succ_self _⟩
      let j₀ : Fin m := ⟨((i.1 : ℤ) + retainedHeight w mask ⟨w.length, Nat.lt_succ_self _⟩).toNat,
        by omega⟩
      have hj₀ : (j₀.1 : ℤ) = (i.1 : ℤ) + retainedHeight w mask ⟨w.length, Nat.lt_succ_self _⟩ := by
        simp only [j₀]; omega
      simp only [h]
      rw [Finset.sum_eq_single j₀]
      · simp [hb, hj₀]
      · intro j _ hne
        have : (i.1 : ℤ) + retainedHeight w mask ⟨w.length, Nat.lt_succ_self _⟩ ≠ (j.1 : ℤ) := by
          intro heq; apply hne; ext; omega
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬((∀ k : Fin (w.length + 1),
          0 ≤ (i.1 : ℤ) + retainedHeight w mask k ∧
          (i.1 : ℤ) + retainedHeight w mask k < (m : ℤ)) ∧
        (i.1 : ℤ) + retainedHeight w mask ⟨w.length, Nat.lt_succ_self _⟩ = (j.1 : ℤ)) :=
        fun ⟨hb, _⟩ => h (hiff.mp hb)
      simp [hnot]
  simp_rw [hrow, Finset.sum_boole]
  have hmin0 := retainedMin_nonpos w mask
  have hmax0 := retainedMax_nonneg w mask
  set lo : ℕ := (-retainedMin w mask).toNat
  set cnt : ℕ := ((m : ℤ) - retainedRange w mask).toNat
  have hlo : (lo : ℤ) = -retainedMin w mask := by simp only [lo]; omega
  have hcard : (Finset.univ.filter fun i : Fin m =>
      -retainedMin w mask ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (m : ℤ) - 1 - retainedMax w mask).card = cnt := by
    have hbij : (Finset.univ.filter fun i : Fin m =>
        -retainedMin w mask ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (m : ℤ) - 1 - retainedMax w mask).card =
        (Finset.range cnt).card := by
      refine Finset.card_bij (fun i _ => i.1 - lo) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range, cnt, retainedRange]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        ext; omega
      · intro k hk
        simp only [Finset.mem_range, cnt, retainedRange] at hk
        refine ⟨⟨lo + k, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add]
        omega
    rw [hbij, Finset.card_range]
  rw [hcard]

/-- Verification of `SI-05a`: direct sum over masks equals the strip transfer-matrix sum. -/
theorem mask_strip_identity_verified : MaskStripIdentityProp := by
  intro m _hm a c w
  simp only [stripSum]
  simp_rw [stripMat_eq_sum_maskMat]
  have hswap : ∀ i : Fin m,
      (∑ j : Fin m, ∑ mask : Fin w.length → Bool, maskWeight a c mask * maskMat m w mask i j) =
      ∑ mask : Fin w.length → Bool, ∑ j : Fin m, maskWeight a c mask * maskMat m w mask i j :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  simp only [expectedClippedRange]
  refine Finset.sum_congr rfl fun mask _ => ?_
  rw [← maskMat_total m w mask, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-! ### Part 1: `TP_2`, Strict Principal Minors, Band Support, Swaps, Meanders & Returns (§1) -/

private structure IsStripTP2 {m : ℕ} (M : Mat m) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  tp2 : ∀ i₁ i₂ j₁ j₂, i₁ < i₂ → j₁ < j₂ → M i₁ j₂ * M i₂ j₁ ≤ M i₁ j₁ * M i₂ j₂
  diag_pos : ∀ i, 0 < M i i
  prin_pos : ∀ i₁ i₂, i₁ < i₂ → M i₁ i₂ * M i₂ i₁ < M i₁ i₁ * M i₂ i₂

private lemma matId_isStripTP2 (m : ℕ) : IsStripTP2 (matId m) where
  nonneg := fun i j => by simp only [matId]; split_ifs <;> norm_num
  tp2 := fun i₁ i₂ j₁ j₂ hi hj => by
    simp only [matId]
    by_cases h1 : i₁ = j₂
    · by_cases h2 : i₂ = j₁
      · exfalso; have : i₁.1 < i₂.1 := hi; have : j₁.1 < j₂.1 := hj; subst h1; subst h2; omega
      · simp [h1, h2]; split_ifs <;> norm_num
    · simp [h1]; split_ifs <;> norm_num
  diag_pos := fun i => by simp [matId]
  prin_pos := fun i₁ i₂ hi => by
    have hne : i₁ ≠ i₂ := ne_of_lt hi
    have hne' : i₂ ≠ i₁ := ne_of_gt hi
    simp [matId, hne, hne']

private lemma stepMat_isStripTP2 (m : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (s : Bool) :
    IsStripTP2 (stepMat m a c s) where
  nonneg := fun i j => by
    cases s <;> simp only [stepMat, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith
  tp2 := fun i₁ i₂ j₁ j₂ hi hj => by
    have hi' : i₁.1 < i₂.1 := hi
    have hj' : j₁.1 < j₂.1 := hj
    have hprod_nn : 0 ≤ stepMat m a c s i₁ j₁ * stepMat m a c s i₂ j₂ := by
      have h1 : 0 ≤ stepMat m a c s i₁ j₁ := by
        cases s <;> simp only [stepMat, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith
      have h2 : 0 ≤ stepMat m a c s i₂ j₂ := by
        cases s <;> simp only [stepMat, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> linarith
      exact mul_nonneg h1 h2
    cases s
    · by_cases h1 : stepMat m a c false i₁ j₂ = 0
      · rw [h1, zero_mul]; exact hprod_nn
      · have : j₂.1 ≤ i₁.1 := by
          simp only [stepMat, Bool.false_eq_true, ↓reduceIte] at h1
          by_contra hlt; push Not at hlt
          have hne : i₁ ≠ j₂ := fun h => by subst h; omega
          have hne2 : j₂.1 + 1 ≠ i₁.1 := by omega
          simp [hne, hne2] at h1
        have h2 : stepMat m a c false i₂ j₁ = 0 := by
          simp only [stepMat, Bool.false_eq_true, ↓reduceIte]
          have hne : i₂ ≠ j₁ := fun h => by subst h; omega
          have hne2 : j₁.1 + 1 ≠ i₂.1 := by omega
          simp [hne, hne2]
        rw [h2, mul_zero]; exact hprod_nn
    · by_cases h1 : stepMat m a c true i₂ j₁ = 0
      · rw [h1, mul_zero]; exact hprod_nn
      · have : i₂.1 ≤ j₁.1 := by
          simp only [stepMat, ↓reduceIte] at h1
          by_contra hlt; push Not at hlt
          have hne : i₂ ≠ j₁ := fun h => by subst h; omega
          have hne2 : i₂.1 + 1 ≠ j₁.1 := by omega
          simp [hne, hne2] at h1
        have h2 : stepMat m a c true i₁ j₂ = 0 := by
          simp only [stepMat, ↓reduceIte]
          have hne : i₁ ≠ j₂ := fun h => by subst h; omega
          have hne2 : i₁.1 + 1 ≠ j₂.1 := by omega
          simp [hne, hne2]
        rw [h2, zero_mul]; exact hprod_nn
  diag_pos := fun i => by
    cases s <;> simp [stepMat, ha]
  prin_pos := fun i₁ i₂ hi => by
    have hi' : i₁.1 < i₂.1 := hi
    have hne1 : i₁ ≠ i₂ := ne_of_lt hi
    have hne2 : i₂ ≠ i₁ := ne_of_gt hi
    cases s
    · have h0 : stepMat m a c false i₁ i₂ = 0 := by
        simp only [stepMat, Bool.false_eq_true, ↓reduceIte]
        have : i₂.1 + 1 ≠ i₁.1 := by omega
        simp [hne1, this]
      have hd1 : stepMat m a c false i₁ i₁ = a := by simp [stepMat]
      have hd2 : stepMat m a c false i₂ i₂ = a := by simp [stepMat]
      rw [h0, zero_mul, hd1, hd2]; positivity
    · have h0 : stepMat m a c true i₂ i₁ = 0 := by
        simp only [stepMat, ↓reduceIte]
        have : i₂.1 + 1 ≠ i₁.1 := by omega
        simp [hne2, this]
      have hd1 : stepMat m a c true i₁ i₁ = a := by simp [stepMat]
      have hd2 : stepMat m a c true i₂ i₂ = a := by simp [stepMat]
      rw [h0, mul_zero, hd1, hd2]; positivity

/-- Exact 2×2 Cauchy–Binet identity (doubled form avoiding division by 2). -/
private lemma cauchy_binet_2x2_doubled {m : ℕ} (M N : Mat m) (i₁ i₂ j₁ j₂ : Fin m) :
    2 * (matMul M N i₁ j₁ * matMul M N i₂ j₂ - matMul M N i₁ j₂ * matMul M N i₂ j₁) =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        (M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁) *
        (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁) := by
  have h1 : matMul M N i₁ j₁ * matMul M N i₂ j₂ - matMul M N i₁ j₂ * matMul M N i₂ j₁ =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        (M i₁ k₁ * M i₂ k₂) * (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁) := by
    have hp1 : matMul M N i₁ j₁ * matMul M N i₂ j₂ =
        ∑ k₁ : Fin m, ∑ k₂ : Fin m, (M i₁ k₁ * N k₁ j₁) * (M i₂ k₂ * N k₂ j₂) := by
      simp only [matMul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hp2 : matMul M N i₁ j₂ * matMul M N i₂ j₁ =
        ∑ k₁ : Fin m, ∑ k₂ : Fin m, (M i₁ k₁ * N k₁ j₂) * (M i₂ k₂ * N k₂ j₁) := by
      simp only [matMul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hp1, hp2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have h2 : matMul M N i₁ j₁ * matMul M N i₂ j₂ - matMul M N i₁ j₂ * matMul M N i₂ j₁ =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        -(M i₁ k₂ * M i₂ k₁) * (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hadd :
      (∑ k₁ : Fin m, ∑ k₂ : Fin m, (M i₁ k₁ * M i₂ k₂) * (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁)) +
      (∑ k₁ : Fin m, ∑ k₂ : Fin m, -(M i₁ k₂ * M i₂ k₁) * (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁)) =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        (M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁) *
        (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  linarith

private lemma matMul_isStripTP2 {m : ℕ} {M N : Mat m}
    (hM : IsStripTP2 M) (hN : IsStripTP2 N) : IsStripTP2 (matMul M N) where
  nonneg := fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hM.nonneg i k) (hN.nonneg k j)
  tp2 := fun i₁ i₂ j₁ j₂ hi hj => by
    have hcb := cauchy_binet_2x2_doubled M N i₁ i₂ j₁ j₂
    have hnn : 0 ≤ ∑ k₁ : Fin m, ∑ k₂ : Fin m,
        (M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁) *
        (N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁) := by
      refine Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ => ?_
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact mul_nonneg (sub_nonneg.mpr (hM.tp2 i₁ i₂ k₁ k₂ hi hlt))
          (sub_nonneg.mpr (hN.tp2 k₁ k₂ j₁ j₂ hlt hj))
      · simp
      · have h1 : M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁ ≤ 0 :=
          sub_nonpos.mpr (hM.tp2 i₁ i₂ k₂ k₁ hi hgt)
        have h2 : N k₁ j₁ * N k₂ j₂ - N k₁ j₂ * N k₂ j₁ ≤ 0 := by
          have := hN.tp2 k₂ k₁ j₁ j₂ hgt hj; linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    linarith
  diag_pos := fun i => by
    have hterm : 0 < M i i * N i i := mul_pos (hM.diag_pos i) (hN.diag_pos i)
    have hle : M i i * N i i ≤ matMul M N i i :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hM.nonneg i k) (hN.nonneg k i)) (Finset.mem_univ i)
    linarith
  prin_pos := fun i₁ i₂ hi => by
    have hcb := cauchy_binet_2x2_doubled M N i₁ i₂ i₁ i₂
    have hterm_nn : ∀ k₁ k₂ : Fin m, 0 ≤
        (M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁) *
        (N k₁ i₁ * N k₂ i₂ - N k₁ i₂ * N k₂ i₁) := by
      intro k₁ k₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact mul_nonneg (sub_nonneg.mpr (hM.tp2 i₁ i₂ k₁ k₂ hi hlt))
          (sub_nonneg.mpr (hN.tp2 k₁ k₂ i₁ i₂ hlt hi))
      · simp
      · have h1 : M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁ ≤ 0 :=
          sub_nonpos.mpr (hM.tp2 i₁ i₂ k₂ k₁ hi hgt)
        have h2 : N k₁ i₁ * N k₂ i₂ - N k₁ i₂ * N k₂ i₁ ≤ 0 := by
          have := hN.tp2 k₂ k₁ i₁ i₂ hgt hi; linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    have hpos_pair : 0 <
        (M i₁ i₁ * M i₂ i₂ - M i₁ i₂ * M i₂ i₁) *
        (N i₁ i₁ * N i₂ i₂ - N i₁ i₂ * N i₂ i₁) :=
      mul_pos (sub_pos.mpr (hM.prin_pos i₁ i₂ hi)) (sub_pos.mpr (hN.prin_pos i₁ i₂ hi))
    have hinner : (M i₁ i₁ * M i₂ i₂ - M i₁ i₂ * M i₂ i₁) *
        (N i₁ i₁ * N i₂ i₂ - N i₁ i₂ * N i₂ i₁) ≤
        ∑ k₂ : Fin m, (M i₁ i₁ * M i₂ k₂ - M i₁ k₂ * M i₂ i₁) *
        (N i₁ i₁ * N k₂ i₂ - N i₁ i₂ * N k₂ i₁) :=
      Finset.single_le_sum (fun k₂ _ => hterm_nn i₁ k₂) (Finset.mem_univ i₂)
    have houter : (∑ k₂ : Fin m, (M i₁ i₁ * M i₂ k₂ - M i₁ k₂ * M i₂ i₁) *
        (N i₁ i₁ * N k₂ i₂ - N i₁ i₂ * N k₂ i₁)) ≤
        ∑ k₁ : Fin m, ∑ k₂ : Fin m, (M i₁ k₁ * M i₂ k₂ - M i₁ k₂ * M i₂ k₁) *
        (N k₁ i₁ * N k₂ i₂ - N k₁ i₂ * N k₂ i₁) :=
      Finset.single_le_sum (fun k₁ _ => Finset.sum_nonneg fun k₂ _ => hterm_nn k₁ k₂)
        (Finset.mem_univ i₁)
    linarith

private lemma stripMat_isStripTP2 (m : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (w : List Bool) :
    IsStripTP2 (stripMat m a c w) := by
  induction w with
  | nil => exact matId_isStripTP2 m
  | cons s rest ih => exact matMul_isStripTP2 (stepMat_isStripTP2 m a c ha hc s) ih

private def countTrue (w : List Bool) : ℕ := w.count true
private def countFalse (w : List Bool) : ℕ := w.count false

/-- Exact band-support characterization: `K_w i j > 0 ↔ -q ≤ j - i ≤ p`. -/
private lemma stripMat_pos_iff (m : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (w : List Bool)
    (i j : Fin m) :
    0 < stripMat m a c w i j ↔
      -(countFalse w : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) ∧
      (j.1 : ℤ) - (i.1 : ℤ) ≤ (countTrue w : ℤ) := by
  induction w generalizing i j with
  | nil =>
    simp only [stripMat, matId, countTrue, countFalse, List.count_nil, Nat.cast_zero, neg_zero]
    constructor
    · intro h
      have hij : i = j := by by_contra hne; simp [hne] at h
      subst hij; omega
    · intro h
      have hij : i = j := by ext; omega
      simp [hij]
  | cons s rest ih =>
    have hnn := (stripMat_isStripTP2 m a c ha hc rest).nonneg
    have hstep_nn := (stepMat_isStripTP2 m a c ha hc s).nonneg
    simp only [stripMat, matMul]
    have hsum_pos : (0 < ∑ k : Fin m, stepMat m a c s i k * stripMat m a c rest k j) ↔
        ∃ k : Fin m, 0 < stepMat m a c s i k ∧ 0 < stripMat m a c rest k j := by
      constructor
      · intro h
        by_contra hall; push Not at hall
        have hzero : ∑ k : Fin m, stepMat m a c s i k * stripMat m a c rest k j = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hs : stepMat m a c s i k = 0
          · simp [hs]
          · have hsp : 0 < stepMat m a c s i k := lt_of_le_of_ne (hstep_nn i k) (Ne.symm hs)
            have hr0 : stripMat m a c rest k j = 0 := le_antisymm (hall k hsp) (hnn k j)
            simp [hr0]
        linarith
      · rintro ⟨k, hk1, hk2⟩
        have hle : stepMat m a c s i k * stripMat m a c rest k j ≤
            ∑ l : Fin m, stepMat m a c s i l * stripMat m a c rest l j :=
          Finset.single_le_sum (fun l _ => mul_nonneg (hstep_nn i l) (hnn l j)) (Finset.mem_univ k)
        linarith [mul_pos hk1 hk2]
    rw [hsum_pos]
    cases s
    · have hct : countTrue (false :: rest) = countTrue rest := by simp [countTrue]
      have hcf : countFalse (false :: rest) = countFalse rest + 1 := by simp [countFalse]
      rw [hct, hcf]
      constructor
      · rintro ⟨k, hk1, hk2⟩
        have hband := (ih k j).mp hk2
        have hkrel : k = i ∨ k.1 + 1 = i.1 := by
          by_contra hne; push Not at hne
          have hne1 : i ≠ k := Ne.symm hne.1
          simp [stepMat, hne1, hne.2] at hk1
        rcases hkrel with rfl | hpred <;> omega
      · rintro ⟨h1, h2⟩
        by_cases hcur : -(countFalse rest : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ)
        · refine ⟨i, (stepMat_isStripTP2 m a c ha hc false).diag_pos i, (ih i j).mpr ⟨hcur, h2⟩⟩
        · have hi0 : 0 < i.1 := by omega
          let k : Fin m := ⟨i.1 - 1, by omega⟩
          have hk1 : 0 < stepMat m a c false i k := by
            simp only [stepMat, Bool.false_eq_true, ↓reduceIte]
            have hne : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
            have hpred : k.1 + 1 = i.1 := by dsimp [k]; omega
            simp [hne, hpred, hc]
          refine ⟨k, hk1, (ih k j).mpr ?_⟩
          dsimp [k]; omega
    · have hct : countTrue (true :: rest) = countTrue rest + 1 := by simp [countTrue]
      have hcf : countFalse (true :: rest) = countFalse rest := by simp [countFalse]
      rw [hct, hcf]
      constructor
      · rintro ⟨k, hk1, hk2⟩
        have hband := (ih k j).mp hk2
        have hkrel : k = i ∨ i.1 + 1 = k.1 := by
          by_contra hne; push Not at hne
          have hne1 : i ≠ k := Ne.symm hne.1
          simp [stepMat, hne1, hne.2] at hk1
        rcases hkrel with rfl | hsucc <;> omega
      · rintro ⟨h1, h2⟩
        by_cases hcur : (j.1 : ℤ) - (i.1 : ℤ) ≤ (countTrue rest : ℤ)
        · refine ⟨i, (stepMat_isStripTP2 m a c ha hc true).diag_pos i, (ih i j).mpr ⟨h1, hcur⟩⟩
        · have him : i.1 + 1 < m := by omega
          let k : Fin m := ⟨i.1 + 1, him⟩
          have hk1 : 0 < stepMat m a c true i k := by
            simp only [stepMat, ↓reduceIte]
            have hne : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
            have hsucc : i.1 + 1 = k.1 := by dsimp [k]
            simp [hne, hsucc, hc]
          refine ⟨k, hk1, (ih k j).mpr ?_⟩
          dsimp [k]; omega

/-- Explicit formula for `(A * B) i j` (avoids nested `split_ifs` blowup). -/
private lemma mul_AB_entry (m : ℕ) (a c : ℝ) (i j : Fin m) :
    matMul (stepMat m a c true) (stepMat m a c false) i j =
      (if i = j then a * a else 0) +
      (if i.1 + 1 = j.1 then c * a else 0) +
      (if j.1 + 1 = i.1 then a * c else 0) +
      (if i = j ∧ i.1 + 1 < m then c * c else 0) := by
  simp only [matMul, stepMat, Bool.false_eq_true, ↓reduceIte]
  have hexp : ∀ k : Fin m,
      ((if i = k then a else 0) + (if i.1 + 1 = k.1 then c else 0)) *
      ((if k = j then a else 0) + (if j.1 + 1 = k.1 then c else 0)) =
      (if i = k then a * (if k = j then a else 0) else 0) +
      (if i = k then a * (if j.1 + 1 = k.1 then c else 0) else 0) +
      (if i.1 + 1 = k.1 then c * (if k = j then a else 0) else 0) +
      (if i.1 + 1 = k.1 then c * (if j.1 + 1 = k.1 then c else 0) else 0) := by
    intro k
    by_cases h1 : i = k <;> by_cases h2 : i.1 + 1 = k.1 <;> simp [h1, h2, mul_add]
  simp_rw [hexp, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin m, if i = k then a * (if k = j then a else 0) else (0 : ℝ)) =
      if i = j then a * a else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [h]
    · intro k _ hne; simp [Ne.symm hne]
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have s2 : (∑ k : Fin m, if i = k then a * (if j.1 + 1 = k.1 then c else 0) else (0 : ℝ)) =
      if j.1 + 1 = i.1 then a * c else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : j.1 + 1 = i.1 <;> simp [h]
    · intro k _ hne; simp [Ne.symm hne]
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have s3 : (∑ k : Fin m, if i.1 + 1 = k.1 then c * (if k = j then a else 0) else (0 : ℝ)) =
      if i.1 + 1 = j.1 then c * a else 0 := by
    by_cases hlt : i.1 + 1 < m
    · let k₀ : Fin m := ⟨i.1 + 1, hlt⟩
      rw [Finset.sum_eq_single k₀]
      · have hk0 : k₀ = j ↔ i.1 + 1 = j.1 := ⟨fun h => by rw [← h], fun h => Fin.ext h⟩
        by_cases h : i.1 + 1 = j.1
        · simp [k₀, hk0.mpr h, h]
        · simp [k₀, h, mt hk0.mp h]
      · intro k _ hne
        have : i.1 + 1 ≠ k.1 := fun heq => hne (Fin.ext heq.symm)
        simp [this]
      · intro hm'; exact absurd (Finset.mem_univ k₀) hm'
    · have hne : i.1 + 1 ≠ j.1 := by omega
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : i.1 + 1 ≠ k.1 := by omega
      simp [this]
  have s4 : (∑ k : Fin m, if i.1 + 1 = k.1 then c * (if j.1 + 1 = k.1 then c else 0) else (0 : ℝ)) =
      if i = j ∧ i.1 + 1 < m then c * c else 0 := by
    by_cases hlt : i.1 + 1 < m
    · let k₀ : Fin m := ⟨i.1 + 1, hlt⟩
      rw [Finset.sum_eq_single k₀]
      · by_cases h : i = j
        · subst h; simp [k₀, hlt]
        · have hne : j.1 ≠ i.1 := fun heq => h (Fin.ext heq.symm)
          simp [k₀, h, hne]
      · intro k _ hne
        have : i.1 + 1 ≠ k.1 := fun heq => hne (Fin.ext heq.symm)
        simp [this]
      · intro hm'; exact absurd (Finset.mem_univ k₀) hm'
    · simp only [hlt, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : i.1 + 1 ≠ k.1 := by omega
      simp [this]
  rw [s1, s2, s3, s4]; ring

/-- Explicit formula for `(B * A) i j`. -/
private lemma mul_BA_entry (m : ℕ) (a c : ℝ) (i j : Fin m) :
    matMul (stepMat m a c false) (stepMat m a c true) i j =
      (if i = j then a * a else 0) +
      (if i.1 + 1 = j.1 then a * c else 0) +
      (if j.1 + 1 = i.1 then c * a else 0) +
      (if i = j ∧ 0 < i.1 then c * c else 0) := by
  simp only [matMul, stepMat, Bool.false_eq_true, ↓reduceIte]
  have hexp : ∀ k : Fin m,
      ((if i = k then a else 0) + (if k.1 + 1 = i.1 then c else 0)) *
      ((if k = j then a else 0) + (if k.1 + 1 = j.1 then c else 0)) =
      (if i = k then a * (if k = j then a else 0) else 0) +
      (if i = k then a * (if k.1 + 1 = j.1 then c else 0) else 0) +
      (if k.1 + 1 = i.1 then c * (if k = j then a else 0) else 0) +
      (if k.1 + 1 = i.1 then c * (if k.1 + 1 = j.1 then c else 0) else 0) := by
    intro k
    by_cases h1 : i = k
    · subst h1
      simp [mul_add]
    · by_cases h2 : k.1 + 1 = i.1
      · simp [h1, h2, mul_add]
      · simp [h1, h2]
  simp_rw [hexp, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin m, if i = k then a * (if k = j then a else 0) else (0 : ℝ)) =
      if i = j then a * a else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [h]
    · intro k _ hne; simp [Ne.symm hne]
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have s2 : (∑ k : Fin m, if i = k then a * (if k.1 + 1 = j.1 then c else 0) else (0 : ℝ)) =
      if i.1 + 1 = j.1 then a * c else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i.1 + 1 = j.1 <;> simp [h]
    · intro k _ hne; simp [Ne.symm hne]
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have s3 : (∑ k : Fin m, if k.1 + 1 = i.1 then c * (if k = j then a else 0) else (0 : ℝ)) =
      if j.1 + 1 = i.1 then c * a else 0 := by
    by_cases hpos : 0 < i.1
    · let k₀ : Fin m := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk0_val : k₀.1 + 1 = i.1 := by dsimp [k₀]; omega
        have hk0 : k₀ = j ↔ j.1 + 1 = i.1 :=
          ⟨fun h => by rw [← h]; exact hk0_val, fun h => by ext; dsimp [k₀]; omega⟩
        by_cases h : j.1 + 1 = i.1
        · simp [hk0.mpr h, h]
        · simp [hk0_val, h, mt hk0.mp h]
      · intro k _ hne
        have : k.1 + 1 ≠ i.1 := fun heq => hne (by ext; dsimp [k₀]; omega)
        simp [this]
      · intro hm'; exact absurd (Finset.mem_univ k₀) hm'
    · have hne : j.1 + 1 ≠ i.1 := by omega
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : k.1 + 1 ≠ i.1 := by omega
      simp [this]
  have s4 : (∑ k : Fin m, if k.1 + 1 = i.1 then c * (if k.1 + 1 = j.1 then c else 0) else (0 : ℝ)) =
      if i = j ∧ 0 < i.1 then c * c else 0 := by
    by_cases hpos : 0 < i.1
    · let k₀ : Fin m := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk0_val : k₀.1 + 1 = i.1 := by dsimp [k₀]; omega
        by_cases h : i = j
        · subst h; simp [hk0_val, hpos]
        · have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
          simp [hk0_val, hne, h]
      · intro k _ hne
        have : k.1 + 1 ≠ i.1 := fun heq => hne (by ext; dsimp [k₀]; omega)
        simp [this]
      · intro hm'; exact absurd (Finset.mem_univ k₀) hm'
    · simp only [hpos, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : k.1 + 1 ≠ i.1 := by omega
      simp [this]
  rw [s1, s2, s3, s4]

/-- Swap commutator: `AB - BA = c² (e₀ e₀ᵀ - e_{m-1} e_{m-1}ᵀ)` for `m ≥ 2`. -/
private lemma swap_commutator (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (i j : Fin m) :
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    matMul (stepMat m a c true) (stepMat m a c false) i j -
      matMul (stepMat m a c false) (stepMat m a c true) i j =
      c * c * ((if i = i0 ∧ j = i0 then (1 : ℝ) else 0) -
               (if i = il ∧ j = il then (1 : ℝ) else 0)) := by
  intro i0 il
  rw [mul_AB_entry, mul_BA_entry]
  have h0l : i0 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i0, il] at this; omega
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = i0
    · subst h0
      have hlt : i0.1 + 1 < m := by dsimp [i0]; omega
      have hpos : ¬(0 < i0.1) := by dsimp [i0]; omega
      simp [hlt, hpos, h0l]
    · by_cases hl : i = il
      · subst hl
        have hlt : ¬(il.1 + 1 < m) := by dsimp [il]; omega
        have hpos : 0 < il.1 := by dsimp [il]; omega
        simp [hlt, hpos, Ne.symm h0l]
      · have hlt : i.1 + 1 < m := by
          have : i.1 ≠ m - 1 := fun h => hl (Fin.ext h); omega
        have hpos : 0 < i.1 := by
          have : i.1 ≠ 0 := fun h => h0 (Fin.ext h); omega
        simp [hlt, hpos, h0, hl]
  · have h1 : ¬(i = i0 ∧ j = i0) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    have h2 : ¬(i = il ∧ j = il) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp only [hij, false_and, h1, h2, ↓reduceIte]
    by_cases hup : i.1 + 1 = j.1 <;> by_cases hdn : j.1 + 1 = i.1 <;> simp [hup, hdn] <;> ring

private lemma swap_diff_formula (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (C E : Mat m) (i j : Fin m) :
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    matMul (matMul C (matMul (stepMat m a c true) (stepMat m a c false))) E i j -
      matMul (matMul C (matMul (stepMat m a c false) (stepMat m a c true))) E i j =
      c * c * (C i i0 * E i0 j - C i il * E il j) := by
  intro i0 il
  have htriple : ∀ M : Mat m,
      matMul (matMul C M) E i j = ∑ r : Fin m, ∑ s : Fin m, C i r * M r s * E s j := by
    intro M
    simp only [matMul, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [htriple, htriple, ← Finset.sum_sub_distrib]
  have hsub : ∀ r : Fin m,
      (∑ s : Fin m, C i r * matMul (stepMat m a c true) (stepMat m a c false) r s * E s j) -
      (∑ s : Fin m, C i r * matMul (stepMat m a c false) (stepMat m a c true) r s * E s j) =
      ∑ s : Fin m,
        ((if r = i0 ∧ s = i0 then c * c * (C i r * E s j) else 0) -
         (if r = il ∧ s = il then c * c * (C i r * E s j) else 0)) := by
    intro r
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc := swap_commutator m hm a c r s
    change matMul (stepMat m a c true) (stepMat m a c false) r s -
      matMul (stepMat m a c false) (stepMat m a c true) r s =
      c * c * ((if r = i0 ∧ s = i0 then (1 : ℝ) else 0) -
               (if r = il ∧ s = il then (1 : ℝ) else 0)) at hc
    have hfac :
        C i r * matMul (stepMat m a c true) (stepMat m a c false) r s * E s j -
        C i r * matMul (stepMat m a c false) (stepMat m a c true) r s * E s j =
        C i r * (matMul (stepMat m a c true) (stepMat m a c false) r s -
                 matMul (stepMat m a c false) (stepMat m a c true) r s) * E s j := by ring
    have h0l : i0 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i0, il] at this; omega
    rw [hfac, hc]
    by_cases h1 : r = i0 ∧ s = i0
    · rcases h1 with ⟨rfl, rfl⟩; simp [h0l]; ring
    · by_cases h2 : r = il ∧ s = il
      · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm h0l]; ring
      · simp [h1, h2]
  simp_rw [hsub, Finset.sum_sub_distrib]
  have hfirst : (∑ r : Fin m, ∑ s : Fin m,
      if r = i0 ∧ s = i0 then c * c * (C i r * E s j) else (0 : ℝ)) =
      c * c * (C i i0 * E i0 j) := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp
      · intro s _ hne; simp [hne]
      · intro hm'; exact absurd (Finset.mem_univ i0) hm'
    · intro r _ hne; simp [hne]
    · intro hm'; exact absurd (Finset.mem_univ i0) hm'
  have hsecond : (∑ r : Fin m, ∑ s : Fin m,
      if r = il ∧ s = il then c * c * (C i r * E s j) else (0 : ℝ)) =
      c * c * (C i il * E il j) := by
    rw [Finset.sum_eq_single il]
    · rw [Finset.sum_eq_single il]
      · simp
      · intro s _ hne; simp [hne]
      · intro hm'; exact absurd (Finset.mem_univ il) hm'
    · intro r _ hne; simp [hne]
    · intro hm'; exact absurd (Finset.mem_univ il) hm'
  rw [hfirst, hsecond]; ring

/-- Helper: TP2 left-column comparison `C i₁ 0 * (C v) i₂ ≥ C i₂ 0 * (C v) i₁`. -/
private lemma tp2_col_zero_le {m : ℕ} (hm : 1 ≤ m) {C : Mat m} (hC : IsStripTP2 C)
    (v : Fin m → ℝ) (hv : ∀ s, 0 ≤ v s) {i₁ i₂ : Fin m} (hi : i₁ < i₂) :
    let i0 : Fin m := ⟨0, by omega⟩
    C i₂ i0 * (∑ s : Fin m, C i₁ s * v s) ≤ C i₁ i0 * (∑ s : Fin m, C i₂ s * v s) := by
  intro i0
  rw [Finset.mul_sum, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ => ?_
  have hfac : C i₁ i0 * (C i₂ s * v s) - C i₂ i0 * (C i₁ s * v s) =
      v s * (C i₁ i0 * C i₂ s - C i₂ i0 * C i₁ s) := by ring
  rw [hfac]
  refine mul_nonneg (hv s) ?_
  by_cases hs : s = i0
  · subst hs; linarith
  · have hlt : i0 < s := by
      change i0.1 < s.1; have : s.1 ≠ 0 := fun h => hs (Fin.ext h); simp only [i0]; omega
    have := hC.tp2 i₁ i₂ i0 s hi hlt
    linarith

/-- Helper: TP2 right-column comparison `C i₁ last * (C v) i₂ ≤ C i₂ last * (C v) i₁`. -/
private lemma tp2_col_last_le {m : ℕ} (hm : 1 ≤ m) {C : Mat m} (hC : IsStripTP2 C)
    (v : Fin m → ℝ) (hv : ∀ s, 0 ≤ v s) {i₁ i₂ : Fin m} (hi : i₁ < i₂) :
    let il : Fin m := ⟨m - 1, by omega⟩
    C i₁ il * (∑ s : Fin m, C i₂ s * v s) ≤ C i₂ il * (∑ s : Fin m, C i₁ s * v s) := by
  intro il
  rw [Finset.mul_sum, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ => ?_
  have hfac : C i₂ il * (C i₁ s * v s) - C i₁ il * (C i₂ s * v s) =
      v s * (C i₁ s * C i₂ il - C i₁ il * C i₂ s) := by ring
  rw [hfac]
  refine mul_nonneg (hv s) ?_
  by_cases hs : s = il
  · subst hs; linarith
  · have hlt : s < il := by
      change s.1 < il.1; have : s.1 ≠ m - 1 := fun h => hs (Fin.ext h); simp only [il]; omega
    have := hC.tp2 i₁ i₂ s il hi hlt
    linarith

/-- Division-free swap ratio monotonicity in rows (for any `j`). -/
private lemma swap_row_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {C E : Mat m} (hC : IsStripTP2 C) (hE : IsStripTP2 E) {i₁ i₂ : Fin m} (hi : i₁ < i₂)
    (j : Fin m) :
    let U := matMul (matMul C (matMul (stepMat m a c true) (stepMat m a c false))) E
    let V := matMul (matMul C (matMul (stepMat m a c false) (stepMat m a c true))) E
    U i₂ j * V i₁ j ≤ U i₁ j * V i₂ j := by
  intro U V
  let i0 : Fin m := ⟨0, by omega⟩
  let il : Fin m := ⟨m - 1, by omega⟩
  have hU1 : U i₁ j = V i₁ j + c * c * (C i₁ i0 * E i0 j - C i₁ il * E il j) := by
    have := swap_diff_formula m hm a c C E i₁ j; linarith
  have hU2 : U i₂ j = V i₂ j + c * c * (C i₂ i0 * E i0 j - C i₂ il * E il j) := by
    have := swap_diff_formula m hm a c C E i₂ j; linarith
  have hV_eq : ∀ i, V i j = ∑ s : Fin m, C i s *
      matMul (matMul (stepMat m a c false) (stepMat m a c true)) E s j := by
    intro i
    change matMul (matMul C (matMul (stepMat m a c false) (stepMat m a c true))) E i j = _
    rw [matMul_assoc]; rfl
  let v : Fin m → ℝ := fun s =>
    matMul (matMul (stepMat m a c false) (stepMat m a c true)) E s j
  have hv : ∀ s, 0 ≤ v s := fun s =>
    (matMul_isStripTP2 (matMul_isStripTP2 (stepMat_isStripTP2 m a c ha hc false)
      (stepMat_isStripTP2 m a c ha hc true)) hE).nonneg s j
  have h0 := tp2_col_zero_le (by omega) hC v hv hi
  have hl := tp2_col_last_le (by omega) hC v hv hi
  have hV1 : V i₁ j = ∑ s, C i₁ s * v s := hV_eq i₁
  have hV2 : V i₂ j = ∑ s, C i₂ s * v s := hV_eq i₂
  have hdiff : U i₁ j * V i₂ j - U i₂ j * V i₁ j =
      c * c * E i0 j * (C i₁ i0 * V i₂ j - C i₂ i0 * V i₁ j) +
      c * c * E il j * (C i₂ il * V i₁ j - C i₁ il * V i₂ j) := by
    rw [hU1, hU2]; ring
  have hE0 := hE.nonneg i0 j
  have hEl := hE.nonneg il j
  have ht1 : 0 ≤ c * c * E i0 j * (C i₁ i0 * V i₂ j - C i₂ i0 * V i₁ j) := by
    rw [hV1, hV2]; exact mul_nonneg (by positivity) (sub_nonneg.mpr h0)
  have ht2 : 0 ≤ c * c * E il j * (C i₂ il * V i₁ j - C i₁ il * V i₂ j) := by
    rw [hV1, hV2]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  linarith

/-- Division-free swap ratio monotonicity in columns (by transpose symmetry). -/
private lemma swap_col_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {C E : Mat m} (hC : IsStripTP2 C) (hE : IsStripTP2 E) (i : Fin m)
    {j₁ j₂ : Fin m} (hj : j₁ < j₂) :
    let U := matMul (matMul C (matMul (stepMat m a c true) (stepMat m a c false))) E
    let V := matMul (matMul C (matMul (stepMat m a c false) (stepMat m a c true))) E
    U i j₂ * V i j₁ ≤ U i j₁ * V i j₂ := by
  intro U V
  have htr : ∀ {M : Mat m}, IsStripTP2 M → IsStripTP2 (transMat M) := fun hM =>
    { nonneg := fun x y => hM.nonneg y x
      tp2 := fun x₁ x₂ y₁ y₂ hx hy => by
        have := hM.tp2 y₁ y₂ x₁ x₂ hy hx; dsimp [transMat]; linarith
      diag_pos := fun x => hM.diag_pos x
      prin_pos := fun x₁ x₂ hx => by
        have := hM.prin_pos x₁ x₂ hx; dsimp [transMat]; linarith }
  have hUtr : transMat U =
      matMul (matMul (transMat E) (matMul (stepMat m a c true) (stepMat m a c false))) (transMat C) := by
    dsimp [U]
    simp only [transMat_matMul, transMat_stepMat, Bool.not_true, Bool.not_false, matMul_assoc]
  have hVtr : transMat V =
      matMul (matMul (transMat E) (matMul (stepMat m a c false) (stepMat m a c true))) (transMat C) := by
    dsimp [V]
    simp only [transMat_matMul, transMat_stepMat, Bool.not_true, Bool.not_false, matMul_assoc]
  have hres := swap_row_monotone m hm a c ha hc (htr hE) (htr hC) hj i
  change transMat U j₂ i * transMat V j₁ i ≤ transMat U j₁ i * transMat V j₂ i
  rw [hUtr, hVtr]
  exact hres

private def rowSum {m : ℕ} (M : Mat m) (i : Fin m) : ℝ :=
  ∑ j : Fin m, M i j

private lemma rowSum_pos {m : ℕ} {M : Mat m} (hM : IsStripTP2 M) (i : Fin m) :
    0 < rowSum M i := by
  unfold rowSum
  have hle : M i i ≤ ∑ j : Fin m, M i j :=
    Finset.single_le_sum (fun j _ => hM.nonneg i j) (Finset.mem_univ i)
  linarith [hM.diag_pos i]

/-- Division-free swap ratio monotonicity for row sums. -/
private lemma swap_rowSum_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {C E : Mat m} (hC : IsStripTP2 C) (hE : IsStripTP2 E) {i₁ i₂ : Fin m} (hi : i₁ < i₂) :
    let U := matMul (matMul C (matMul (stepMat m a c true) (stepMat m a c false))) E
    let V := matMul (matMul C (matMul (stepMat m a c false) (stepMat m a c true))) E
    rowSum U i₂ * rowSum V i₁ ≤ rowSum U i₁ * rowSum V i₂ := by
  intro U V
  let i0 : Fin m := ⟨0, by omega⟩
  let il : Fin m := ⟨m - 1, by omega⟩
  have hU_sum : ∀ i, rowSum U i = rowSum V i +
      c * c * (C i i0 * rowSum E i0 - C i il * rowSum E il) := by
    intro i
    simp only [rowSum]
    have : (∑ j : Fin m, U i j) - (∑ j : Fin m, V i j) =
        ∑ j : Fin m, c * c * (C i i0 * E i0 j - C i il * E il j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => swap_diff_formula m hm a c C E i j
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    linarith
  let v : Fin m → ℝ := fun s =>
    rowSum (matMul (matMul (stepMat m a c false) (stepMat m a c true)) E) s
  have hv : ∀ s, 0 ≤ v s := fun s =>
    le_of_lt (rowSum_pos (matMul_isStripTP2 (matMul_isStripTP2
      (stepMat_isStripTP2 m a c ha hc false) (stepMat_isStripTP2 m a c ha hc true)) hE) s)
  have hV_eq : ∀ i, rowSum V i = ∑ s : Fin m, C i s * v s := by
    intro i
    have hassoc : V = matMul C (matMul (matMul (stepMat m a c false) (stepMat m a c true)) E) := by
      simp [V, matMul_assoc]
    rw [rowSum, hassoc]
    simp only [matMul, v, rowSum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h0 := tp2_col_zero_le (by omega) hC v hv hi
  have hl := tp2_col_last_le (by omega) hC v hv hi
  have hdiff : rowSum U i₁ * rowSum V i₂ - rowSum U i₂ * rowSum V i₁ =
      c * c * rowSum E i0 * (C i₁ i0 * rowSum V i₂ - C i₂ i0 * rowSum V i₁) +
      c * c * rowSum E il * (C i₂ il * rowSum V i₁ - C i₁ il * rowSum V i₂) := by
    rw [hU_sum i₁, hU_sum i₂]; ring
  have hE0 := le_of_lt (rowSum_pos hE i0)
  have hEl := le_of_lt (rowSum_pos hE il)
  have ht1 : 0 ≤ c * c * rowSum E i0 * (C i₁ i0 * rowSum V i₂ - C i₂ i0 * rowSum V i₁) := by
    rw [hV_eq i₁, hV_eq i₂]; exact mul_nonneg (by positivity) (sub_nonneg.mpr h0)
  have ht2 : 0 ≤ c * c * rowSum E il * (C i₂ il * rowSum V i₁ - C i₁ il * rowSum V i₂) := by
    rw [hV_eq i₁, hV_eq i₂]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  linarith

/-- End-flip row-sum difference: `A 1 - B 1 = c (e₀ - e_{m-1})`. -/
private lemma endFlip_rowSum_diff (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (C : Mat m) (i : Fin m) :
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    rowSum (matMul C (stepMat m a c true)) i - rowSum (matMul C (stepMat m a c false)) i =
      c * (C i i0 - C i il) := by
  intro i0 il
  have h0l : i0 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i0, il] at this; omega
  have hstep : ∀ s : Fin m, rowSum (stepMat m a c true) s - rowSum (stepMat m a c false) s =
      c * ((if s = i0 then (1 : ℝ) else 0) - (if s = il then (1 : ℝ) else 0)) := by
    intro s
    have hA : rowSum (stepMat m a c true) s = a + (if s = il then 0 else c) := by
      simp only [rowSum, stepMat, ↓reduceIte, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin m, if s = j then a else (0 : ℝ)) = a := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hm'; exact absurd (Finset.mem_univ s) hm'
      have h2 : (∑ j : Fin m, if s.1 + 1 = j.1 then c else (0 : ℝ)) =
          if s = il then 0 else c := by
        by_cases hlast : s = il
        · simp only [hlast, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : il.1 + 1 ≠ j.1 := by dsimp [il]; omega
          simp [this]
        · simp only [hlast, ↓reduceIte]
          have hlt : s.1 + 1 < m := by
            have : s.1 ≠ m - 1 := fun h => hlast (Fin.ext h); omega
          let j₀ : Fin m := ⟨s.1 + 1, hlt⟩
          rw [Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro j _ hne
            have : s.1 + 1 ≠ j.1 := fun heq => hne (Fin.ext heq.symm)
            simp [this]
          · intro hm'; exact absurd (Finset.mem_univ j₀) hm'
      rw [h1, h2]
    have hB : rowSum (stepMat m a c false) s = a + (if s = i0 then 0 else c) := by
      simp only [rowSum, stepMat, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin m, if s = j then a else (0 : ℝ)) = a := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hm'; exact absurd (Finset.mem_univ s) hm'
      have h2 : (∑ j : Fin m, if j.1 + 1 = s.1 then c else (0 : ℝ)) =
          if s = i0 then 0 else c := by
        by_cases hzero : s = i0
        · simp only [hzero, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : j.1 + 1 ≠ i0.1 := by dsimp [i0]; omega
          simp [this]
        · simp only [hzero, ↓reduceIte]
          have hpos : 0 < s.1 := by
            have : s.1 ≠ 0 := fun h => hzero (Fin.ext h); omega
          let j₀ : Fin m := ⟨s.1 - 1, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · have : j₀.1 + 1 = s.1 := by dsimp [j₀]; omega
            simp [this]
          · intro j _ hne
            have : j.1 + 1 ≠ s.1 := fun heq => hne (Fin.ext (by dsimp [j₀]; omega))
            simp [this]
          · intro hm'; exact absurd (Finset.mem_univ j₀) hm'
      rw [h1, h2]
    rw [hA, hB]
    by_cases h0 : s = i0
    · subst h0; simp [h0l]
    · by_cases hl : s = il
      · subst hl; simp [Ne.symm h0l]
      · simp [h0, hl]
  have hrow_mul : ∀ M : Mat m, rowSum (matMul C M) i = ∑ s : Fin m, C i s * rowSum M s := by
    intro M
    simp only [rowSum, matMul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hrow_mul, hrow_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ s : Fin m,
      C i s * rowSum (stepMat m a c true) s - C i s * rowSum (stepMat m a c false) s =
      (if s = i0 then c * C i s else 0) - (if s = il then c * C i s else 0) := by
    intro s
    have hfac : C i s * rowSum (stepMat m a c true) s - C i s * rowSum (stepMat m a c false) s =
        C i s * (rowSum (stepMat m a c true) s - rowSum (stepMat m a c false) s) := by ring
    rw [hfac, hstep s]
    by_cases h0 : s = i0
    · subst h0; simp [h0l]; ring
    · by_cases hl : s = il
      · subst hl; simp [Ne.symm h0l]; ring
      · simp [h0, hl]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single il]
  · simp; ring
  · intro s _ hne; simp [hne]
  · intro hm'; exact absurd (Finset.mem_univ il) hm'
  · intro s _ hne; simp [hne]
  · intro hm'; exact absurd (Finset.mem_univ i0) hm'

/-- Division-free end-flip row-sum ratio monotonicity. -/
private lemma endFlip_rowSum_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {C : Mat m} (hC : IsStripTP2 C) {i₁ i₂ : Fin m} (hi : i₁ < i₂) :
    let U := matMul C (stepMat m a c true)
    let V := matMul C (stepMat m a c false)
    rowSum U i₂ * rowSum V i₁ ≤ rowSum U i₁ * rowSum V i₂ := by
  intro U V
  let i0 : Fin m := ⟨0, by omega⟩
  let il : Fin m := ⟨m - 1, by omega⟩
  have hU1 : rowSum U i₁ = rowSum V i₁ + c * (C i₁ i0 - C i₁ il) := by
    have := endFlip_rowSum_diff m hm a c C i₁; linarith
  have hU2 : rowSum U i₂ = rowSum V i₂ + c * (C i₂ i0 - C i₂ il) := by
    have := endFlip_rowSum_diff m hm a c C i₂; linarith
  let v : Fin m → ℝ := fun s => rowSum (stepMat m a c false) s
  have hv : ∀ s, 0 ≤ v s := fun s => le_of_lt (rowSum_pos (stepMat_isStripTP2 m a c ha hc false) s)
  have hV_eq : ∀ i, rowSum V i = ∑ s : Fin m, C i s * v s := by
    intro i; simp only [rowSum, v, V, matMul, Finset.mul_sum]; rw [Finset.sum_comm]
  have h0 := tp2_col_zero_le (by omega) hC v hv hi
  have hl := tp2_col_last_le (by omega) hC v hv hi
  have hdiff : rowSum U i₁ * rowSum V i₂ - rowSum U i₂ * rowSum V i₁ =
      c * (C i₁ i0 * rowSum V i₂ - C i₂ i0 * rowSum V i₁) +
      c * (C i₂ il * rowSum V i₁ - C i₁ il * rowSum V i₂) := by
    rw [hU1, hU2]; ring
  have ht1 : 0 ≤ c * (C i₁ i0 * rowSum V i₂ - C i₂ i0 * rowSum V i₁) := by
    rw [hV_eq i₁, hV_eq i₂]; exact mul_nonneg (le_of_lt hc) (sub_nonneg.mpr h0)
  have ht2 : 0 ≤ c * (C i₂ il * rowSum V i₁ - C i₁ il * rowSum V i₂) := by
    rw [hV_eq i₁, hV_eq i₂]; exact mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hl)
  linarith

/-! ### Part 1B: Meander and Return Comparison Chains (§1 continued) -/

private def IsMeander (w : List Bool) : Prop :=
  ∀ k ≤ w.length, 0 ≤ origHeight w k

private def IsReturn (w : List Bool) : Prop :=
  IsMeander w ∧ origHeight w w.length = 0

private lemma origHeight_zero (w : List Bool) : origHeight w 0 = 0 := by
  simp [origHeight]

private lemma origHeight_succ (w : List Bool) {k : ℕ} (hk : k < w.length) :
    origHeight w (k + 1) = origHeight w k + signStep w[k] := by
  simp only [origHeight, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

private lemma origHeight_append_left (u v : List Bool) {k : ℕ} (hk : k ≤ u.length) :
    origHeight (u ++ v) k = origHeight u k := by
  simp only [origHeight, List.take_append_of_le_length hk]

private lemma origHeight_append_right (u v : List Bool) (k : ℕ) :
    origHeight (u ++ v) (u.length + k) = origHeight u u.length + origHeight v k := by
  simp only [origHeight, List.take_append, List.take_of_length_le (Nat.le_add_right u.length k),
    List.take_length, Nat.add_sub_cancel_left, List.map_append, List.sum_append]

private lemma origHeight_flipWord (w : List Bool) (k : ℕ) :
    origHeight (flipWord w) k = -origHeight w k := by
  induction k with
  | zero => simp [origHeight]
  | succ k ih =>
    by_cases hk : k < w.length
    · have hk' : k < (flipWord w).length := by rw [flipWord_length]; exact hk
      rw [origHeight_succ (flipWord w) hk', origHeight_succ w hk, ih]
      have hget : (flipWord w)[k]'hk' = !(w[k]'hk) := by simp [flipWord]
      rw [hget]
      cases w[k]'hk <;> simp [signStep] <;> omega
    · have hge : w.length ≤ k := by omega
      have hge' : (flipWord w).length ≤ k := by rw [flipWord_length]; exact hge
      have h1 : (flipWord w).take (k + 1) = (flipWord w).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge']
      have h2 : w.take (k + 1) = w.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
      simp only [origHeight, h1, h2]
      exact ih

private lemma origHeight_total_eq_counts (w : List Bool) :
    origHeight w w.length = (countTrue w : ℤ) - (countFalse w : ℤ) := by
  induction w with
  | nil => simp [origHeight, countTrue, countFalse]
  | cons s rest ih =>
    simp only [origHeight, List.take_length, countTrue, countFalse] at ih ⊢
    cases s <;> simp [signStep] <;> omega

private lemma countTrue_add_countFalse (w : List Bool) :
    countTrue w + countFalse w = w.length := by
  induction w with
  | nil => simp [countTrue, countFalse]
  | cons s rest ih =>
    simp only [countTrue, countFalse] at ih ⊢
    cases s <;> simp <;> omega

private lemma counts_eq_of_length_and_height {u w : List Bool}
    (hlen : u.length = w.length) (hh : origHeight u u.length = origHeight w w.length) :
    countTrue u = countTrue w ∧ countFalse u = countFalse w := by
  have h1 := origHeight_total_eq_counts u
  have h2 := origHeight_total_eq_counts w
  have h3 := countTrue_add_countFalse u
  have h4 := countTrue_add_countFalse w
  omega

private def heightGap (u w : List Bool) : ℕ :=
  (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u k)).toNat

private lemma heightGap_swap_lt {u w pref suff : List Bool}
    (hu : u = pref ++ [false, true] ++ suff)
    (hlen : u.length = w.length)
    (hdom : ∀ k ≤ w.length, origHeight (pref ++ [true, false] ++ suff) k ≤ origHeight w k) :
    heightGap (pref ++ [true, false] ++ suff) w < heightGap u w := by
  set u' := pref ++ [true, false] ++ suff
  have hlen' : u'.length = w.length := by
    rw [← hlen, hu]; simp [u']
  have hpt : ∀ k ≤ w.length,
      origHeight u' k = origHeight u k + (if k = pref.length + 1 then 2 else 0) := by
    intro k hk
    by_cases h1 : k ≤ pref.length
    · have hne : k ≠ pref.length + 1 := by omega
      simp only [hne, ↓reduceIte, add_zero]
      rw [hu, List.append_assoc, origHeight_append_left _ _ h1]
      dsimp only [u']
      rw [List.append_assoc, origHeight_append_left _ _ h1]
    · by_cases h2 : k = pref.length + 1
      · subst h2
        simp only [↓reduceIte]
        rw [hu, List.append_assoc, origHeight_append_right]
        dsimp only [u']
        rw [List.append_assoc, origHeight_append_right]
        simp [origHeight, signStep]; omega
      · have hge : pref.length + 2 ≤ k := by omega
        obtain ⟨r, rfl⟩ : ∃ r, k = (pref ++ [false, true]).length + r := by
          refine ⟨k - (pref.length + 2), ?_⟩; simp; omega
        have hlen2 : (pref ++ [true, false]).length = (pref ++ [false, true]).length := by simp
        have hne : (pref ++ [false, true]).length + r ≠ pref.length + 1 := by simp; omega
        simp only [hne, ↓reduceIte, add_zero]
        rw [hu, origHeight_append_right]
        dsimp only [u']
        rw [← hlen2, origHeight_append_right]
        simp [origHeight, signStep]
  have hsum_eq : (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u k)) =
      (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u' k)) + 2 := by
    have hdiff : ∀ k ∈ Finset.range (w.length + 1),
        (origHeight w k - origHeight u k) - (origHeight w k - origHeight u' k) =
        if k = pref.length + 1 then (2 : ℤ) else 0 := by
      intro k hk
      have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hpt k hkle]; ring
    have hsub : (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u k)) -
        (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u' k)) = 2 := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hdiff]
      have hmem : pref.length + 1 ∈ Finset.range (w.length + 1) := by
        rw [Finset.mem_range]
        have : pref.length + 2 ≤ u.length := by rw [hu]; simp
        omega
      rw [Finset.sum_eq_single (pref.length + 1)]
      · simp
      · intro k _ hne; simp [hne]
      · intro hm'; exact absurd hmem hm'
    linarith
  have hnn' : 0 ≤ ∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u' k) :=
    Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hdom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simp only [heightGap, hsum_eq]
  omega

private lemma heightGap_endFlip_lt {u w pref : List Bool}
    (hu : u = pref ++ [false])
    (hlen : u.length = w.length)
    (hdom : ∀ k ≤ w.length, origHeight (pref ++ [true]) k ≤ origHeight w k) :
    heightGap (pref ++ [true]) w < heightGap u w := by
  set u' := pref ++ [true]
  have hpt : ∀ k ≤ w.length,
      origHeight u' k = origHeight u k + (if k = w.length then 2 else 0) := by
    intro k hk
    have hpl : pref.length + 1 = w.length := by rw [← hlen, hu]; simp
    by_cases h1 : k ≤ pref.length
    · have hne : k ≠ w.length := by omega
      simp only [hne, ↓reduceIte, add_zero]
      rw [origHeight_append_left _ _ h1, hu, origHeight_append_left _ _ h1]
    · have hk_eq : k = w.length := by omega
      subst hk_eq
      simp only [↓reduceIte]
      rw [← hpl, origHeight_append_right, hu, origHeight_append_right]
      simp [origHeight, signStep]; omega
  have hsub : (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u k)) -
      (∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u' k)) = 2 := by
    rw [← Finset.sum_sub_distrib]
    have hdiff : ∀ k ∈ Finset.range (w.length + 1),
        (origHeight w k - origHeight u k) - (origHeight w k - origHeight u' k) =
        if k = w.length then (2 : ℤ) else 0 := by
      intro k hk
      rw [hpt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [Finset.sum_congr rfl hdiff, Finset.sum_eq_single w.length]
    · simp
    · intro k _ hne; simp [hne]
    · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self w.length)) hm'
  have hnn' : 0 ≤ ∑ k ∈ Finset.range (w.length + 1), (origHeight w k - origHeight u' k) :=
    Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hdom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simp only [heightGap]
  omega

/-- Constructive single-step move from `u` toward `w` preserving height dominance `P_u ≤ P_w`. -/
private lemma dominance_step {u w : List Bool}
    (hlen : u.length = w.length) (hne : u ≠ w)
    (hdom : ∀ k ≤ w.length, origHeight u k ≤ origHeight w k) :
    (∃ pref suff : List Bool, u = pref ++ [false, true] ++ suff ∧
      (∀ k ≤ w.length, origHeight (pref ++ [true, false] ++ suff) k ≤ origHeight w k) ∧
      heightGap (pref ++ [true, false] ++ suff) w < heightGap u w) ∨
    (origHeight u u.length < origHeight w w.length ∧
     ∃ pref : List Bool, u = pref ++ [false] ∧
      (∀ k ≤ w.length, origHeight (pref ++ [true]) k ≤ origHeight w k) ∧
      heightGap (pref ++ [true]) w < heightGap u w) := by
  have hex : ∃ k, ∃ (hku : k < u.length) (hkw : k < w.length), u[k]'hku ≠ w[k]'hkw := by
    by_contra hall; push Not at hall
    apply hne
    exact List.ext_getElem hlen fun k hku hkw => hall k hku hkw
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  rcases hk_spec with ⟨hku, hkw, hk_ne⟩
  have hk_min : ∀ t < k, ∀ (htu : t < u.length) (htw : t < w.length), u[t]'htu = w[t]'htw := by
    intro t ht htu htw
    by_contra hne'
    exact Nat.find_min hex ht ⟨htu, htw, hne'⟩
  have htake : u.take k = w.take k := by
    apply List.ext_getElem
    · simp [hlen]
    · intro t ht1 ht2
      simp only [List.getElem_take]
      have htk : t < k := by simp only [List.length_take] at ht1; omega
      exact hk_min t htk (by omega) (by omega)
  have hhk : origHeight u k = origHeight w k := by simp only [origHeight, htake]
  have hdom1 := hdom (k + 1) (by omega)
  rw [origHeight_succ u hku, origHeight_succ w hkw, hhk] at hdom1
  have huk : u[k]'hku = false ∧ w[k]'hkw = true := by
    have hdom1' : origHeight w k + signStep (u[k]'hku) ≤ origHeight w k + signStep (w[k]'hkw) := hdom1
    have hne' : u[k]'hku ≠ w[k]'hkw := hk_ne
    cases hu0 : u[k]'hku <;> cases hw0 : w[k]'hkw
    · exact absurd (hu0.trans hw0.symm) hne'
    · exact ⟨rfl, rfl⟩
    · rw [hu0, hw0] at hdom1'; simp [signStep] at hdom1'; omega
    · exact absurd (hu0.trans hw0.symm) hne'
  by_cases hex_true : ∃ j, k < j ∧ ∃ hj : j < u.length, u[j]'hj = true
  · left
    let j := Nat.find hex_true
    rcases Nat.find_spec hex_true with ⟨hkj, hju, huj⟩
    have hj_min : ∀ t, k < t → t < j → ∀ ht : t < u.length, u[t]'ht = false := by
      intro t hkt htj ht
      cases hval : u[t]'ht
      · rfl
      · exfalso; exact Nat.find_min hex_true htj ⟨hkt, ht, hval⟩
    have hall_false : ∀ t, k ≤ t → t < j → ∀ ht : t < u.length, u[t]'ht = false := by
      intro t hkt htj ht
      by_cases heq : t = k
      · subst heq; exact huk.1
      · exact hj_min t (by omega) htj ht
    have hgap2 : ∀ m, k + 1 ≤ m → m ≤ j → origHeight u m + 2 ≤ origHeight w m := by
      intro m hkm hmj
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hbase : m = k
        · subst hbase
          have h1 : origHeight u (k + 1) = origHeight w k - 1 := by
            rw [origHeight_succ u hku, hhk, huk.1]; simp [signStep]; omega
          have h2 : origHeight w (k + 1) = origHeight w k + 1 := by
            rw [origHeight_succ w hkw, huk.2]; simp [signStep]; rfl
          omega
        · have hprev := ihm (by omega) (by omega)
          have hmu : m < u.length := by omega
          have hmw : m < w.length := by omega
          rw [origHeight_succ u hmu, origHeight_succ w hmw, hall_false m (by omega) (by omega) hmu]
          cases w[m]'hmw <;> simp [signStep] <;> omega
    let pref := u.take (j - 1)
    let suff := u.drop (j + 1)
    have hpref_len : pref.length = j - 1 := by simp [pref]; omega
    have hu_eq : u = pref ++ [false, true] ++ suff := by
      apply List.ext_getElem
      · simp [pref, suff]; omega
      · intro idx hi1 hi2
        have hlen_pf : (pref ++ [false, true]).length = j + 1 := by simp [pref]; omega
        by_cases h1 : idx < j - 1
        · have h1a : idx < (pref ++ [false, true]).length := by omega
          have h1b : idx < pref.length := by omega
          rw [List.getElem_append_left h1a, List.getElem_append_left h1b]
          simp [pref]
        · by_cases h2 : idx = j - 1
          · subst h2
            have h2a : j - 1 < (pref ++ [false, true]).length := by omega
            rw [List.getElem_append_left h2a, List.getElem_append_right (by omega)]
            have hidx : j - 1 - pref.length = 0 := by omega
            simp only [hidx, List.getElem_cons_zero]
            exact hall_false (j - 1) (by omega) (by omega) hi1
          · by_cases h3 : idx = j
            · subst h3
              have h3a : j < (pref ++ [false, true]).length := by omega
              rw [List.getElem_append_left h3a, List.getElem_append_right (by omega)]
              have hidx : j - pref.length = 1 := by omega
              simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
              exact huj
            · rw [List.getElem_append_right (by omega)]
              simp only [suff, List.getElem_drop]
              congr 1; omega
    have hdom' : ∀ t ≤ w.length, origHeight (pref ++ [true, false] ++ suff) t ≤ origHeight w t := by
      intro t ht
      by_cases h1 : t ≤ pref.length
      · rw [List.append_assoc, origHeight_append_left _ _ h1]
        have hu1 : origHeight u t = origHeight pref t := by
          rw [hu_eq, List.append_assoc, origHeight_append_left _ _ h1]
        rw [← hu1]; exact hdom t ht
      · by_cases h2 : t = pref.length + 1
        · have htj : t = j := by omega
          have h1' : origHeight (pref ++ [true, false] ++ suff) t = origHeight u t + 2 := by
            rw [h2, List.append_assoc, origHeight_append_right]
            have hu1 : origHeight u (pref.length + 1) = origHeight pref pref.length - 1 := by
              rw [hu_eq, List.append_assoc, origHeight_append_right]
              simp [origHeight, signStep]; omega
            rw [hu1]; simp [origHeight, signStep]; omega
          rw [h1', htj]
          exact hgap2 j (by omega) (le_refl j)
        · obtain ⟨r, rfl⟩ : ∃ r, t = (pref ++ [true, false]).length + r := by
            refine ⟨t - (pref.length + 2), ?_⟩; simp; omega
          have hlen2 : (pref ++ [true, false]).length = (pref ++ [false, true]).length := by simp
          rw [origHeight_append_right]
          have hu2 : origHeight u ((pref ++ [true, false]).length + r) =
              origHeight (pref ++ [false, true]) (pref ++ [false, true]).length + origHeight suff r := by
            rw [hu_eq, hlen2, origHeight_append_right]
          have hsame : origHeight (pref ++ [true, false]) (pref ++ [true, false]).length =
              origHeight (pref ++ [false, true]) (pref ++ [false, true]).length := by
            simp [origHeight, signStep]
          rw [hsame, ← hu2]
          exact hdom _ ht
    exact ⟨pref, suff, hu_eq, hdom', heightGap_swap_lt hu_eq hlen hdom'⟩
  · right
    push Not at hex_true
    have hall_false : ∀ t, k ≤ t → ∀ ht : t < u.length, u[t]'ht = false := by
      intro t hkt ht
      by_cases heq : t = k
      · subst heq; exact huk.1
      · cases hval : u[t]'ht
        · rfl
        · exact absurd hval (hex_true t (by omega) ht)
    have hgap2 : ∀ m, k + 1 ≤ m → m ≤ u.length → origHeight u m + 2 ≤ origHeight w m := by
      intro m hkm hmu
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hbase : m = k
        · subst hbase
          have h1 : origHeight u (k + 1) = origHeight w k - 1 := by
            rw [origHeight_succ u hku, hhk, huk.1]; simp [signStep]; omega
          have h2 : origHeight w (k + 1) = origHeight w k + 1 := by
            rw [origHeight_succ w hkw, huk.2]; simp [signStep]; rfl
          omega
        · have hprev := ihm (by omega) (by omega)
          have hmu' : m < u.length := by omega
          have hmw' : m < w.length := by omega
          rw [origHeight_succ u hmu', origHeight_succ w hmw', hall_false m (by omega) hmu']
          cases w[m]'hmw' <;> simp [signStep] <;> omega
    have hgap_end : origHeight u u.length + 2 ≤ origHeight w w.length := by
      rw [← hlen]; exact hgap2 u.length (by omega) (le_refl u.length)
    let pref := u.take (u.length - 1)
    have hu_eq : u = pref ++ [false] := by
      apply List.ext_getElem
      · simp [pref]; omega
      · intro idx hi1 hi2
        by_cases h1 : idx < u.length - 1
        · rw [List.getElem_append_left (by simp [pref]; omega)]
          simp [pref]
        · have hidx : idx = u.length - 1 := by omega
          subst hidx
          rw [List.getElem_append_right (by simp [pref])]
          have h0 : u.length - 1 - pref.length = 0 := by simp [pref]
          simp only [h0, List.getElem_singleton]
          exact hall_false (u.length - 1) (by omega) hi1
    have hdom' : ∀ t ≤ w.length, origHeight (pref ++ [true]) t ≤ origHeight w t := by
      intro t ht
      have hpl : pref.length = w.length - 1 := by simp [pref]; omega
      by_cases h1 : t ≤ pref.length
      · rw [origHeight_append_left _ _ h1]
        have hu1 : origHeight u t = origHeight pref t := by
          rw [hu_eq, origHeight_append_left _ _ h1]
        rw [← hu1]; exact hdom t ht
      · have htw : t = w.length := by omega
        subst htw
        have hlen_eq : w.length = pref.length + 1 := by omega
        rw [hlen_eq, origHeight_append_right]
        have hu1 : origHeight u u.length = origHeight pref pref.length - 1 := by
          have : u.length = pref.length + 1 := by omega
          rw [this, hu_eq, origHeight_append_right]
          simp [origHeight, signStep]; omega
        have : origHeight (pref ++ [true]) (pref.length + 1) = origHeight u u.length + 2 := by
          rw [origHeight_append_right, hu1]; simp [origHeight, signStep]; omega
        rw [← origHeight_append_right, this, ← hlen_eq]
        exact hgap_end
    exact ⟨by omega, pref, hu_eq, hdom', heightGap_endFlip_lt hu_eq hlen hdom'⟩

/-- Chained row-sum monotonicity along any height-dominated pair `u ≤ w`. -/
private lemma dominated_rowSum_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ (d : ℕ) (u w : List Bool), heightGap u w = d → u.length = w.length →
      (∀ k ≤ w.length, origHeight u k ≤ origHeight w k) →
      (∀ i₁ i₂ : Fin m, i₁ < i₂ →
        rowSum (stripMat m a c w) i₂ * rowSum (stripMat m a c u) i₁ ≤
        rowSum (stripMat m a c w) i₁ * rowSum (stripMat m a c u) i₂) ∧
      (u.head? = some false → w.head? = some true →
        let i0 : Fin m := ⟨0, by omega⟩
        let il : Fin m := ⟨m - 1, by omega⟩
        rowSum (stripMat m a c w) il * rowSum (stripMat m a c u) i0 <
        rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u) il) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u w hd hlen hdom
    by_cases heq : u = w
    · subst heq
      refine ⟨fun i₁ i₂ _ => by linarith, fun h1 h2 => by rw [h1] at h2; cases h2⟩
    · have hstep := dominance_step hlen heq hdom
      rcases hstep with ⟨pref, suff, hu_eq, hdom', hlt⟩ | ⟨_, pref, hu_eq, hdom', hlt⟩
      · set u' := pref ++ [true, false] ++ suff
        have hlen' : u'.length = w.length := by rw [← hlen, hu_eq]; simp [u']
        have hih := ih (heightGap u' w) (by omega) u' w rfl hlen' hdom'
        have hC := stripMat_isStripTP2 m a c ha hc pref
        have hE := stripMat_isStripTP2 m a c ha hc suff
        have hU_eq : stripMat m a c u' =
            matMul (matMul (stripMat m a c pref)
              (matMul (stepMat m a c true) (stepMat m a c false))) (stripMat m a c suff) := by
          simp only [u', stripMat_append, stripMat, mul_matId]
        have hV_eq : stripMat m a c u =
            matMul (matMul (stripMat m a c pref)
              (matMul (stepMat m a c false) (stepMat m a c true))) (stripMat m a c suff) := by
          rw [hu_eq]; simp only [stripMat_append, stripMat, mul_matId]
        have h1step : ∀ i₁ i₂ : Fin m, i₁ < i₂ →
            rowSum (stripMat m a c u') i₂ * rowSum (stripMat m a c u) i₁ ≤
            rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u) i₂ := by
          intro i₁ i₂ hi
          rw [hU_eq, hV_eq]
          exact swap_rowSum_monotone m hm a c ha hc hC hE hi
        have hpos_u' : ∀ i, 0 < rowSum (stripMat m a c u') i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc u') i
        have hpos_u : ∀ i, 0 < rowSum (stripMat m a c u) i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc u) i
        have hpos_w : ∀ i, 0 < rowSum (stripMat m a c w) i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc w) i
        constructor
        · intro i₁ i₂ hi
          have ha1 := hih.1 i₁ i₂ hi
          have hb1 := h1step i₁ i₂ hi
          have hp1 := hpos_u' i₁
          have hp2 := hpos_u' i₂
          have hmul : (rowSum (stripMat m a c w) i₂ * rowSum (stripMat m a c u') i₁) *
              (rowSum (stripMat m a c u') i₂ * rowSum (stripMat m a c u) i₁) ≤
              (rowSum (stripMat m a c w) i₁ * rowSum (stripMat m a c u') i₂) *
              (rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u) i₂) :=
            mul_le_mul ha1 hb1 (mul_nonneg (le_of_lt hp2) (le_of_lt (hpos_u i₁)))
              (mul_nonneg (le_of_lt (hpos_w i₁)) (le_of_lt hp2))
          have hprod_pos : 0 < rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u') i₂ :=
            mul_pos hp1 hp2
          nlinarith
        · intro hu0 hw0 i0 il
          have h0l : i0 < il := by change i0.1 < il.1; dsimp [i0, il]; omega
          cases hpref : pref with
          | nil =>
            have hU0 : rowSum (stripMat m a c u') i0 =
                rowSum (stripMat m a c u) i0 + c * c * rowSum (stripMat m a c suff) i0 := by
              rw [hU_eq, hV_eq, hpref]
              have hdiff : rowSum (matMul (matMul (matId m)
                  (matMul (stepMat m a c true) (stepMat m a c false))) (stripMat m a c suff)) i0 -
                rowSum (matMul (matMul (matId m)
                  (matMul (stepMat m a c false) (stepMat m a c true))) (stripMat m a c suff)) i0 =
                c * c * (matId m i0 i0 * rowSum (stripMat m a c suff) i0 -
                         matId m i0 il * rowSum (stripMat m a c suff) il) := by
                simp only [rowSum, ← Finset.sum_sub_distrib]
                have hsd := fun j => swap_diff_formula m hm a c (matId m) (stripMat m a c suff) i0 j
                dsimp only at hsd
                change (∑ j : Fin m, _) = _
                simp_rw [hsd]
                rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hne : i0 ≠ il := ne_of_lt h0l
              simp only [stripMat, matId, ↓reduceIte, hne, one_mul, zero_mul, sub_zero] at hdiff ⊢
              linarith
            have hUl : rowSum (stripMat m a c u') il =
                rowSum (stripMat m a c u) il - c * c * rowSum (stripMat m a c suff) il := by
              rw [hU_eq, hV_eq, hpref]
              have hdiff : rowSum (matMul (matMul (matId m)
                  (matMul (stepMat m a c true) (stepMat m a c false))) (stripMat m a c suff)) il -
                rowSum (matMul (matMul (matId m)
                  (matMul (stepMat m a c false) (stepMat m a c true))) (stripMat m a c suff)) il =
                c * c * (matId m il i0 * rowSum (stripMat m a c suff) i0 -
                         matId m il il * rowSum (stripMat m a c suff) il) := by
                simp only [rowSum, ← Finset.sum_sub_distrib]
                have hsd := fun j => swap_diff_formula m hm a c (matId m) (stripMat m a c suff) il j
                dsimp only at hsd
                change (∑ j : Fin m, _) = _
                simp_rw [hsd]
                rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hne : il ≠ i0 := ne_of_gt h0l
              simp only [stripMat, matId, ↓reduceIte, hne, one_mul, zero_mul, zero_sub] at hdiff ⊢
              linarith
            have hstrict_step : rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 <
                rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il := by
              have hE0 := rowSum_pos hE i0
              have hEl := rowSum_pos hE il
              have hu0p := hpos_u i0
              have hulp := hpos_u il
              have h1 : 0 < c * c * rowSum (stripMat m a c suff) i0 * rowSum (stripMat m a c u) il := by positivity
              have h2 : 0 < c * c * rowSum (stripMat m a c suff) il * rowSum (stripMat m a c u) i0 := by positivity
              nlinarith
            have ha1 := hih.1 i0 il h0l
            have hp1 := hpos_u' i0
            have hp2 := hpos_u' il
            have hprod_pos : 0 < rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u') il :=
              mul_pos hp1 hp2
            have hmul : (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) <
                (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) := by
              have hApos : 0 < rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il :=
                mul_pos (hpos_w i0) hp2
              have hBpos : 0 < rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 :=
                mul_pos hp2 (hpos_u i0)
              calc (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0)
                  ≤ (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) :=
                      mul_le_mul_of_nonneg_right ha1 (le_of_lt hBpos)
                _ < (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) :=
                      mul_lt_mul_of_pos_left hstrict_step hApos
            nlinarith
          | cons p ps =>
            have hu'0 : u'.head? = some false := by
              have : u.head? = some p := by rw [hu_eq, hpref]; simp
              have hp : p = false := by rw [this] at hu0; exact Option.some.inj hu0
              simp [u', hpref, hp]
            have ha1 := hih.2 hu'0 hw0
            have hb1 := h1step i0 il h0l
            have hp1 := hpos_u' i0
            have hp2 := hpos_u' il
            have hprod_pos : 0 < rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u') il :=
              mul_pos hp1 hp2
            have hmul : (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) <
                (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) := by
              have hApos : 0 < rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il :=
                mul_pos (hpos_w i0) hp2
              have hBpos : 0 < rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 :=
                mul_pos hp2 (hpos_u i0)
              calc (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0)
                  < (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) :=
                      mul_lt_mul_of_pos_right ha1 hBpos
                _ ≤ (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) :=
                      mul_le_mul_of_nonneg_left hb1 (le_of_lt hApos)
            nlinarith
      · -- End-flip branch
        set u' := pref ++ [true]
        have hlen' : u'.length = w.length := by rw [← hlen, hu_eq]; simp [u']
        have hih := ih (heightGap u' w) (by omega) u' w rfl hlen' hdom'
        have hC := stripMat_isStripTP2 m a c ha hc pref
        have hU_eq : stripMat m a c u' = matMul (stripMat m a c pref) (stepMat m a c true) := by
          simp only [u', stripMat_append, stripMat, mul_matId]
        have hV_eq : stripMat m a c u = matMul (stripMat m a c pref) (stepMat m a c false) := by
          rw [hu_eq]; simp only [stripMat_append, stripMat, mul_matId]
        have h1step : ∀ i₁ i₂ : Fin m, i₁ < i₂ →
            rowSum (stripMat m a c u') i₂ * rowSum (stripMat m a c u) i₁ ≤
            rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u) i₂ := by
          intro i₁ i₂ hi
          rw [hU_eq, hV_eq]
          exact endFlip_rowSum_monotone m hm a c ha hc hC hi
        have hpos_u' : ∀ i, 0 < rowSum (stripMat m a c u') i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc u') i
        have hpos_u : ∀ i, 0 < rowSum (stripMat m a c u) i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc u) i
        have hpos_w : ∀ i, 0 < rowSum (stripMat m a c w) i :=
          fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc w) i
        constructor
        · intro i₁ i₂ hi
          have ha1 := hih.1 i₁ i₂ hi
          have hb1 := h1step i₁ i₂ hi
          have hp1 := hpos_u' i₁
          have hp2 := hpos_u' i₂
          have hmul : (rowSum (stripMat m a c w) i₂ * rowSum (stripMat m a c u') i₁) *
              (rowSum (stripMat m a c u') i₂ * rowSum (stripMat m a c u) i₁) ≤
              (rowSum (stripMat m a c w) i₁ * rowSum (stripMat m a c u') i₂) *
              (rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u) i₂) :=
            mul_le_mul ha1 hb1 (mul_nonneg (le_of_lt hp2) (le_of_lt (hpos_u i₁)))
              (mul_nonneg (le_of_lt (hpos_w i₁)) (le_of_lt hp2))
          have hprod_pos : 0 < rowSum (stripMat m a c u') i₁ * rowSum (stripMat m a c u') i₂ :=
            mul_pos hp1 hp2
          nlinarith
        · intro hu0 hw0 i0 il
          have h0l : i0 < il := by change i0.1 < il.1; dsimp [i0, il]; omega
          cases hpref : pref with
          | nil =>
            have hU0 : rowSum (stripMat m a c u') i0 = rowSum (stripMat m a c u) i0 + c := by
              have hdiff := endFlip_rowSum_diff m hm a c (matId m) i0
              change rowSum (matMul (matId m) (stepMat m a c true)) i0 -
                rowSum (matMul (matId m) (stepMat m a c false)) i0 =
                c * (matId m i0 i0 - matId m i0 il) at hdiff
              have hne : i0 ≠ il := ne_of_lt h0l
              rw [hU_eq, hV_eq, hpref]; simp only [stripMat]
              simp only [matId, ↓reduceIte, hne, sub_zero] at hdiff
              linarith
            have hUl : rowSum (stripMat m a c u') il = rowSum (stripMat m a c u) il - c := by
              have hdiff := endFlip_rowSum_diff m hm a c (matId m) il
              change rowSum (matMul (matId m) (stepMat m a c true)) il -
                rowSum (matMul (matId m) (stepMat m a c false)) il =
                c * (matId m il i0 - matId m il il) at hdiff
              have hne : il ≠ i0 := ne_of_gt h0l
              rw [hU_eq, hV_eq, hpref]; simp only [stripMat]
              simp only [matId, ↓reduceIte, hne, zero_sub] at hdiff
              linarith
            have hstrict_step : rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 <
                rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il := by
              have hu0p := hpos_u i0
              have hulp := hpos_u il
              nlinarith
            have ha1 := hih.1 i0 il h0l
            have hp1 := hpos_u' i0
            have hp2 := hpos_u' il
            have hprod_pos : 0 < rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u') il :=
              mul_pos hp1 hp2
            have hmul : (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) <
                (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) := by
              have hApos : 0 < rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il :=
                mul_pos (hpos_w i0) hp2
              have hBpos : 0 < rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 :=
                mul_pos hp2 (hpos_u i0)
              calc (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0)
                  ≤ (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) :=
                      mul_le_mul_of_nonneg_right ha1 (le_of_lt hBpos)
                _ < (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) :=
                      mul_lt_mul_of_pos_left hstrict_step hApos
            nlinarith
          | cons p ps =>
            have hu'0 : u'.head? = some false := by
              have : u.head? = some p := by rw [hu_eq, hpref]; simp
              have hp : p = false := by rw [this] at hu0; exact Option.some.inj hu0
              simp [u', hpref, hp]
            have ha1 := hih.2 hu'0 hw0
            have hb1 := h1step i0 il h0l
            have hp1 := hpos_u' i0
            have hp2 := hpos_u' il
            have hprod_pos : 0 < rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u') il :=
              mul_pos hp1 hp2
            have hmul : (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) <
                (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) := by
              have hApos : 0 < rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il :=
                mul_pos (hpos_w i0) hp2
              have hBpos : 0 < rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0 :=
                mul_pos hp2 (hpos_u i0)
              calc (rowSum (stripMat m a c w) il * rowSum (stripMat m a c u') i0) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0)
                  < (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') il * rowSum (stripMat m a c u) i0) :=
                      mul_lt_mul_of_pos_right ha1 hBpos
                _ ≤ (rowSum (stripMat m a c w) i0 * rowSum (stripMat m a c u') il) *
                    (rowSum (stripMat m a c u') i0 * rowSum (stripMat m a c u) il) :=
                      mul_le_mul_of_nonneg_left hb1 (le_of_lt hApos)
            nlinarith

/-- Meander row-sum dominance: `f_i ≥ f_{m-1-i}` for `i ≤ revIdx i`, strict at `i = 0` when nonempty. -/
private lemma meander_rowSum_ge (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {w : List Bool} (hw : IsMeander w) :
    (∀ i : Fin m, i ≤ revIdx i → rowSum (stripMat m a c w) (revIdx i) ≤ rowSum (stripMat m a c w) i) ∧
    (w ≠ [] →
      let i0 : Fin m := ⟨0, by omega⟩
      let il : Fin m := ⟨m - 1, by omega⟩
      rowSum (stripMat m a c w) il < rowSum (stripMat m a c w) i0) := by
  have hdom : ∀ k ≤ w.length, origHeight (flipWord w) k ≤ origHeight w k := fun k hk => by
    rw [origHeight_flipWord]; have := hw k hk; omega
  have hmon := dominated_rowSum_monotone m hm a c ha hc (heightGap (flipWord w) w)
    (flipWord w) w rfl (flipWord_length w) hdom
  have hrev_row : ∀ i : Fin m, rowSum (stripMat m a c (flipWord w)) i =
      rowSum (stripMat m a c w) (revIdx i) := fun i => by
    simp only [rowSum, stripMat_flipWord, revMat]
    exact Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c w (revIdx i) j)
  have hpos : ∀ i, 0 < rowSum (stripMat m a c w) i :=
    fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc w) i
  constructor
  · intro i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · rw [← heq]
    · have h1 := hmon.1 i (revIdx i) hlt
      rw [hrev_row i, hrev_row (revIdx i), revIdx_involutive] at h1
      have hp1 := hpos i
      have hp2 := hpos (revIdx i)
      nlinarith
  · intro hne i0 il
    cases hw_eq : w with
    | nil => exact absurd hw_eq hne
    | cons s rest =>
      have hs : s = true := by
        have h1 := hw 1 (by rw [hw_eq]; simp)
        rw [hw_eq] at h1
        cases s <;> simp [origHeight, signStep] at h1 ⊢
      subst hs
      have hu0' : (flipWord w).head? = some false := by rw [hw_eq]; simp [flipWord]
      have hw0' : w.head? = some true := by rw [hw_eq]; rfl
      have hlt := hmon.2 hu0' hw0'
      dsimp only at hlt
      have hrev0 : revIdx i0 = il := by ext; simp [revIdx, i0, il]
      have hrevl : revIdx il = i0 := by ext; simp [revIdx, i0, il]
      rw [hrev_row i0, hrev_row il, hrev0, hrevl] at hlt
      have hp1 := hpos i0
      have hp2 := hpos il
      rw [← hw_eq]
      nlinarith

/-- Single-swap diagonal staircase `U_{m-1,m-1} V_{0,0} ≤ U_{0,0} V_{m-1,m-1}` using positive first off-diagonal. -/
private lemma swap_diag_staircase (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (pref suff : List Bool) :
    let u := pref ++ [false, true] ++ suff
    let u' := pref ++ [true, false] ++ suff
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    stripMat m a c u' il il * stripMat m a c u i0 i0 ≤
      stripMat m a c u' i0 i0 * stripMat m a c u il il := by
  intro u u' i0 il
  have hC := stripMat_isStripTP2 m a c ha hc pref
  have hE := stripMat_isStripTP2 m a c ha hc suff
  have hU_eq : stripMat m a c u' =
      matMul (matMul (stripMat m a c pref)
        (matMul (stepMat m a c true) (stepMat m a c false))) (stripMat m a c suff) := by
    simp only [u', stripMat_append, stripMat, mul_matId]
  have hV_eq : stripMat m a c u =
      matMul (matMul (stripMat m a c pref)
        (matMul (stepMat m a c false) (stepMat m a c true))) (stripMat m a c suff) := by
    simp only [u, stripMat_append, stripMat, mul_matId]
  have hct_u : 1 ≤ countTrue u := by simp [u, countTrue]; omega
  have hct_u' : 1 ≤ countTrue u' := by simp [u', countTrue]; omega
  have hstep_diag : ∀ k (hk : k + 1 < m),
      let ik : Fin m := ⟨k, by omega⟩
      let ik1 : Fin m := ⟨k + 1, hk⟩
      stripMat m a c u' ik1 ik1 * stripMat m a c u ik ik ≤
        stripMat m a c u' ik ik * stripMat m a c u ik1 ik1 := by
    intro k hk ik ik1
    have hlt : ik < ik1 := by change ik.1 < ik1.1; dsimp [ik, ik1]; omega
    have hcol : stripMat m a c u' ik ik1 * stripMat m a c u ik ik ≤
        stripMat m a c u' ik ik * stripMat m a c u ik ik1 := by
      rw [hU_eq, hV_eq]; exact swap_col_monotone m hm a c ha hc hC hE ik hlt
    have hrow : stripMat m a c u' ik1 ik1 * stripMat m a c u ik ik1 ≤
        stripMat m a c u' ik ik1 * stripMat m a c u ik1 ik1 := by
      rw [hU_eq, hV_eq]; exact swap_row_monotone m hm a c ha hc hC hE hlt ik1
    have hoff_u : 0 < stripMat m a c u ik ik1 := by
      rw [stripMat_pos_iff m a c ha hc]; dsimp [ik, ik1]; omega
    have hoff_u' : 0 < stripMat m a c u' ik ik1 := by
      rw [stripMat_pos_iff m a c ha hc]; dsimp [ik, ik1]; omega
    have hprod_pos : 0 < stripMat m a c u' ik ik1 * stripMat m a c u ik ik1 :=
      mul_pos hoff_u' hoff_u
    have hmul : (stripMat m a c u' ik1 ik1 * stripMat m a c u ik ik1) *
        (stripMat m a c u' ik ik1 * stripMat m a c u ik ik) ≤
        (stripMat m a c u' ik ik1 * stripMat m a c u ik1 ik1) *
        (stripMat m a c u' ik ik * stripMat m a c u ik ik1) :=
      mul_le_mul hrow hcol
        (mul_nonneg (le_of_lt hoff_u') (le_of_lt ((stripMat_isStripTP2 m a c ha hc u).diag_pos ik)))
        (mul_nonneg (le_of_lt hoff_u') (le_of_lt ((stripMat_isStripTP2 m a c ha hc u).diag_pos ik1)))
    nlinarith
  have hind : ∀ k (hk : k < m),
      let ik : Fin m := ⟨k, hk⟩
      stripMat m a c u' ik ik * stripMat m a c u i0 i0 ≤
        stripMat m a c u' i0 i0 * stripMat m a c u ik ik := by
    intro k
    induction k with
    | zero => intro _; change _ ≤ _; linarith
    | succ k ihk =>
      intro hk
      let ik : Fin m := ⟨k, by omega⟩
      let ik1 : Fin m := ⟨k + 1, hk⟩
      have h1 := ihk (by omega)
      have h2 := hstep_diag k hk
      have hd_u : 0 < stripMat m a c u ik ik := (stripMat_isStripTP2 m a c ha hc u).diag_pos ik
      have hd_u' : 0 < stripMat m a c u' ik ik := (stripMat_isStripTP2 m a c ha hc u').diag_pos ik
      have hprod_pos : 0 < stripMat m a c u' ik ik * stripMat m a c u ik ik := mul_pos hd_u' hd_u
      have hmul : (stripMat m a c u' ik1 ik1 * stripMat m a c u ik ik) *
          (stripMat m a c u' ik ik * stripMat m a c u i0 i0) ≤
          (stripMat m a c u' ik ik * stripMat m a c u ik1 ik1) *
          (stripMat m a c u' i0 i0 * stripMat m a c u ik ik) :=
        mul_le_mul h2 h1
          (mul_nonneg (le_of_lt hd_u') (le_of_lt ((stripMat_isStripTP2 m a c ha hc u).diag_pos i0)))
          (mul_nonneg (le_of_lt hd_u') (le_of_lt ((stripMat_isStripTP2 m a c ha hc u).diag_pos ik1)))
      nlinarith
  exact hind (m - 1) (by omega)

/-- Chained matrix comparison for equal-endpoint height-dominated pairs `u ≤ w` (swaps only!). -/
private lemma dominated_mat_monotone (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ (d : ℕ) (u w : List Bool), heightGap u w = d → u.length = w.length →
      origHeight u u.length = origHeight w w.length →
      (∀ k ≤ w.length, origHeight u k ≤ origHeight w k) →
      (∀ i₁ i₂ j : Fin m, i₁ < i₂ →
        stripMat m a c w i₂ j * stripMat m a c u i₁ j ≤
        stripMat m a c w i₁ j * stripMat m a c u i₂ j) ∧
      (∀ i j₁ j₂ : Fin m, j₁ < j₂ →
        stripMat m a c w i j₂ * stripMat m a c u i j₁ ≤
        stripMat m a c w i j₁ * stripMat m a c u i j₂) ∧
      (let i0 : Fin m := ⟨0, by omega⟩
       let il : Fin m := ⟨m - 1, by omega⟩
       stripMat m a c w il il * stripMat m a c u i0 i0 ≤
         stripMat m a c w i0 i0 * stripMat m a c u il il) ∧
      (u.head? = some false → w.head? = some true →
        let i0 : Fin m := ⟨0, by omega⟩
        let il : Fin m := ⟨m - 1, by omega⟩
        stripMat m a c w il il * stripMat m a c u i0 i0 <
        stripMat m a c w i0 i0 * stripMat m a c u il il) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u w hd hlen hend hdom
    by_cases heq : u = w
    · subst heq
      refine ⟨fun _ _ _ _ => by linarith, fun _ _ _ _ => by linarith,
        by linarith, fun h1 h2 => by rw [h1] at h2; cases h2⟩
    · have hstep := dominance_step hlen heq hdom
      rcases hstep with ⟨pref, suff, hu_eq, hdom', hlt⟩ | ⟨hlt_end, _⟩
      · set u' := pref ++ [true, false] ++ suff
        have hlen' : u'.length = w.length := by rw [← hlen, hu_eq]; simp [u']
        have hend' : origHeight u' u'.length = origHeight w w.length := by
          rw [← hend]
          have h1 : countTrue u' = countTrue u := by rw [hu_eq]; simp [u', countTrue]
          have h2 : countFalse u' = countFalse u := by rw [hu_eq]; simp [u', countFalse]
          rw [origHeight_total_eq_counts, origHeight_total_eq_counts, h1, h2]
        have hih := ih (heightGap u' w) (by omega) u' w rfl hlen' hend' hdom'
        have hC := stripMat_isStripTP2 m a c ha hc pref
        have hE := stripMat_isStripTP2 m a c ha hc suff
        have hU_eq : stripMat m a c u' =
            matMul (matMul (stripMat m a c pref)
              (matMul (stepMat m a c true) (stepMat m a c false))) (stripMat m a c suff) := by
          simp only [u', stripMat_append, stripMat, mul_matId]
        have hV_eq : stripMat m a c u =
            matMul (matMul (stripMat m a c pref)
              (matMul (stepMat m a c false) (stepMat m a c true))) (stripMat m a c suff) := by
          rw [hu_eq]; simp only [stripMat_append, stripMat, mul_matId]
        have hcnt_u'w := counts_eq_of_length_and_height hlen' hend'
        have hcnt_uw := counts_eq_of_length_and_height hlen hend
        have hsupp_u'w : ∀ i j : Fin m, 0 < stripMat m a c u' i j ↔ 0 < stripMat m a c w i j := by
          intro i j; rw [stripMat_pos_iff m a c ha hc, stripMat_pos_iff m a c ha hc,
            hcnt_u'w.1, hcnt_u'w.2]
        have hsupp_u'u : ∀ i j : Fin m, 0 < stripMat m a c u' i j ↔ 0 < stripMat m a c u i j := by
          intro i j; rw [stripMat_pos_iff m a c ha hc, stripMat_pos_iff m a c ha hc,
            hcnt_u'w.1, hcnt_u'w.2, hcnt_uw.1, hcnt_uw.2]
        have hnn_u := (stripMat_isStripTP2 m a c ha hc u).nonneg
        have hnn_u' := (stripMat_isStripTP2 m a c ha hc u').nonneg
        have hnn_w := (stripMat_isStripTP2 m a c ha hc w).nonneg
        have hchain : ∀ {p1 p2 q1 q2 r1 r2 : ℝ},
            0 ≤ p1 → 0 ≤ p2 → 0 ≤ q1 → 0 ≤ q2 → 0 ≤ r1 → 0 ≤ r2 →
            (0 < q1 ↔ 0 < p1) → (0 < q1 ↔ 0 < r1) →
            (0 < q2 ↔ 0 < p2) → (0 < q2 ↔ 0 < r2) →
            p2 * q1 ≤ p1 * q2 → q2 * r1 ≤ q1 * r2 → p2 * r1 ≤ p1 * r2 := by
          intro p1 p2 q1 q2 r1 r2 hp1 hp2 hq1 hq2 hr1 hr2 hqp1 hqr1 hqp2 hqr2 h1 h2
          by_cases hq1p : 0 < q1
          · by_cases hq2p : 0 < q2
            · have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
              have hprod : 0 < q1 * q2 := mul_pos hq1p hq2p
              nlinarith
            · have hq20 : q2 = 0 := le_antisymm (not_lt.mp hq2p) hq2
              have hp20 : p2 = 0 := le_antisymm (not_lt.mp (mt hqp2.mpr hq2p)) hp2
              have hr20 : r2 = 0 := le_antisymm (not_lt.mp (mt hqr2.mpr hq2p)) hr2
              simp [hp20, hr20]
          · have hq10 : q1 = 0 := le_antisymm (not_lt.mp hq1p) hq1
            have hp10 : p1 = 0 := le_antisymm (not_lt.mp (mt hqp1.mpr hq1p)) hp1
            have hr10 : r1 = 0 := le_antisymm (not_lt.mp (mt hqr1.mpr hq1p)) hr1
            simp [hp10, hr10]
        have hdiag_step :
            let i0 : Fin m := ⟨0, by omega⟩
            let il : Fin m := ⟨m - 1, by omega⟩
            stripMat m a c u' il il * stripMat m a c u i0 i0 ≤
              stripMat m a c u' i0 i0 * stripMat m a c u il il := by
          rw [hu_eq]; exact swap_diag_staircase m hm a c ha hc pref suff
        have hd_u' : ∀ i, 0 < stripMat m a c u' i i := (stripMat_isStripTP2 m a c ha hc u').diag_pos
        have hd_u : ∀ i, 0 < stripMat m a c u i i := (stripMat_isStripTP2 m a c ha hc u).diag_pos
        have hd_w : ∀ i, 0 < stripMat m a c w i i := (stripMat_isStripTP2 m a c ha hc w).diag_pos
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ j hi
          exact hchain (hnn_w i₁ j) (hnn_w i₂ j) (hnn_u' i₁ j) (hnn_u' i₂ j) (hnn_u i₁ j) (hnn_u i₂ j)
            (hsupp_u'w i₁ j) (hsupp_u'u i₁ j) (hsupp_u'w i₂ j) (hsupp_u'u i₂ j)
            (hih.1 i₁ i₂ j hi) (by rw [hU_eq, hV_eq]; exact swap_row_monotone m hm a c ha hc hC hE hi j)
        · intro i j₁ j₂ hj
          exact hchain (hnn_w i j₁) (hnn_w i j₂) (hnn_u' i j₁) (hnn_u' i j₂) (hnn_u i j₁) (hnn_u i j₂)
            (hsupp_u'w i j₁) (hsupp_u'u i j₁) (hsupp_u'w i j₂) (hsupp_u'u i j₂)
            (hih.2.1 i j₁ j₂ hj) (by rw [hU_eq, hV_eq]; exact swap_col_monotone m hm a c ha hc hC hE i hj)
        · intro i0 il
          have ha1 := hih.2.2.1
          have hb1 := hdiag_step
          have hp1 := hd_u' i0
          have hp2 := hd_u' il
          have hmul := mul_le_mul ha1 hb1
            (mul_nonneg (le_of_lt hp2) (le_of_lt (hd_u i0)))
            (mul_nonneg (le_of_lt (hd_w i0)) (le_of_lt hp2))
          have hprod : 0 < stripMat m a c u' i0 i0 * stripMat m a c u' il il := mul_pos hp1 hp2
          nlinarith
        · intro hu0 hw0 i0 il
          have h0l : i0 < il := by change i0.1 < il.1; dsimp [i0, il]; omega
          cases hpref : pref with
          | nil =>
            have hU0 : stripMat m a c u' i0 i0 =
                stripMat m a c u i0 i0 + c * c * stripMat m a c suff i0 i0 := by
              have hdiff := swap_diff_formula m hm a c (matId m) (stripMat m a c suff) i0 i0
              change matMul (matMul (matId m) (matMul (stepMat m a c true) (stepMat m a c false)))
                  (stripMat m a c suff) i0 i0 -
                matMul (matMul (matId m) (matMul (stepMat m a c false) (stepMat m a c true)))
                  (stripMat m a c suff) i0 i0 =
                c * c * (matId m i0 i0 * stripMat m a c suff i0 i0 -
                         matId m i0 il * stripMat m a c suff il i0) at hdiff
              have hne : i0 ≠ il := ne_of_lt h0l
              rw [hU_eq, hV_eq, hpref]; simp only [stripMat]
              simp only [matId, ↓reduceIte, hne, one_mul, zero_mul, sub_zero] at hdiff
              linarith
            have hUl : stripMat m a c u' il il =
                stripMat m a c u il il - c * c * stripMat m a c suff il il := by
              have hdiff := swap_diff_formula m hm a c (matId m) (stripMat m a c suff) il il
              change matMul (matMul (matId m) (matMul (stepMat m a c true) (stepMat m a c false)))
                  (stripMat m a c suff) il il -
                matMul (matMul (matId m) (matMul (stepMat m a c false) (stepMat m a c true)))
                  (stripMat m a c suff) il il =
                c * c * (matId m il i0 * stripMat m a c suff i0 il -
                         matId m il il * stripMat m a c suff il il) at hdiff
              have hne : il ≠ i0 := ne_of_gt h0l
              rw [hU_eq, hV_eq, hpref]; simp only [stripMat]
              simp only [matId, ↓reduceIte, hne, one_mul, zero_mul, zero_sub] at hdiff
              linarith
            have hstrict_step : stripMat m a c u' il il * stripMat m a c u i0 i0 <
                stripMat m a c u' i0 i0 * stripMat m a c u il il := by
              have hE0 := hE.diag_pos i0
              have hEl := hE.diag_pos il
              have hu0p := hd_u i0
              have hulp := hd_u il
              have h1 : 0 < c * c * stripMat m a c suff i0 i0 * stripMat m a c u il il := by positivity
              have h2 : 0 < c * c * stripMat m a c suff il il * stripMat m a c u i0 i0 := by positivity
              nlinarith
            have ha1 := hih.2.2.1
            have hp1 := hd_u' i0
            have hp2 := hd_u' il
            have hprod : 0 < stripMat m a c u' i0 i0 * stripMat m a c u' il il := mul_pos hp1 hp2
            have hApos : 0 < stripMat m a c w i0 i0 * stripMat m a c u' il il := mul_pos (hd_w i0) hp2
            have hBpos : 0 < stripMat m a c u' il il * stripMat m a c u i0 i0 := mul_pos hp2 (hd_u i0)
            have hmul : (stripMat m a c w il il * stripMat m a c u' i0 i0) *
                (stripMat m a c u' il il * stripMat m a c u i0 i0) <
                (stripMat m a c w i0 i0 * stripMat m a c u' il il) *
                (stripMat m a c u' i0 i0 * stripMat m a c u il il) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha1 (le_of_lt hBpos))
                (mul_lt_mul_of_pos_left hstrict_step hApos)
            nlinarith
          | cons p ps =>
            have hu'0 : u'.head? = some false := by
              have : u.head? = some p := by rw [hu_eq, hpref]; simp
              have hp : p = false := by rw [this] at hu0; exact Option.some.inj hu0
              simp [u', hpref, hp]
            have ha1 := hih.2.2.2 hu'0 hw0
            have hb1 := hdiag_step
            have hp1 := hd_u' i0
            have hp2 := hd_u' il
            have hprod : 0 < stripMat m a c u' i0 i0 * stripMat m a c u' il il := mul_pos hp1 hp2
            have hApos : 0 < stripMat m a c w i0 i0 * stripMat m a c u' il il := mul_pos (hd_w i0) hp2
            have hBpos : 0 < stripMat m a c u' il il * stripMat m a c u i0 i0 := mul_pos hp2 (hd_u i0)
            have hmul : (stripMat m a c w il il * stripMat m a c u' i0 i0) *
                (stripMat m a c u' il il * stripMat m a c u i0 i0) <
                (stripMat m a c w i0 i0 * stripMat m a c u' il il) *
                (stripMat m a c u' i0 i0 * stripMat m a c u il il) :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right ha1 hBpos)
                (mul_le_mul_of_nonneg_left hb1 (le_of_lt hApos))
            nlinarith
      · exfalso; omega

/-- Complete §1 return matrix inequalities (all division-free!). -/
private lemma return_mat_properties (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {w : List Bool} (hw : IsReturn w) :
    let K := stripMat m a c w
    (countTrue w = countFalse w) ∧
    (∀ i₁ i₂ j : Fin m, i₁ < i₂ →
      K i₂ j * K (revIdx i₁) (revIdx j) ≤ K i₁ j * K (revIdx i₂) (revIdx j)) ∧
    (∀ i j₁ j₂ : Fin m, j₁ < j₂ →
      K i j₂ * K (revIdx i) (revIdx j₁) ≤ K i j₁ * K (revIdx i) (revIdx j₂)) ∧
    (w ≠ [] →
      let i0 : Fin m := ⟨0, by omega⟩
      let il : Fin m := ⟨m - 1, by omega⟩
      K il il < K i0 i0) := by
  intro K
  have hbal : countTrue w = countFalse w := by
    have := origHeight_total_eq_counts w; have := hw.2; omega
  have hdom : ∀ k ≤ w.length, origHeight (flipWord w) k ≤ origHeight w k := fun k hk => by
    rw [origHeight_flipWord]; have := hw.1 k hk; omega
  have hend : origHeight (flipWord w) (flipWord w).length = origHeight w w.length := by
    rw [flipWord_length, origHeight_flipWord, hw.2]; simp
  have hmon := dominated_mat_monotone m hm a c ha hc (heightGap (flipWord w) w)
    (flipWord w) w rfl (flipWord_length w) hend hdom
  have hrev_eq : ∀ i j : Fin m, stripMat m a c (flipWord w) i j = K (revIdx i) (revIdx j) := by
    intro i j; simp only [K, stripMat_flipWord, revMat]
  refine ⟨hbal, ?_, ?_, ?_⟩
  · intro i₁ i₂ j hi
    simpa [K, hrev_eq] using hmon.1 i₁ i₂ j hi
  · intro i j₁ j₂ hj
    simpa [K, hrev_eq] using hmon.2.1 i j₁ j₂ hj
  · intro hne i0 il
    cases hw_eq : w with
    | nil => exact absurd hw_eq hne
    | cons s rest =>
      have hs : s = true := by
        have h1 := hw.1 1 (by rw [hw_eq]; simp)
        rw [hw_eq] at h1
        cases s <;> simp [origHeight, signStep] at h1 ⊢
      subst hs
      have hu0' : (flipWord w).head? = some false := by rw [hw_eq]; simp [flipWord]
      have hw0' : w.head? = some true := by rw [hw_eq]; rfl
      have hlt := hmon.2.2.2 hu0' hw0'
      dsimp only at hlt
      have hrev0 : revIdx i0 = il := by ext; simp [revIdx, i0, il]
      have hrevl : revIdx il = i0 := by ext; simp [revIdx, i0, il]
      rw [hrev_eq i0 i0, hrev_eq il il, hrev0, hrevl] at hlt
      have hp0 := (stripMat_isStripTP2 m a c ha hc w).diag_pos i0
      have hpl := (stripMat_isStripTP2 m a c ha hc w).diag_pos il
      nlinarith

/-- Band-path monotonicity for nonempty returns: `K_{rev i, rev j} ≤ K_{i, j}` for `i ≤ rev i, j ≤ rev j`. -/
private lemma return_diag_ge (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {w : List Bool} (hw : IsReturn w) (i j : Fin m)
    (hi : i ≤ revIdx i) (hj : j ≤ revIdx j) :
    stripMat m a c w (revIdx i) (revIdx j) ≤ stripMat m a c w i j := by
  by_cases hnil : w = []
  · subst hnil
    simp only [stripMat, matId]
    have hiff : revIdx i = revIdx j ↔ i = j := revIdx_injective.eq_iff
    by_cases hij : i = j <;> simp [hij, hiff]
  · have hprops := return_mat_properties m hm a c ha hc hw
    have hbal := hprops.1
    have hp_pos : 1 ≤ countTrue w := by
      have htot := countTrue_add_countFalse w
      have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hnil
      omega
    set K := stripMat m a c w
    have hK_nn := (stripMat_isStripTP2 m a c ha hc w).nonneg
    have hband : ∀ r s : Fin m, 0 < K r s ↔
        -(countTrue w : ℤ) ≤ (s.1 : ℤ) - (r.1 : ℤ) ∧ (s.1 : ℤ) - (r.1 : ℤ) ≤ (countTrue w : ℤ) := by
      intro r s
      simpa [K, hbal] using stripMat_pos_iff m a c ha hc w r s
    have hband_rev : ∀ r s : Fin m, 0 < K (revIdx r) (revIdx s) ↔ 0 < K r s := by
      intro r s
      rw [hband, hband]
      simp only [revIdx]; omega
    by_cases hpos : 0 < K i j
    · -- Coordinate-increasing path inside the band `|s - r| ≤ p`
      have hpath : ∀ (d : ℕ) (r₁ s₁ r₂ s₂ : Fin m),
          (r₂.1 - r₁.1) + (s₂.1 - s₁.1) = d →
          r₁ ≤ r₂ → s₁ ≤ s₂ → 0 < K r₁ s₁ → 0 < K r₂ s₂ →
          K r₂ s₂ * K (revIdx r₁) (revIdx s₁) ≤ K r₁ s₁ * K (revIdx r₂) (revIdx s₂) := by
        intro d
        induction d with
        | zero =>
          intro r₁ s₁ r₂ s₂ hd hr hs _ _
          have hr_eq : r₁ = r₂ := by ext; have : r₁.1 ≤ r₂.1 := hr; omega
          have hs_eq : s₁ = s₂ := by ext; have : s₁.1 ≤ s₂.1 := hs; omega
          subst hr_eq; subst hs_eq; linarith
        | succ d ihd =>
          intro r₁ s₁ r₂ s₂ hd hr hs h1 h2
          have hb1 := (hband r₁ s₁).mp h1
          have hb2 := (hband r₂ s₂).mp h2
          have hr' : r₁.1 ≤ r₂.1 := hr
          have hs' : s₁.1 ≤ s₂.1 := hs
          by_cases hstep_s : s₁.1 < s₂.1 ∧ (s₁.1 : ℤ) - (r₁.1 : ℤ) < (countTrue w : ℤ)
          · let s' : Fin m := ⟨s₁.1 + 1, by omega⟩
            have hs_lt : s₁ < s' := by change s₁.1 < s'.1; dsimp [s']; omega
            have hs'_le : s' ≤ s₂ := by change s'.1 ≤ s₂.1; dsimp [s']; omega
            have hs'_pos : 0 < K r₁ s' := (hband r₁ s').mpr (by dsimp [s']; omega)
            have hs'_rev : 0 < K (revIdx r₁) (revIdx s') := (hband_rev r₁ s').mpr hs'_pos
            have hcol := hprops.2.2.1 r₁ s₁ s' hs_lt
            have htail := ihd r₁ s' r₂ s₂ (by dsimp [s']; omega) hr hs'_le hs'_pos h2
            have hmul := mul_le_mul htail hcol
              (mul_nonneg (le_of_lt hs'_pos) (le_of_lt ((hband_rev r₁ s₁).mpr h1)))
              (mul_nonneg (le_of_lt hs'_pos) (le_of_lt ((hband_rev r₂ s₂).mpr h2)))
            have hprod : 0 < K r₁ s' * K (revIdx r₁) (revIdx s') := mul_pos hs'_pos hs'_rev
            nlinarith
          · have hr_lt : r₁.1 < r₂.1 := by omega
            let r' : Fin m := ⟨r₁.1 + 1, by omega⟩
            have hr_lt' : r₁ < r' := by change r₁.1 < r'.1; dsimp [r']; omega
            have hr'_le : r' ≤ r₂ := by change r'.1 ≤ r₂.1; dsimp [r']; omega
            have hr'_pos : 0 < K r' s₁ := (hband r' s₁).mpr (by dsimp [r']; omega)
            have hr'_rev : 0 < K (revIdx r') (revIdx s₁) := (hband_rev r' s₁).mpr hr'_pos
            have hrow := hprops.2.1 r₁ r' s₁ hr_lt'
            have htail := ihd r' s₁ r₂ s₂ (by dsimp [r']; omega) hr'_le hs hr'_pos h2
            have hmul := mul_le_mul htail hrow
              (mul_nonneg (le_of_lt hr'_pos) (le_of_lt ((hband_rev r₁ s₁).mpr h1)))
              (mul_nonneg (le_of_lt hr'_pos) (le_of_lt ((hband_rev r₂ s₂).mpr h2)))
            have hprod : 0 < K r' s₁ * K (revIdx r') (revIdx s₁) := mul_pos hr'_pos hr'_rev
            nlinarith
      have hpos_rev : 0 < K (revIdx i) (revIdx j) := (hband_rev i j).mpr hpos
      have hsq := hpath (((revIdx i).1 - i.1) + ((revIdx j).1 - j.1)) i j (revIdx i) (revIdx j)
        rfl hi hj hpos hpos_rev
      rw [revIdx_involutive, revIdx_involutive] at hsq
      nlinarith
    · have h0 : K i j = 0 := le_antisymm (not_lt.mp hpos) (hK_nn i j)
      have h0' : K (revIdx i) (revIdx j) = 0 :=
        le_antisymm (not_lt.mp (mt (hband_rev i j).mp hpos)) (hK_nn (revIdx i) (revIdx j))
      rw [h0, h0']

/-! ### Part 2: Unnormalized `E/O` Orthogonal Basis & Elementary Factorization (§2) -/

/-- Unnormalized orthogonal basis: `E_a = e_a + e_{\bar a}` (`2a+1 < m`),
    `e_c` (`2a+1 = m`), `O_{\bar a} = e_{\bar a} - e_a` (`2a+1 > m`). -/
private def basisVec (m : ℕ) (a i : Fin m) : ℝ :=
  if 2 * a.1 + 1 < m then
    (if i = a then 1 else 0) + (if i = revIdx a then 1 else 0)
  else if 2 * a.1 + 1 = m then
    if i = a then 1 else 0
  else
    (if i = revIdx a then 1 else 0) - (if i = a then 1 else 0)

/-- Squared norm weight of basis vector `a` (`1` on center site, `2` on paired sites). -/
private def basisWt (m : ℕ) (a : Fin m) : ℝ :=
  if 2 * a.1 + 1 = m then 1 else 2

private lemma basisWt_pos (m : ℕ) (a : Fin m) : 0 < basisWt m a := by
  unfold basisWt; split_ifs <;> norm_num

/-- Reflection parity of basis vector `a`: `+1` on symmetric (`2a+1 ≤ m`), `-1` on antisymmetric. -/
private def eoSign (m : ℕ) (a : Fin m) : ℝ :=
  if 2 * a.1 + 1 ≤ m then 1 else -1

private lemma eoSign_sq (m : ℕ) (a : Fin m) : eoSign m a * eoSign m a = 1 := by
  unfold eoSign; split_ifs <;> norm_num

private lemma basisVec_revIdx (m : ℕ) (a i : Fin m) :
    basisVec m a (revIdx i) = eoSign m a * basisVec m a i := by
  have h1 : (revIdx i = a) ↔ (i = revIdx a) :=
    ⟨fun h => by rw [← h, revIdx_involutive], fun h => by rw [h, revIdx_involutive]⟩
  have h2 : (revIdx i = revIdx a) ↔ (i = a) := revIdx_injective.eq_iff
  unfold basisVec eoSign
  by_cases hlt : 2 * a.1 + 1 < m
  · have hle : 2 * a.1 + 1 ≤ m := by omega
    simp only [hlt, hle, ↓reduceIte, h1, h2]; ring
  · by_cases heq : 2 * a.1 + 1 = m
    · have hfix : revIdx a = a := by ext; simp only [revIdx]; omega
      simp only [heq, lt_irrefl, le_refl, ↓reduceIte, h1, hfix]; ring
    · have hle : ¬(2 * a.1 + 1 ≤ m) := by omega
      simp only [hlt, heq, hle, ↓reduceIte, h1, h2]; ring

/-- Resolution of the identity in the unnormalized orthogonal `E/O` basis. -/
private lemma basisVec_completeness (m : ℕ) (i j : Fin m) :
    (∑ a : Fin m, basisVec m a i * basisVec m a j / basisWt m a) =
      if i = j then 1 else 0 := by
  have hzero : ∀ a : Fin m, a ≠ i → a ≠ revIdx i → basisVec m a i = 0 := by
    intro a h1 h2
    have h1' : i ≠ a := Ne.symm h1
    have h2' : i ≠ revIdx a := fun h => h2 (by rw [h, revIdx_involutive])
    unfold basisVec
    by_cases hlt : 2 * a.1 + 1 < m
    · simp [hlt, h1', h2']
    · by_cases heq : 2 * a.1 + 1 = m
      · simp [heq, h1']
      · simp [hlt, heq, h1', h2']
  by_cases hmid : 2 * i.1 + 1 = m
  · have hfix : revIdx i = i := by ext; simp only [revIdx]; omega
    rw [Finset.sum_eq_single i]
    · unfold basisVec basisWt
      by_cases hij : i = j
      · subst hij; simp [hmid]
      · simp [hmid, Ne.symm hij, hij]
    · intro a _ hne
      have hne' : a ≠ revIdx i := by rw [hfix]; exact hne
      rw [hzero a hne hne']; simp
    · intro hm'; exact absurd (Finset.mem_univ i) hm'
  · have hne_rev : i ≠ revIdx i := fun h => by
      have := congrArg Fin.val h; simp only [revIdx] at this; omega
    have hpair : (∑ a : Fin m, basisVec m a i * basisVec m a j / basisWt m a) =
        basisVec m i i * basisVec m i j / basisWt m i +
        basisVec m (revIdx i) i * basisVec m (revIdx i) j / basisWt m (revIdx i) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, revIdx i} : Finset (Fin m)))]
      · rw [Finset.sum_pair hne_rev]
      · intro a _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hzero a hnot.1 hnot.2]; simp
    rw [hpair]
    have hmid_rev : 2 * (revIdx i).1 + 1 ≠ m := by simp only [revIdx]; omega
    have hwt1 : basisWt m i = 2 := by simp [basisWt, hmid]
    have hwt2 : basisWt m (revIdx i) = 2 := by simp [basisWt, hmid_rev]
    rw [hwt1, hwt2]
    by_cases hlt : 2 * i.1 + 1 < m
    · have hgt_rev : ¬(2 * (revIdx i).1 + 1 < m) := by simp only [revIdx]; omega
      unfold basisVec
      simp only [hlt, hgt_rev, hmid_rev, ↓reduceIte, revIdx_involutive, hne_rev]
      by_cases hij : i = j
      · subst hij; simp [hne_rev]; ring
      · by_cases hij' : j = revIdx i
        · subst hij'; simp [hne_rev, Ne.symm hne_rev]; ring
        · simp [Ne.symm hij, hij, hij']
    · have hlt_rev : 2 * (revIdx i).1 + 1 < m := by simp only [revIdx]; omega
      unfold basisVec
      simp only [hlt, hmid, hlt_rev, ↓reduceIte, revIdx_involutive, hne_rev]
      by_cases hij : i = j
      · subst hij; simp [hne_rev]; ring
      · by_cases hij' : j = revIdx i
        · subst hij'; simp [hne_rev, Ne.symm hne_rev]; ring
        · simp [Ne.symm hij, hij, hij']

/-- Matrix representation in the `E/O` basis: `(toEO M) a b = (B_aᵀ M B_b) / wt(a)`. -/
private noncomputable def toEO {m : ℕ} (M : Mat m) : Mat m :=
  fun a b => (∑ i : Fin m, ∑ j : Fin m, basisVec m a i * M i j * basisVec m b j) / basisWt m a

/-- Column vector representation in the `E/O` basis: `(vecToEO f) a = (B_aᵀ f) / wt(a)`. -/
private noncomputable def vecToEO {m : ℕ} (f : Fin m → ℝ) : Fin m → ℝ :=
  fun a => (∑ i : Fin m, basisVec m a i * f i) / basisWt m a

/-- Row vector representation in the `E/O` basis: `(rowToEO g) a = gᵀ B_a`. -/
private def rowToEO {m : ℕ} (g : Fin m → ℝ) : Fin m → ℝ :=
  fun a => ∑ i : Fin m, g i * basisVec m a i

private def matVec {m : ℕ} (M : Mat m) (f : Fin m → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin m, M i j * f j

private lemma toEO_mul {m : ℕ} (M N : Mat m) :
    toEO (matMul M N) = matMul (toEO M) (toEO N) := by
  funext a b
  simp only [toEO, matMul]
  have hwt : basisWt m a ≠ 0 := ne_of_gt (basisWt_pos m a)
  rw [div_eq_iff hwt]
  calc ∑ i : Fin m, ∑ j : Fin m, basisVec m a i * (∑ k : Fin m, M i k * N k j) * basisVec m b j
      = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (basisVec m a i * M i k) * (N k j * basisVec m b j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (basisVec m a i * M i k) * (N l j * basisVec m b j) *
            (if k = l then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hne; simp [Ne.symm hne]
            · intro hm'; exact absurd (Finset.mem_univ k) hm'
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ c : Fin m,
          (basisVec m a i * M i k * basisVec m c k) *
          ((basisVec m c l * N l j * basisVec m b j) / basisWt m c) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [← basisVec_completeness m k l, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
    _ = (∑ c : Fin m,
          ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
          ((∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j) / basisWt m c)) *
        basisWt m a := by
            rw [Finset.sum_mul]
            have hterm : ∀ c : Fin m,
                ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                ((∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j) / basisWt m c) *
                basisWt m a =
                ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  (basisVec m a i * M i k * basisVec m c k) *
                  ((basisVec m c l * N l j * basisVec m b j) / basisWt m c) := by
              intro c
              have hcancel :
                  ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                  ((∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j) / basisWt m c) *
                  basisWt m a =
                  (∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                  (∑ l : Fin m, ∑ j : Fin m, (basisVec m c l * N l j * basisVec m b j) / basisWt m c) := by
                have hdiv : (∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j) / basisWt m c =
                    ∑ l : Fin m, ∑ j : Fin m, (basisVec m c l * N l j * basisVec m b j) / basisWt m c := by
                  simp only [div_eq_mul_inv, Finset.sum_mul]
                rw [hdiv]
                have h1 : ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                    basisWt m a = ∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k :=
                  div_mul_cancel₀ _ hwt
                calc ((∑ i, ∑ k, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                      (∑ l, ∑ j, (basisVec m c l * N l j * basisVec m b j) / basisWt m c) * basisWt m a
                    = ((∑ i, ∑ k, basisVec m a i * M i k * basisVec m c k) / basisWt m a) * basisWt m a *
                      (∑ l, ∑ j, (basisVec m c l * N l j * basisVec m b j) / basisWt m c) := by ring
                  _ = _ := by rw [h1]
              rw [hcancel]
              calc (∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                    (∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j / basisWt m c)
                  = ∑ i : Fin m, (∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                      (∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j / basisWt m c) :=
                      Finset.sum_mul ..
                _ = ∑ i : Fin m, ∑ k : Fin m, (basisVec m a i * M i k * basisVec m c k) *
                      (∑ l : Fin m, ∑ j : Fin m, basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
                _ = ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ j : Fin m,
                      (basisVec m a i * M i k * basisVec m c k) *
                      (basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun l _ => Finset.mul_sum ..
                _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                      (basisVec m a i * M i k * basisVec m c k) *
                      (basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      have h1 : ∀ k : Fin m,
                          (∑ l : Fin m, ∑ j : Fin m, (basisVec m a i * M i k * basisVec m c k) *
                            (basisVec m c l * N l j * basisVec m b j / basisWt m c)) =
                          ∑ j : Fin m, ∑ l : Fin m, (basisVec m a i * M i k * basisVec m c k) *
                            (basisVec m c l * N l j * basisVec m b j / basisWt m c) :=
                        fun _ => Finset.sum_comm
                      simp_rw [h1]
                      exact Finset.sum_comm
            simp_rw [hterm]
            calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ c : Fin m,
                  (basisVec m a i * M i k * basisVec m c k) *
                  (basisVec m c l * N l j * basisVec m b j / basisWt m c)
                = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ c : Fin m, ∑ l : Fin m,
                    (basisVec m a i * M i k * basisVec m c k) *
                    (basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                        Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                    (basisVec m a i * M i k * basisVec m c k) *
                    (basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                        Finset.sum_comm
              _ = ∑ i : Fin m, ∑ c : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                    (basisVec m a i * M i k * basisVec m c k) *
                    (basisVec m c l * N l j * basisVec m b j / basisWt m c) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                    (basisVec m a i * M i k * basisVec m c k) *
                    (basisVec m c l * N l j * basisVec m b j / basisWt m c) :=
                      Finset.sum_comm

private lemma vecToEO_matVec {m : ℕ} (M : Mat m) (f : Fin m → ℝ) :
    vecToEO (matVec M f) = matVec (toEO M) (vecToEO f) := by
  funext a
  simp only [vecToEO, toEO, matVec]
  have hwt : basisWt m a ≠ 0 := ne_of_gt (basisWt_pos m a)
  rw [div_eq_iff hwt]
  calc ∑ i : Fin m, basisVec m a i * (∑ k : Fin m, M i k * f k)
      = ∑ i : Fin m, ∑ k : Fin m, (basisVec m a i * M i k) * f k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (basisVec m a i * M i k) * f l * (if k = l then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hne; simp [Ne.symm hne]
          · intro hm'; exact absurd (Finset.mem_univ k) hm'
    _ = ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ c : Fin m,
          (basisVec m a i * M i k * basisVec m c k) *
          ((basisVec m c l * f l) / basisWt m c) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => ?_
          rw [← basisVec_completeness m k l, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
    _ = (∑ c : Fin m,
          ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
          ((∑ l : Fin m, basisVec m c l * f l) / basisWt m c)) * basisWt m a := by
          rw [Finset.sum_mul]
          have hterm : ∀ c : Fin m,
              ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
              ((∑ l : Fin m, basisVec m c l * f l) / basisWt m c) * basisWt m a =
              ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                (basisVec m a i * M i k * basisVec m c k) *
                ((basisVec m c l * f l) / basisWt m c) := by
            intro c
            have hcancel :
                ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                ((∑ l : Fin m, basisVec m c l * f l) / basisWt m c) * basisWt m a =
                (∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                (∑ l : Fin m, (basisVec m c l * f l) / basisWt m c) := by
              have hdiv : (∑ l : Fin m, basisVec m c l * f l) / basisWt m c =
                  ∑ l : Fin m, (basisVec m c l * f l) / basisWt m c := by
                simp only [div_eq_mul_inv, Finset.sum_mul]
              rw [hdiv]
              have h1 : ((∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                  basisWt m a = ∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k :=
                div_mul_cancel₀ _ hwt
              calc ((∑ i, ∑ k, basisVec m a i * M i k * basisVec m c k) / basisWt m a) *
                    (∑ l, (basisVec m c l * f l) / basisWt m c) * basisWt m a
                  = ((∑ i, ∑ k, basisVec m a i * M i k * basisVec m c k) / basisWt m a) * basisWt m a *
                    (∑ l, (basisVec m c l * f l) / basisWt m c) := by ring
                _ = _ := by rw [h1]
            rw [hcancel]
            calc (∑ i : Fin m, ∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                  (∑ l : Fin m, basisVec m c l * f l / basisWt m c)
                = ∑ i : Fin m, (∑ k : Fin m, basisVec m a i * M i k * basisVec m c k) *
                    (∑ l : Fin m, basisVec m c l * f l / basisWt m c) := Finset.sum_mul ..
              _ = ∑ i : Fin m, ∑ k : Fin m, (basisVec m a i * M i k * basisVec m c k) *
                    (∑ l : Fin m, basisVec m c l * f l / basisWt m c) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
              _ = ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                    (basisVec m a i * M i k * basisVec m c k) * (basisVec m c l * f l / basisWt m c) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                      Finset.mul_sum ..
          simp_rw [hterm]
          calc ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ c : Fin m,
                (basisVec m a i * M i k * basisVec m c k) * (basisVec m c l * f l / basisWt m c)
              = ∑ i : Fin m, ∑ k : Fin m, ∑ c : Fin m, ∑ l : Fin m,
                  (basisVec m a i * M i k * basisVec m c k) * (basisVec m c l * f l / basisWt m c) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                      Finset.sum_comm
            _ = ∑ i : Fin m, ∑ c : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  (basisVec m a i * M i k * basisVec m c k) * (basisVec m c l * f l / basisWt m c) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ c : Fin m, ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  (basisVec m a i * M i k * basisVec m c k) * (basisVec m c l * f l / basisWt m c) :=
                    Finset.sum_comm

private lemma dot_eq_eo {m : ℕ} (g f : Fin m → ℝ) :
    (∑ i : Fin m, g i * f i) = ∑ a : Fin m, rowToEO g a * vecToEO f a := by
  simp only [rowToEO, vecToEO]
  calc ∑ i : Fin m, g i * f i
      = ∑ i : Fin m, ∑ j : Fin m, g i * f j * (if i = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro hm'; exact absurd (Finset.mem_univ i) hm'
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin m,
          (g i * basisVec m a i) * ((basisVec m a j * f j) / basisWt m a) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← basisVec_completeness m i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin m, (∑ i : Fin m, g i * basisVec m a i) *
          ((∑ j : Fin m, basisVec m a j * f j) / basisWt m a) := by
          have h1 : ∀ i : Fin m,
              (∑ j : Fin m, ∑ a : Fin m, (g i * basisVec m a i) * ((basisVec m a j * f j) / basisWt m a)) =
              ∑ a : Fin m, ∑ j : Fin m, (g i * basisVec m a i) * ((basisVec m a j * f j) / basisWt m a) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hdiv : (∑ j : Fin m, basisVec m a j * f j) / basisWt m a =
              ∑ j : Fin m, (basisVec m a j * f j) / basisWt m a := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
          rw [hdiv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

private lemma toEO_revMat {m : ℕ} (M : Mat m) (a b : Fin m) :
    toEO (revMat M) a b = eoSign m a * eoSign m b * toEO M a b := by
  simp only [toEO, revMat]
  have hsum : (∑ i : Fin m, ∑ j : Fin m, basisVec m a i * M (revIdx i) (revIdx j) * basisVec m b j) =
      eoSign m a * eoSign m b *
        (∑ i : Fin m, ∑ j : Fin m, basisVec m a i * M i j * basisVec m b j) := by
    calc ∑ i : Fin m, ∑ j : Fin m, basisVec m a i * M (revIdx i) (revIdx j) * basisVec m b j
        = ∑ i : Fin m, ∑ j : Fin m, basisVec m a (revIdx i) * M i (revIdx j) * basisVec m b j := by
            have h := Equiv.sum_comp (revEquiv m)
              (fun i => ∑ j : Fin m, basisVec m a (revIdx i) * M i (revIdx j) * basisVec m b j)
            refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans h
            simp [revEquiv, revIdx_involutive]
      _ = ∑ i : Fin m, ∑ j : Fin m, basisVec m a (revIdx i) * M i j * basisVec m b (revIdx j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := Equiv.sum_comp (revEquiv m)
              (fun j => basisVec m a (revIdx i) * M i j * basisVec m b (revIdx j))
            refine (Finset.sum_congr rfl fun j _ => ?_).trans h
            simp [revEquiv, revIdx_involutive]
      _ = eoSign m a * eoSign m b *
            (∑ i : Fin m, ∑ j : Fin m, basisVec m a i * M i j * basisVec m b j) := by
            simp_rw [basisVec_revIdx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

private def revVec {m : ℕ} (f : Fin m → ℝ) : Fin m → ℝ :=
  fun i => f (revIdx i)

private lemma vecToEO_revVec {m : ℕ} (f : Fin m → ℝ) (a : Fin m) :
    vecToEO (revVec f) a = eoSign m a * vecToEO f a := by
  simp only [vecToEO, revVec]
  have hsum : (∑ i : Fin m, basisVec m a i * f (revIdx i)) =
      eoSign m a * (∑ i : Fin m, basisVec m a i * f i) := by
    calc ∑ i : Fin m, basisVec m a i * f (revIdx i)
        = ∑ i : Fin m, basisVec m a (revIdx i) * f i := by
            have h := Equiv.sum_comp (revEquiv m) (fun i => basisVec m a (revIdx i) * f i)
            refine (Finset.sum_congr rfl fun i _ => ?_).trans h
            simp [revEquiv, revIdx_involutive]
      _ = eoSign m a * (∑ i : Fin m, basisVec m a i * f i) := by
            simp_rw [basisVec_revIdx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma rowToEO_revVec {m : ℕ} (g : Fin m → ℝ) (a : Fin m) :
    rowToEO (revVec g) a = eoSign m a * rowToEO g a := by
  simp only [rowToEO, revVec]
  calc ∑ i : Fin m, g (revIdx i) * basisVec m a i
      = ∑ i : Fin m, g i * basisVec m a (revIdx i) := by
          have h := Equiv.sum_comp (revEquiv m) (fun i => g i * basisVec m a (revIdx i))
          refine (Finset.sum_congr rfl fun i _ => ?_).trans h
          simp [revEquiv, revIdx_involutive]
    _ = eoSign m a * (∑ i : Fin m, g i * basisVec m a i) := by
          simp_rw [basisVec_revIdx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Astra's elementary polynomial factorization (zero `sqrt`, zero `cosh`/`sinh`!):
    `x(x + t - y - z) = (x - y)(x - z) + (xt - yz)`,
    `y(x - t - y + z) = (x - y)(y - z) + (xz - ty)`,
    `z(x - t - z + y) = (x - z)(z - y) + (xy - tz)`. -/
private lemma elem_quad_nonneg {x y z t : ℝ}
    (ht : 0 ≤ t) (htx : t ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsupp : y = 0 ↔ z = 0)
    (hdet : y * z ≤ x * t) (hxy : t * z ≤ x * y) (hxz : t * y ≤ x * z) :
    y + z ≤ x + t ∧ y - z ≤ x - t ∧ z - y ≤ x - t := by
  by_cases hy0 : y = 0
  · have hz0 : z = 0 := hsupp.mp hy0
    subst hy0; subst hz0; constructor <;> [linarith; exact ⟨by linarith, by linarith⟩]
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm (mt hsupp.mpr hy0))
    have hx : 0 ≤ x := le_trans ht htx
    have hxy_ge : y ≤ x := by
      have h1 : y * y * z ≤ x * x * z := by
        calc y * y * z = (y * z) * y := by ring
          _ ≤ (x * t) * y := mul_le_mul_of_nonneg_right hdet hy
          _ = x * (t * y) := by ring
          _ ≤ x * (x * z) := mul_le_mul_of_nonneg_left hxz hx
          _ = x * x * z := by ring
      nlinarith
    have hxz_ge : z ≤ x := by
      have h1 : z * z * y ≤ x * x * y := by
        calc z * z * y = (y * z) * z := by ring
          _ ≤ (x * t) * z := mul_le_mul_of_nonneg_right hdet hz
          _ = x * (t * z) := by ring
          _ ≤ x * (x * y) := mul_le_mul_of_nonneg_left hxy hx
          _ = x * x * y := by ring
      nlinarith
    have hxpos : 0 < x := lt_of_lt_of_le hypos hxy_ge
    have hsum : y + z ≤ x + t := by
      have hfac : x * (x + t - y - z) = (x - y) * (x - z) + (x * t - y * z) := by ring
      have hnn : 0 ≤ x * (x + t - y - z) := by
        rw [hfac]; exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have hdiff1 : y - z ≤ x - t := by
      by_cases hyz : z ≤ y
      · have hfac : y * (x - t - y + z) = (x - y) * (y - z) + (x * z - t * y) := by ring
        have hnn : 0 ≤ y * (x - t - y + z) := by
          rw [hfac]; exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        nlinarith
      · linarith
    have hdiff2 : z - y ≤ x - t := by
      by_cases hzy : y ≤ z
      · have hfac : z * (x - t - z + y) = (x - z) * (z - y) + (x * y - t * z) := by ring
        have hnn : 0 ≤ z * (x - t - z + y) := by
          rw [hfac]; exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        nlinarith
      · linarith
    exact ⟨hsum, hdiff1, hdiff2⟩

/-- Strict endpoint version of Astra's elementary factorization (`t < x` and `yz < xt`). -/
private lemma elem_quad_strict {x y z t : ℝ}
    (ht : 0 ≤ t) (htx : t < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsupp : y = 0 ↔ z = 0)
    (hdet : y * z < x * t) (hxy : t * z ≤ x * y) (hxz : t * y ≤ x * z) :
    y - z < x - t ∧ z - y < x - t := by
  by_cases hy0 : y = 0
  · have hz0 : z = 0 := hsupp.mp hy0
    subst hy0; subst hz0; exact ⟨by linarith, by linarith⟩
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm (mt hsupp.mpr hy0))
    have hge := elem_quad_nonneg ht (le_of_lt htx) hy hz hsupp (le_of_lt hdet) hxy hxz
    have hxy_lt : y < x := by
      have hx : 0 ≤ x := by linarith
      have h1 : y * y * z < x * x * z := by
        calc y * y * z = (y * z) * y := by ring
          _ < (x * t) * y := mul_lt_mul_of_pos_right hdet hypos
          _ = x * (t * y) := by ring
          _ ≤ x * (x * z) := mul_le_mul_of_nonneg_left hxz hx
          _ = x * x * z := by ring
      nlinarith
    have hxz_lt : z < x := by
      have hx : 0 ≤ x := by linarith
      have h1 : z * z * y < x * x * y := by
        calc z * z * y = (y * z) * z := by ring
          _ < (x * t) * z := mul_lt_mul_of_pos_right hdet hzpos
          _ = x * (t * z) := by ring
          _ ≤ x * (x * y) := mul_le_mul_of_nonneg_left hxy hx
          _ = x * x * y := by ring
      nlinarith
    constructor
    · by_cases hyz : z < y
      · have hfac : y * (x - t - y + z) = (x - y) * (y - z) + (x * z - t * y) := by ring
        have hpos : 0 < y * (x - t - y + z) := by
          rw [hfac]
          have h1 : 0 < (x - y) * (y - z) := mul_pos (by linarith) (by linarith)
          linarith
        nlinarith
      · linarith
    · by_cases hzy : y < z
      · have hfac : z * (x - t - z + y) = (x - z) * (z - y) + (x * y - t * z) := by ring
        have hpos : 0 < z * (x - t - z + y) := by
          rw [hfac]
          have h1 : 0 < (x - z) * (z - y) := mul_pos (by linarith) (by linarith)
          linarith
        nlinarith
      · linarith

/-- Explicit evaluation of `basisVec` bilinear form `∑ i, basisVec m a i * f i`. -/
private lemma sum_basisVec_mul (m : ℕ) (a : Fin m) (f : Fin m → ℝ) :
    (∑ i : Fin m, basisVec m a i * f i) =
      if 2 * a.1 + 1 < m then f a + f (revIdx a)
      else if 2 * a.1 + 1 = m then f a
      else f (revIdx a) - f a := by
  unfold basisVec
  by_cases hlt : 2 * a.1 + 1 < m
  · have hne : a ≠ revIdx a := fun h => by
      have := congrArg Fin.val h; simp only [revIdx] at this; omega
    simp only [hlt, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single (revIdx a)]
    · simp
    · intro i _ hne'; simp [hne']
    · intro hm'; exact absurd (Finset.mem_univ (revIdx a)) hm'
    · intro i _ hne'; simp [hne']
    · intro hm'; exact absurd (Finset.mem_univ a) hm'
  · by_cases heq : 2 * a.1 + 1 = m
    · simp only [heq, lt_irrefl, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne'; simp [hne']
      · intro hm'; exact absurd (Finset.mem_univ a) hm'
    · simp only [hlt, heq, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (revIdx a), Finset.sum_eq_single a]
      · simp
      · intro i _ hne'; simp [hne']
      · intro hm'; exact absurd (Finset.mem_univ a) hm'
      · intro i _ hne'; simp [hne']
      · intro hm'; exact absurd (Finset.mem_univ (revIdx a)) hm'

/-- §2 Claim (meander vector): `vecToEO (K_w 1)` is entrywise `≥ 0`, with strictly positive
    `E₁` (`a = 0`) coordinate always and strictly positive `O₁` (`a = m - 1`) coordinate when nonempty. -/
private lemma meander_vecToEO_nonneg (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {w : List Bool} (hw : IsMeander w) :
    let f := rowSum (stripMat m a c w)
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    (∀ k : Fin m, 0 ≤ vecToEO f k) ∧
    0 < vecToEO f i0 ∧
    (w ≠ [] → 0 < vecToEO f il) := by
  intro f i0 il
  have hge := meander_rowSum_ge m hm a c ha hc hw
  have hpos : ∀ i, 0 < f i := fun i => rowSum_pos (stripMat_isStripTP2 m a c ha hc w) i
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold vecToEO
    refine div_nonneg ?_ (le_of_lt (basisWt_pos m k))
    rw [sum_basisVec_mul]
    by_cases hlt : 2 * k.1 + 1 < m
    · simp only [hlt, ↓reduceIte]; linarith [hpos k, hpos (revIdx k)]
    · by_cases heq : 2 * k.1 + 1 = m
      · simp only [heq, lt_irrefl, ↓reduceIte]; exact le_of_lt (hpos k)
      · simp only [hlt, heq, ↓reduceIte]
        have hle : revIdx k ≤ revIdx (revIdx k) := by
          rw [revIdx_involutive]; change (revIdx k).1 ≤ k.1; simp only [revIdx]; omega
        have := hge.1 (revIdx k) hle
        rw [revIdx_involutive] at this
        linarith
  · unfold vecToEO
    refine div_pos ?_ (basisWt_pos m i0)
    rw [sum_basisVec_mul]
    have hlt : 2 * i0.1 + 1 < m := by dsimp [i0]; omega
    simp only [hlt, ↓reduceIte]
    linarith [hpos i0, hpos (revIdx i0)]
  · intro hne
    unfold vecToEO
    refine div_pos ?_ (basisWt_pos m il)
    rw [sum_basisVec_mul]
    have hlt : ¬(2 * il.1 + 1 < m) := by dsimp [il]; omega
    have heq : ¬(2 * il.1 + 1 = m) := by dsimp [il]; omega
    have hrevl : revIdx il = i0 := by ext; simp [revIdx, i0, il]
    simp only [hlt, heq, ↓reduceIte, hrevl]
    linarith [hge.2 hne]

/-- §2 Claim (return matrix): `toEO K_w` is entrywise `≥ 0`; for `E₁ = 0`, `(0,0) > 0`;
    for nonempty returns, both `(0, m-1)` and `(m-1, 0)` are strictly positive. -/
private lemma return_toEO_nonneg (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {w : List Bool} (hw : IsReturn w) :
    let K := stripMat m a c w
    let i0 : Fin m := ⟨0, by omega⟩
    let il : Fin m := ⟨m - 1, by omega⟩
    (∀ p q : Fin m, 0 ≤ toEO K p q) ∧
    0 < toEO K i0 i0 ∧
    (w ≠ [] → 0 < toEO K i0 il ∧ 0 < toEO K il i0) := by
  intro K i0 il
  have htp := stripMat_isStripTP2 m a c ha hc w
  have hprops := return_mat_properties m hm a c ha hc hw
  have hbal := hprops.1
  have hband_rev : ∀ r s : Fin m, K r s = 0 ↔ K (revIdx r) (revIdx s) = 0 := by
    intro r s
    have h1 := stripMat_pos_iff m a c ha hc w r s
    have h2 := stripMat_pos_iff m a c ha hc w (revIdx r) (revIdx s)
    have hnn1 := htp.nonneg r s
    have hnn2 := htp.nonneg (revIdx r) (revIdx s)
    constructor
    · intro h0
      have hnp : ¬(0 < K r s) := by linarith
      have hnp' : ¬(0 < K (revIdx r) (revIdx s)) := by
        rw [h2]; intro h; apply hnp; rw [h1]; simp only [revIdx] at h; omega
      exact le_antisymm (not_lt.mp hnp') hnn2
    · intro h0
      have hnp : ¬(0 < K (revIdx r) (revIdx s)) := by linarith
      have hnp' : ¬(0 < K r s) := by
        rw [h1]; intro h; apply hnp; rw [h2]; simp only [revIdx]; omega
      exact le_antisymm (not_lt.mp hnp') hnn1
  -- Paired-index helper: for `r < revIdx r` and `s < revIdx s`, all four E/O combinations are ≥ 0.
  have hblock : ∀ (r s : Fin m), r < revIdx r → s < revIdx s →
      let x := K r s; let y := K r (revIdx s); let z := K (revIdx r) s; let t := K (revIdx r) (revIdx s)
      0 ≤ x + y + z + t ∧ 0 ≤ x - y - z + t ∧ 0 ≤ x - y + z - t ∧ 0 ≤ x + y - z - t := by
    intro r s hr hs x y z t
    have hx_nn := htp.nonneg r s
    have hy_nn := htp.nonneg r (revIdx s)
    have hz_nn := htp.nonneg (revIdx r) s
    have ht_nn := htp.nonneg (revIdx r) (revIdx s)
    have htx : t ≤ x := return_diag_ge m hm a c ha hc hw r s (le_of_lt hr) (le_of_lt hs)
    have hdet : y * z ≤ x * t := htp.tp2 r (revIdx r) s (revIdx s) hr hs
    have hxy : t * z ≤ x * y := by
      have := hprops.2.1 r (revIdx r) (revIdx s) hr
      rw [revIdx_involutive, revIdx_involutive] at this
      dsimp only [x, y, z, t]; linarith
    have hxz : t * y ≤ x * z := by
      have := hprops.2.2.1 (revIdx r) s (revIdx s) hs
      rw [revIdx_involutive, revIdx_involutive] at this
      dsimp only [x, y, z, t]; linarith
    have hsupp : y = 0 ↔ z = 0 := by
      simpa [y, z, revIdx_involutive] using hband_rev r (revIdx s)
    have hq := elem_quad_nonneg ht_nn htx hy_nn hz_nn hsupp hdet hxy hxz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Center-row helper: `K c (revIdx s) ≤ K c s` when `revIdx c = c` and `s < revIdx s`.
  have hmid_row : ∀ (cIdx s : Fin m), revIdx cIdx = cIdx → s < revIdx s →
      K cIdx (revIdx s) ≤ K cIdx s := by
    intro cIdx s hcIdx hs
    have h1 := hprops.2.2.1 cIdx s (revIdx s) hs
    rw [hcIdx, revIdx_involutive] at h1
    have hnn1 := htp.nonneg cIdx s
    have hnn2 := htp.nonneg cIdx (revIdx s)
    nlinarith
  have hmid_col : ∀ (r cIdx : Fin m), revIdx cIdx = cIdx → r < revIdx r →
      K (revIdx r) cIdx ≤ K r cIdx := by
    intro r cIdx hcIdx hr
    have h1 := hprops.2.1 r (revIdx r) cIdx hr
    rw [hcIdx, revIdx_involutive] at h1
    have hnn1 := htp.nonneg r cIdx
    have hnn2 := htp.nonneg (revIdx r) cIdx
    nlinarith
  -- Double sum formula via `sum_basisVec_mul`
  have hbilin : ∀ p q : Fin m,
      (∑ i : Fin m, ∑ j : Fin m, basisVec m p i * K i j * basisVec m q j) =
        ∑ i : Fin m, basisVec m p i * (∑ j : Fin m, basisVec m q j * K i j) := by
    intro p q
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    unfold toEO
    refine div_nonneg ?_ (le_of_lt (basisWt_pos m p))
    rw [hbilin, sum_basisVec_mul]
    simp_rw [sum_basisVec_mul]
    by_cases hp1 : 2 * p.1 + 1 < m <;> by_cases hq1 : 2 * q.1 + 1 < m
    · simp only [hp1, hq1, ↓reduceIte]
      have hb := hblock p q (by change p.1 < (revIdx p).1; simp only [revIdx]; omega)
        (by change q.1 < (revIdx q).1; simp only [revIdx]; omega)
      dsimp only at hb; linarith
    · by_cases hq2 : 2 * q.1 + 1 = m
      · simp only [hp1, hq2, lt_irrefl, ↓reduceIte]
        linarith [htp.nonneg p q, htp.nonneg (revIdx p) q]
      · simp only [hp1, hq1, hq2, ↓reduceIte]
        have hb := hblock p (revIdx q) (by change p.1 < (revIdx p).1; simp only [revIdx]; omega)
          (by change (revIdx q).1 < (revIdx (revIdx q)).1; rw [revIdx_involutive]; simp only [revIdx]; omega)
        dsimp only at hb; rw [revIdx_involutive] at hb
        linarith
    · by_cases hp2 : 2 * p.1 + 1 = m
      · simp only [hp2, hq1, lt_irrefl, ↓reduceIte]
        linarith [htp.nonneg p q, htp.nonneg p (revIdx q)]
      · simp only [hp1, hp2, hq1, ↓reduceIte]
        have hb := hblock (revIdx p) q
          (by change (revIdx p).1 < (revIdx (revIdx p)).1; rw [revIdx_involutive]; simp only [revIdx]; omega)
          (by change q.1 < (revIdx q).1; simp only [revIdx]; omega)
        dsimp only at hb; rw [revIdx_involutive] at hb
        linarith
    · by_cases hp2 : 2 * p.1 + 1 = m <;> by_cases hq2 : 2 * q.1 + 1 = m
      · simp only [hp2, hq2, lt_irrefl, ↓reduceIte]
        exact htp.nonneg p q
      · simp only [hp2, hq1, hq2, lt_irrefl, ↓reduceIte]
        have hfix : revIdx p = p := by ext; simp only [revIdx]; omega
        have hqlt : revIdx q < revIdx (revIdx q) := by
          rw [revIdx_involutive]; change (revIdx q).1 < q.1; simp only [revIdx]; omega
        have hm' := hmid_row p (revIdx q) hfix hqlt
        rw [revIdx_involutive] at hm'; linarith
      · simp only [hp1, hp2, hq2, lt_irrefl, ↓reduceIte]
        have hfix : revIdx q = q := by ext; simp only [revIdx]; omega
        have hplt : revIdx p < revIdx (revIdx p) := by
          rw [revIdx_involutive]; change (revIdx p).1 < p.1; simp only [revIdx]; omega
        have hm' := hmid_col (revIdx p) q hfix hplt
        rw [revIdx_involutive] at hm'; linarith
      · simp only [hp1, hp2, hq1, hq2, ↓reduceIte]
        have hb := hblock (revIdx p) (revIdx q)
          (by change (revIdx p).1 < (revIdx (revIdx p)).1; rw [revIdx_involutive]; simp only [revIdx]; omega)
          (by change (revIdx q).1 < (revIdx (revIdx q)).1; rw [revIdx_involutive]; simp only [revIdx]; omega)
        dsimp only at hb; rw [revIdx_involutive, revIdx_involutive] at hb
        linarith
  · -- Strict positivity of `(E₁, E₁)` entry `(0, 0)`
    unfold toEO
    refine div_pos ?_ (basisWt_pos m i0)
    rw [hbilin, sum_basisVec_mul]
    simp_rw [sum_basisVec_mul]
    have h0lt : 2 * i0.1 + 1 < m := by dsimp [i0]; omega
    simp only [h0lt, ↓reduceIte]
    have hd0 := htp.diag_pos i0
    have hnn1 := htp.nonneg i0 (revIdx i0)
    have hnn2 := htp.nonneg (revIdx i0) i0
    have hnn3 := htp.nonneg (revIdx i0) (revIdx i0)
    linarith
  · -- Strict positivity of `(E₁, O₁)` and `(O₁, E₁)` for nonempty returns
    intro hne
    have h0lt : 2 * i0.1 + 1 < m := by dsimp [i0]; omega
    have hllt1 : ¬(2 * il.1 + 1 < m) := by dsimp [il]; omega
    have hllt2 : ¬(2 * il.1 + 1 = m) := by dsimp [il]; omega
    have hrev0 : revIdx i0 = il := by ext; simp [revIdx, i0, il]
    have hrevl : revIdx il = i0 := by ext; simp [revIdx, i0, il]
    have h0l : i0 < il := by change i0.1 < il.1; dsimp [i0, il]; omega
    have htx : K il il < K i0 i0 := hprops.2.2.2 hne
    have hdet : K i0 il * K il i0 < K i0 i0 * K il il := htp.prin_pos i0 il h0l
    have hxy : K il il * K il i0 ≤ K i0 i0 * K i0 il := by
      have := hprops.2.1 i0 il il h0l
      rw [hrev0, hrevl] at this; linarith
    have hxz : K il il * K i0 il ≤ K i0 i0 * K il i0 := by
      have := hprops.2.2.1 il i0 il h0l
      rw [hrev0, hrevl] at this; linarith
    have hsupp : K i0 il = 0 ↔ K il i0 = 0 := by
      simpa [hrev0, hrevl] using hband_rev i0 il
    have hstr := elem_quad_strict (htp.nonneg il il) htx (htp.nonneg i0 il) (htp.nonneg il i0)
      hsupp hdet hxy hxz
    constructor
    · unfold toEO
      refine div_pos ?_ (basisWt_pos m i0)
      rw [hbilin, sum_basisVec_mul]; simp_rw [sum_basisVec_mul]
      simp only [h0lt, hllt1, hllt2, ↓reduceIte, hrev0, hrevl]
      linarith
    · unfold toEO
      refine div_pos ?_ (basisWt_pos m il)
      rw [hbilin, sum_basisVec_mul]; simp_rw [sum_basisVec_mul]
      simp only [h0lt, hllt1, hllt2, ↓reduceIte, hrev0, hrevl]
      linarith

/-! ### Part 3: Level Decomposition, Strict Folding (`SI-05b`) & Unique Optimality (`SI-05c`, `SI-05d`) -/

private def foldWordFrom (h₀ b : ℤ) : List Bool → List Bool
  | [] => []
  | s :: rest =>
    let h₁ := h₀ + signStep s
    decide (|h₀ - b| < |h₁ - b|) :: foldWordFrom h₁ b rest

private lemma foldWordFrom_length (h₀ b : ℤ) (w : List Bool) :
    (foldWordFrom h₀ b w).length = w.length := by
  induction w generalizing h₀ with
  | nil => simp [foldWordFrom]
  | cons s rest ih => simp [foldWordFrom, ih]

private lemma foldWordFrom_append (h₀ b : ℤ) (u v : List Bool) :
    foldWordFrom h₀ b (u ++ v) =
      foldWordFrom h₀ b u ++ foldWordFrom (h₀ + origHeight u u.length) b v := by
  induction u generalizing h₀ with
  | nil => simp [foldWordFrom, origHeight]
  | cons s rest ih =>
    simp only [List.cons_append, foldWordFrom]
    congr 1
    rw [ih (h₀ + signStep s)]
    congr 2
    simp only [origHeight, List.take_length, List.map_cons, List.sum_cons]
    omega

private lemma foldWordFrom_getElem (h₀ b : ℤ) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (foldWordFrom h₀ b w)[k]'(by rw [foldWordFrom_length]; exact hk) =
      decide (|h₀ + origHeight w k - b| < |h₀ + origHeight w (k + 1) - b|) := by
  induction w generalizing h₀ k with
  | nil => cases hk
  | cons s rest ih =>
    cases k with
    | zero =>
      simp [foldWordFrom, origHeight]
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [foldWordFrom, List.getElem_cons_succ]
      rw [ih (h₀ + signStep s) k' hk']
      have h1 : origHeight (s :: rest) (k' + 1) = signStep s + origHeight rest k' := by
        simp [origHeight]
      have h2 : origHeight (s :: rest) (k' + 2) = signStep s + origHeight rest (k' + 1) := by
        simp [origHeight]
      rw [h1, h2]
      have ha : h₀ + signStep s + origHeight rest k' - b =
          h₀ + (signStep s + origHeight rest k') - b := by omega
      have hb : h₀ + signStep s + origHeight rest (k' + 1) - b =
          h₀ + (signStep s + origHeight rest (k' + 1)) - b := by omega
      rw [ha, hb]

private lemma foldWordFrom_zero_eq (b : ℤ) (w : List Bool) :
    foldWordFrom 0 b w = foldWord w b := by
  apply List.ext_getElem
  · simp [foldWordFrom_length, foldWord]
  · intro k hk1 hk2
    have hk : k < w.length := by rw [foldWordFrom_length] at hk1; exact hk1
    rw [foldWordFrom_getElem 0 b w k hk]
    simp [foldWord]

private lemma foldWordFrom_ge (h₀ b : ℤ) (w : List Bool)
    (hge : ∀ k ≤ w.length, b ≤ h₀ + origHeight w k) :
    foldWordFrom h₀ b w = w := by
  apply List.ext_getElem
  · exact foldWordFrom_length h₀ b w
  · intro k hk1 hk2
    rw [foldWordFrom_getElem h₀ b w k hk2]
    have h1 := hge k (by omega)
    have h2 := hge (k + 1) (by omega)
    rw [origHeight_succ w hk2] at h2 ⊢
    have hab1 : |h₀ + origHeight w k - b| = h₀ + origHeight w k - b :=
      abs_of_nonneg (by omega)
    have hab2 : |h₀ + (origHeight w k + signStep (w[k]'hk2)) - b| =
        h₀ + (origHeight w k + signStep (w[k]'hk2)) - b :=
      abs_of_nonneg (by omega)
    rw [hab1, hab2]
    cases w[k]'hk2 <;> simp [signStep]

private lemma foldWordFrom_le (h₀ b : ℤ) (w : List Bool)
    (hle : ∀ k ≤ w.length, h₀ + origHeight w k ≤ b) :
    foldWordFrom h₀ b w = flipWord w := by
  apply List.ext_getElem
  · simp [foldWordFrom_length, flipWord_length]
  · intro k hk1 hk2
    have hk : k < w.length := by rw [flipWord_length] at hk2; exact hk2
    rw [foldWordFrom_getElem h₀ b w k hk]
    have h1 := hle k (by omega)
    have h2 := hle (k + 1) (by omega)
    rw [origHeight_succ w hk] at h2 ⊢
    simp only [flipWord, List.getElem_map]
    have hab1 : |h₀ + origHeight w k - b| = -(h₀ + origHeight w k - b) :=
      abs_of_nonpos (by omega)
    have hab2 : |h₀ + (origHeight w k + signStep (w[k]'hk)) - b| =
        -(h₀ + (origHeight w k + signStep (w[k]'hk)) - b) :=
      abs_of_nonpos (by omega)
    rw [hab1, hab2]
    cases w[k]'hk <;> simp [signStep]

private lemma origHeight_foldWordFrom (h₀ b : ℤ) (w : List Bool) :
    ∀ k ≤ w.length, origHeight (foldWordFrom h₀ b w) k = |h₀ + origHeight w k - b| - |h₀ - b| := by
  intro k
  induction k with
  | zero => intro _; simp [origHeight]
  | succ k ih =>
    intro hk
    have hk' : k < w.length := by omega
    have hk_fold : k < (foldWordFrom h₀ b w).length := by rw [foldWordFrom_length]; exact hk'
    rw [origHeight_succ (foldWordFrom h₀ b w) hk_fold, ih (by omega),
      foldWordFrom_getElem h₀ b w k hk', origHeight_succ w hk']
    have hstep : |h₀ + (origHeight w k + signStep w[k]) - b| = |h₀ + origHeight w k - b| + 1 ∨
        |h₀ + (origHeight w k + signStep w[k]) - b| = |h₀ + origHeight w k - b| - 1 := by
      set d := h₀ + origHeight w k - b
      have hsub : h₀ + (origHeight w k + signStep w[k]) - b = d + signStep w[k] := by omega
      rw [hsub]
      cases w[k]'hk' <;> simp only [signStep, Bool.false_eq_true, ↓reduceIte]
      · by_cases hd : 0 < d
        · right; rw [abs_of_nonneg (by omega : 0 ≤ d + -1), abs_of_pos hd]; omega
        · left; rw [abs_of_nonpos (by omega : d + -1 ≤ 0), abs_of_nonpos (by omega : d ≤ 0)]; omega
      · by_cases hd : 0 ≤ d
        · left; rw [abs_of_nonneg (by omega : 0 ≤ d + 1), abs_of_nonneg hd]
        · right; rw [abs_of_nonpos (by omega : d + 1 ≤ 0), abs_of_neg (by omega : d < 0)]; omega
    rcases hstep with hup | hdn
    · rw [hup]
      have hlt : |h₀ + origHeight w k - b| < |h₀ + origHeight w k - b| + 1 := by omega
      simp [hlt, signStep]; omega
    · rw [hdn]
      have hnl : ¬(|h₀ + origHeight w k - b| < |h₀ + origHeight w k - b| - 1) := by omega
      simp [hnl, signStep]; omega

private lemma origHeight_foldWord (b : ℤ) (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    origHeight (foldWord w b) k = |origHeight w k - b| - |0 - b| := by
  rw [← foldWordFrom_zero_eq, origHeight_foldWordFrom 0 b w k hk]
  simp

private lemma origHeight_flip_reverse (u : List Bool) :
    ∀ k ≤ u.length, origHeight (flipWord u.reverse) k = origHeight u (u.length - k) - origHeight u u.length := by
  intro k
  induction k with
  | zero => intro _; simp [origHeight]
  | succ k ih =>
    intro hk
    have hk' : k < (flipWord u.reverse).length := by simp [flipWord_length]; omega
    have hidx : u.length - 1 - k < u.length := by omega
    rw [origHeight_succ (flipWord u.reverse) hk', ih (by omega)]
    have hget : (flipWord u.reverse)[k]'hk' = !(u[u.length - 1 - k]'hidx) := by
      simp only [flipWord, List.getElem_map, List.getElem_reverse]
    rw [hget]
    have hstep : origHeight u (u.length - k) =
        origHeight u (u.length - (k + 1)) + signStep (u[u.length - 1 - k]'hidx) := by
      have heq : u.length - k = (u.length - 1 - k) + 1 := by omega
      have heq2 : u.length - (k + 1) = u.length - 1 - k := by omega
      rw [heq, heq2, origHeight_succ u hidx]
    rw [hstep]
    cases u[u.length - 1 - k]'hidx <;> simp [signStep] <;> omega

private lemma flipWord_involutive (w : List Bool) : flipWord (flipWord w) = w := by
  induction w with
  | nil => simp [flipWord]
  | cons s rest ih =>
    cases s
    · exact congrArg (false :: ·) ih
    · exact congrArg (true :: ·) ih

/-- Discrete intermediate value theorem for `origHeight`. -/
private lemma origHeight_ivt (w : List Bool) (b : ℤ) :
    ∀ (i j : ℕ), i ≤ j → j ≤ w.length →
      ((origHeight w i ≤ b ∧ b ≤ origHeight w j) ∨ (origHeight w j ≤ b ∧ b ≤ origHeight w i)) →
      ∃ k, i ≤ k ∧ k ≤ j ∧ origHeight w k = b := by
  intro i j hij hj hstraddle
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero] at hstraddle
    refine ⟨i, le_refl i, by omega, ?_⟩
    rcases hstraddle with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ d ihd =>
    have heq_idx : i + (d + 1) = i + d + 1 := by omega
    rw [heq_idx] at hstraddle
    by_cases hhit_end : origHeight w (i + d + 1) = b
    · exact ⟨i + d + 1, by omega, by omega, hhit_end⟩
    · by_cases hhit : origHeight w (i + d) = b
      · exact ⟨i + d, by omega, by omega, hhit⟩
      · have hstep : origHeight w (i + d + 1) = origHeight w (i + d) + signStep (w[i + d]'(by omega)) :=
          origHeight_succ w (by omega)
        have hdif : origHeight w (i + d + 1) = origHeight w (i + d) + 1 ∨
            origHeight w (i + d + 1) = origHeight w (i + d) - 1 := by
          rw [hstep]; cases w[i + d]'(by omega) <;> simp [signStep, sub_eq_add_neg]
        have hstr' : (origHeight w i ≤ b ∧ b ≤ origHeight w (i + d)) ∨
            (origHeight w (i + d) ≤ b ∧ b ≤ origHeight w i) := by
          rcases hstraddle with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hdif with hup | hdn
          · left; omega
          · left; omega
          · right; omega
          · right; omega
        rcases ihd (by omega) (by omega) hstr' with ⟨k, hk1, hk2, hkb⟩
        exact ⟨k, hk1, by omega, hkb⟩

/-- Valid return pieces `(r, σ)` starting and ending at `b`: nonempty, `IsReturn (posWord (r, σ))`. -/
private def posWord (p : List Bool × Bool) : List Bool :=
  if p.2 then p.1 else flipWord p.1

private def ValidReturnPiece (p : List Bool × Bool) : Prop :=
  p.1 ≠ [] ∧ IsReturn (posWord p) ∧ (∀ k ≤ p.1.length, if p.2 then 0 ≤ origHeight p.1 k else origHeight p.1 k ≤ 0)

/-- Tail decomposition of any word `w` starting at height `0` into signed return pieces + a final meander. -/
private lemma decompose_tail : ∀ (n : ℕ) (w : List Bool), w.length ≤ n →
    ∃ (rs : List (List Bool × Bool)) (u_end : List Bool) (σ_end : Bool),
      w = (rs.map Prod.fst).flatten ++ u_end ∧
      foldWordFrom 0 0 w = (rs.map posWord).flatten ++ (if σ_end then u_end else flipWord u_end) ∧
      (∀ p ∈ rs, ValidReturnPiece p) ∧
      IsMeander (if σ_end then u_end else flipWord u_end) ∧
      (∀ k ≤ u_end.length, if σ_end then 0 ≤ origHeight u_end k else origHeight u_end k ≤ 0) ∧
      (u_end = [] → σ_end = true) ∧
      ((∃ k ≤ w.length, 0 < origHeight w k) →
        (∃ p ∈ rs, p.2 = true) ∨ (u_end ≠ [] ∧ σ_end = true)) ∧
      ((∃ k ≤ w.length, origHeight w k < 0) →
        (∃ p ∈ rs, p.2 = false) ∨ (u_end ≠ [] ∧ σ_end = false)) := by
  intro n
  induction n with
  | zero =>
    intro w hlen
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨[], [], true, by simp, by simp [foldWordFrom], by simp,
      fun k hk => by simp [origHeight], fun k hk => by simp [origHeight], fun _ => rfl, ?_, ?_⟩
    · rintro ⟨k, hk, hpos⟩; simp [origHeight] at hpos
    · rintro ⟨k, hk, hneg⟩; simp [origHeight] at hneg
  | succ n ih =>
    intro w hlen
    cases hw : w with
    | nil =>
      refine ⟨[], [], true, by simp, by simp [foldWordFrom], by simp,
        fun k hk => by simp [origHeight], fun k hk => by simp [origHeight], fun _ => rfl, ?_, ?_⟩
      · rintro ⟨k, hk, hpos⟩; simp [origHeight] at hpos
      · rintro ⟨k, hk, hneg⟩; simp [origHeight] at hneg
    | cons s rest =>
      classical
      by_cases hret : ∃ k, 0 < k ∧ k ≤ (s :: rest).length ∧ origHeight (s :: rest) k = 0
      · let k := Nat.find hret
        rcases Nat.find_spec hret with ⟨hk0, hkle, hkzero⟩
        have hkmin : ∀ t, 0 < t → t < k → origHeight (s :: rest) t ≠ 0 := fun t ht1 ht2 heq =>
          Nat.find_min hret ht2 ⟨ht1, by omega, heq⟩
        let r := (s :: rest).take k
        let tail := (s :: rest).drop k
        have hr_len : r.length = k := by simp only [r, List.length_take]; omega
        have hr_ne : r ≠ [] := by intro h; have := congrArg List.length h; simp [hr_len] at this; omega
        have hsplit : s :: rest = r ++ tail := (List.take_append_drop k (s :: rest)).symm
        have hr_zero : origHeight r r.length = 0 := by
          rw [hr_len]; simp only [r, origHeight, List.take_take, min_self]; exact hkzero
        have htail_len : tail.length ≤ n := by
          have : (s :: rest).length ≤ n + 1 := by rw [← hw]; exact hlen
          simp only [tail, List.length_drop, List.length_cons] at this ⊢; omega
        have hr_sign : ∀ t ≤ r.length, if s then 0 ≤ origHeight r t else origHeight r t ≤ 0 := by
          intro t ht
          by_cases ht0 : t = 0
          · subst ht0; cases s <;> simp [origHeight]
          · by_cases htk : t = k
            · rw [htk, ← hr_len, hr_zero]; cases s <;> simp
            · have hne0 : origHeight (s :: rest) t ≠ 0 := hkmin t (by omega) (by omega)
              have hr_eq : origHeight r t = origHeight (s :: rest) t := by
                rw [hsplit, origHeight_append_left _ _ (by omega)]
              rw [hr_eq]
              cases hs : s
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_contra hpos; push Not at hpos
                have h1 : origHeight (false :: rest) 1 = -1 := by simp [origHeight, signStep]
                have htle : t ≤ (false :: rest).length := by simp only [List.length_cons] at hkle ⊢; omega
                have := origHeight_ivt (false :: rest) 0 1 t (by omega) htle (Or.inl ⟨by omega, by omega⟩)
                rcases this with ⟨m', hm1, hm2, hm0⟩
                exact hkmin m' (by omega) (by omega) (by rw [hs]; exact hm0)
              · simp only [↓reduceIte]
                by_contra hneg; push Not at hneg
                have h1 : origHeight (true :: rest) 1 = 1 := by simp [origHeight, signStep]
                have htle : t ≤ (true :: rest).length := by simp only [List.length_cons] at hkle ⊢; omega
                have := origHeight_ivt (true :: rest) 0 1 t (by omega) htle (Or.inr ⟨by omega, by omega⟩)
                rcases this with ⟨m', hm1, hm2, hm0⟩
                exact hkmin m' (by omega) (by omega) (by rw [hs]; exact hm0)
        have hr_valid : ValidReturnPiece (r, s) := by
          refine ⟨hr_ne, ?_, hr_sign⟩
          cases hs : s
          · simp only [posWord, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun t ht => ?_, ?_⟩
            · rw [flipWord_length] at ht
              rw [origHeight_flipWord]; have := hr_sign t ht; simp [hs] at this; omega
            · rw [flipWord_length, origHeight_flipWord, hr_zero]; simp
          · simp only [posWord, ↓reduceIte]
            exact ⟨fun t ht => by simpa [hs] using hr_sign t ht, hr_zero⟩
        have hr_fold : foldWordFrom 0 0 r = posWord (r, s) := by
          cases hs : s
          · simp only [posWord, Bool.false_eq_true, ↓reduceIte]
            exact foldWordFrom_le 0 0 r (fun t ht => by simpa [hs] using hr_sign t ht)
          · simp only [posWord, ↓reduceIte]
            exact foldWordFrom_ge 0 0 r (fun t ht => by simpa [hs] using hr_sign t ht)
        rcases ih tail htail_len with ⟨rs', u_end, σ_end, htail_eq, htail_fold, hrs', hu_m, hu_s, hu_nil, hpos_t, hneg_t⟩
        refine ⟨(r, s) :: rs', u_end, σ_end, ?_, ?_, ?_, hu_m, hu_s, hu_nil, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
          rw [← htail_eq]; exact hsplit
        · rw [hsplit, foldWordFrom_append, hr_zero, add_zero, hr_fold, htail_fold]
          simp [List.append_assoc]
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hr_valid
          · exact hrs' p hp'
        · rintro ⟨t, ht, hpos⟩
          by_cases htr : t ≤ r.length
          · have h1 : origHeight r t = origHeight (s :: rest) t := by
              rw [hsplit, origHeight_append_left _ _ htr]
            have hst : s = true := by
              cases hs : s
              · have := hr_sign t htr; simp [hs] at this; omega
              · rfl
            left; exact ⟨(r, s), List.mem_cons_self .., hst⟩
          · obtain ⟨q, rfl⟩ : ∃ q, t = r.length + q := ⟨t - r.length, by omega⟩
            have hq : q ≤ tail.length := by
              have : (s :: rest).length = r.length + tail.length := by rw [hsplit, List.length_append]
              omega
            rw [hsplit, origHeight_append_right, hr_zero, zero_add] at hpos
            rcases hpos_t ⟨q, hq, hpos⟩ with ⟨p, hp, hp_t⟩ | h2
            · left; exact ⟨p, List.mem_cons_of_mem _ hp, hp_t⟩
            · right; exact h2
        · rintro ⟨t, ht, hneg⟩
          by_cases htr : t ≤ r.length
          · have h1 : origHeight r t = origHeight (s :: rest) t := by
              rw [hsplit, origHeight_append_left _ _ htr]
            have hsf : s = false := by
              cases hs : s
              · rfl
              · have := hr_sign t htr; simp [hs] at this; omega
            left; exact ⟨(r, s), List.mem_cons_self .., hsf⟩
          · obtain ⟨q, rfl⟩ : ∃ q, t = r.length + q := ⟨t - r.length, by omega⟩
            have hq : q ≤ tail.length := by
              have : (s :: rest).length = r.length + tail.length := by rw [hsplit, List.length_append]
              omega
            rw [hsplit, origHeight_append_right, hr_zero, zero_add] at hneg
            rcases hneg_t ⟨q, hq, hneg⟩ with ⟨p, hp, hp_f⟩ | h2
            · left; exact ⟨p, List.mem_cons_of_mem _ hp, hp_f⟩
            · right; exact h2
      · -- Never returns to 0 after step 0: entire word `s :: rest` is a single signed meander!
        push Not at hret
        have hw_sign : ∀ t ≤ (s :: rest).length,
            if s then 0 ≤ origHeight (s :: rest) t else origHeight (s :: rest) t ≤ 0 := by
          intro t ht
          by_cases ht0 : t = 0
          · subst ht0; cases s <;> simp [origHeight]
          · cases hs : s
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_contra hpos; push Not at hpos
              have h1 : origHeight (false :: rest) 1 = -1 := by simp [origHeight, signStep]
              have := origHeight_ivt (false :: rest) 0 1 t (by omega) ht (Or.inl ⟨by omega, by omega⟩)
              rcases this with ⟨m', hm1, hm2, hm0⟩
              exact hret m' (by omega) (by omega) (by rw [hs]; exact hm0)
            · simp only [↓reduceIte]
              by_contra hneg; push Not at hneg
              have h1 : origHeight (true :: rest) 1 = 1 := by simp [origHeight, signStep]
              have := origHeight_ivt (true :: rest) 0 1 t (by omega) ht (Or.inr ⟨by omega, by omega⟩)
              rcases this with ⟨m', hm1, hm2, hm0⟩
              exact hret m' (by omega) (by omega) (by rw [hs]; exact hm0)
        refine ⟨[], s :: rest, s, by simp, ?_, by simp, ?_, hw_sign, (fun h => by cases h), ?_, ?_⟩
        · cases hs : s
          · exact foldWordFrom_le 0 0 (false :: rest) (fun t ht => by simpa [hs] using hw_sign t ht)
          · exact foldWordFrom_ge 0 0 (true :: rest) (fun t ht => by simpa [hs] using hw_sign t ht)
        · cases hs : s
          · simp only [Bool.false_eq_true, ↓reduceIte]
            intro t ht; rw [flipWord_length] at ht
            rw [origHeight_flipWord]; have := hw_sign t ht; simp [hs] at this; omega
          · simp only [↓reduceIte]
            intro t ht; simpa [hs] using hw_sign t ht
        · rintro ⟨t, ht, hpos⟩
          right; refine ⟨by simp, ?_⟩
          cases hs : s
          · have := hw_sign t ht; rw [hs] at hpos; simp [hs] at this; omega
          · rfl
        · rintro ⟨t, ht, hneg⟩
          right; refine ⟨by simp, ?_⟩
          cases hs : s
          · rfl
          · have := hw_sign t ht; rw [hs] at hneg; simp [hs] at this; omega

/-- Helper: in any list of booleans containing both `true` and `false`, there is an adjacent flip. -/
private lemma list_bool_adj_flip : ∀ (l : List Bool),
    true ∈ l → false ∈ l →
    ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] ≠ l[i + 1] := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro ht hf
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ht hf
      rw [← ht] at hf; cases hf
    | cons b rest' =>
      by_cases hab : a ≠ b
      · exact ⟨0, by simp, hab⟩
      · push Not at hab; subst hab
        have ht' : true ∈ a :: rest' := by
          rcases List.mem_cons.mp ht with h1 | h2
          · rw [h1]; exact List.mem_cons_self ..
          · exact h2
        have hf' : false ∈ a :: rest' := by
          rcases List.mem_cons.mp hf with h1 | h2
          · rw [h1]; exact List.mem_cons_self ..
          · exact h2
        rcases ih ht' hf' with ⟨i, hi, hne⟩
        exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using hne⟩

/-- E/O domination helper: `|u₁ a| ≤ u₂ a` for all `a`. -/
private def EODomVec {m : ℕ} (u₁ u₂ : Fin m → ℝ) : Prop :=
  ∀ a : Fin m, |u₁ a| ≤ u₂ a

private def EODomMat {m : ℕ} (M₁ M₂ : Mat m) : Prop :=
  ∀ a b : Fin m, |M₁ a b| ≤ M₂ a b

private lemma eoDomVec_matVec {m : ℕ} {M₁ M₂ : Mat m} {u₁ u₂ : Fin m → ℝ}
    (hM : EODomMat M₁ M₂) (hu : EODomVec u₁ u₂) :
    EODomVec (matVec M₁ u₁) (matVec M₂ u₂) := by
  intro a
  unfold matVec
  calc |∑ b : Fin m, M₁ a b * u₁ b|
      ≤ ∑ b : Fin m, |M₁ a b * u₁ b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin m, |M₁ a b| * |u₁ b| := by simp_rw [abs_mul]
    _ ≤ ∑ b : Fin m, M₂ a b * u₂ b :=
        Finset.sum_le_sum fun b _ => mul_le_mul (hM a b) (hu b) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hM a b))

private lemma eo_dot_le {m : ℕ} {g₁ g₂ u₁ u₂ : Fin m → ℝ}
    (hg : EODomVec g₁ g₂) (hu : EODomVec u₁ u₂) :
    (∑ a : Fin m, g₁ a * u₁ a) ≤ ∑ a : Fin m, g₂ a * u₂ a := by
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : g₁ a * u₁ a ≤ |g₁ a * u₁ a| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |g₁ a| * |u₁ a| ≤ g₂ a * u₂ a :=
    mul_le_mul (hg a) (hu a) (abs_nonneg _) (le_trans (abs_nonneg _) (hg a))
  linarith

private lemma eo_dot_strict_of_entry {m : ℕ} {g₁ g₂ u₁ u₂ : Fin m → ℝ}
    (hg : EODomVec g₁ g₂) (hu : EODomVec u₁ u₂)
    (a₀ : Fin m) (hstrict : g₁ a₀ * u₁ a₀ < g₂ a₀ * u₂ a₀) :
    (∑ a : Fin m, g₁ a * u₁ a) < ∑ a : Fin m, g₂ a * u₂ a := by
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, hstrict⟩
  have h1 : g₁ a * u₁ a ≤ |g₁ a * u₁ a| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |g₁ a| * |u₁ a| ≤ g₂ a * u₂ a :=
    mul_le_mul (hg a) (hu a) (abs_nonneg _) (le_trans (abs_nonneg _) (hg a))
  linarith

/-- Basic domination & positivity for any right chain of return pieces + end meander. -/
private lemma right_chain_eo_dom (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ (rs : List (List Bool × Bool)) (u_end : List Bool) (σ_end : Bool),
      (∀ p ∈ rs, ValidReturnPiece p) →
      IsMeander (if σ_end then u_end else flipWord u_end) →
      let i0 : Fin m := ⟨0, by omega⟩
      let u₁ := vecToEO (matVec (stripMat m a c (rs.map Prod.fst).flatten)
                  (rowSum (stripMat m a c u_end)))
      let u₂ := vecToEO (matVec (stripMat m a c (rs.map posWord).flatten)
                  (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
      EODomVec u₁ u₂ ∧ 0 < u₂ i0 := by
  intro rs
  induction rs with
  | nil =>
    intro u_end σ_end _ hm_end i0 u₁ u₂
    have hme := meander_vecToEO_nonneg m hm a c ha hc hm_end
    have hfold_end : rowSum (stripMat m a c u_end) =
        if σ_end then rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))
        else revVec (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) := by
      cases σ_end
      · funext x
        simp only [Bool.false_eq_true, ↓reduceIte, revVec, rowSum, stripMat_flipWord, revMat, revIdx_involutive]
        exact (Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c u_end x j)).symm
      · simp
    have hm1 : matVec (matId m) (rowSum (stripMat m a c u_end)) = rowSum (stripMat m a c u_end) := by
      funext i; simp [matVec, matId]
    have hm2 : matVec (matId m) (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) =
        rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end)) := by
      funext i; simp [matVec, matId]
    constructor
    · intro x
      have hu_eq : u₁ x = (if σ_end then 1 else eoSign m x) * u₂ x := by
        simp only [u₁, u₂, List.map_nil, List.flatten_nil, stripMat, hm1, hm2]
        cases hσ : σ_end
        · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hfold_end ⊢
          rw [hfold_end, vecToEO_revVec]
        · simp
      rw [hu_eq, abs_mul]
      have habs : |if σ_end then (1 : ℝ) else eoSign m x| = 1 := by
        cases σ_end
        · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
        · norm_num
      rw [habs, one_mul, abs_of_nonneg]
      simpa [u₂, stripMat, hm2] using hme.1 x
    · simpa [u₂, stripMat, hm2] using hme.2.1
  | cons p rs' ih =>
    intro u_end σ_end hvalid hm_end i0 u₁ u₂
    have hp_val := hvalid p (List.mem_cons_self ..)
    have hih := ih u_end σ_end (fun q hq => hvalid q (List.mem_cons_of_mem _ hq)) hm_end
    set v₁ := vecToEO (matVec (stripMat m a c (rs'.map Prod.fst).flatten) (rowSum (stripMat m a c u_end)))
    set v₂ := vecToEO (matVec (stripMat m a c (rs'.map posWord).flatten)
                (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
    set M₁ := toEO (stripMat m a c p.1)
    set M₂ := toEO (stripMat m a c (posWord p))
    have hret := return_toEO_nonneg m hm a c ha hc hp_val.2.1
    have hM_dom : EODomMat M₁ M₂ := by
      intro x y
      have hsign : M₁ x y = (if p.2 then 1 else eoSign m x * eoSign m y) * M₂ x y := by
        cases hσ : p.2
        · simp only [M₁, M₂, posWord, hσ, Bool.false_eq_true, ↓reduceIte]
          have hfl : p.1 = flipWord (flipWord p.1) := (flipWord_involutive p.1).symm
          conv_lhs => rw [hfl, stripMat_flipWord]
          exact toEO_revMat _ x y
        · simp [M₁, M₂, posWord, hσ]
      rw [hsign, abs_mul]
      have habs : |if p.2 then (1 : ℝ) else eoSign m x * eoSign m y| = 1 := by
        cases p.2
        · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
        · norm_num
      rw [habs, one_mul, abs_of_nonneg (hret.1 x y)]
    have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
        matVec (matMul A B) f = matVec A (matVec B f) := by
      intro A B f; funext i
      simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hu₁_eq : u₁ = matVec M₁ v₁ := by
      simp only [u₁, v₁, M₁, List.map_cons, List.flatten_cons, stripMat_append]
      rw [hmatVec_mul, vecToEO_matVec]
    have hu₂_eq : u₂ = matVec M₂ v₂ := by
      simp only [u₂, v₂, M₂, List.map_cons, List.flatten_cons, stripMat_append]
      rw [hmatVec_mul, vecToEO_matVec]
    rw [hu₁_eq, hu₂_eq]
    refine ⟨eoDomVec_matVec hM_dom hih.1, ?_⟩
    have hterm : 0 < M₂ i0 i0 * v₂ i0 := mul_pos hret.2.1 hih.2
    have hle : M₂ i0 i0 * v₂ i0 ≤ matVec M₂ v₂ i0 :=
      Finset.single_le_sum (fun b _ => mul_nonneg (hret.1 i0 b) (le_trans (abs_nonneg _) (hih.1 b)))
        (Finset.mem_univ i0)
    linarith

/-- Core propagation lemma for the right chain of return pieces + end meander. -/
private lemma right_chain_eo (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ (rs : List (List Bool × Bool)) (u_end : List Bool) (σ_end : Bool),
      (∀ p ∈ rs, ValidReturnPiece p) →
      IsMeander (if σ_end then u_end else flipWord u_end) →
      let i0 : Fin m := ⟨0, by omega⟩
      let u₁ := vecToEO (matVec (stripMat m a c (rs.map Prod.fst).flatten)
                  (rowSum (stripMat m a c u_end)))
      let u₂ := vecToEO (matVec (stripMat m a c (rs.map posWord).flatten)
                  (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
      EODomVec u₁ u₂ ∧
      0 < u₂ i0 ∧
      ((∃ (i : ℕ) (hi : i + 1 < rs.length), (rs[i]'(by omega)).2 ≠ (rs[i + 1]'hi).2) → u₁ i0 < u₂ i0) ∧
      (∀ (p : List Bool × Bool), rs.getLast? = some p → u_end ≠ [] → p.2 ≠ σ_end → u₁ i0 < u₂ i0) := by
  intro rs
  induction rs with
  | nil =>
    intro u_end σ_end hvalid hm_end i0 u₁ u₂
    have hdom := right_chain_eo_dom m hm a c ha hc [] u_end σ_end hvalid hm_end
    refine ⟨hdom.1, hdom.2, ?_, ?_⟩
    · rintro ⟨i, hi, _⟩; simp at hi
    · intro p hp; simp at hp
  | cons p rs' ih =>
    intro u_end σ_end hvalid hm_end i0 u₁ u₂
    let il : Fin m := ⟨m - 1, by omega⟩
    have hp_val := hvalid p (List.mem_cons_self ..)
    have hrs'_val : ∀ q ∈ rs', ValidReturnPiece q := fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
    have hih := ih u_end σ_end hrs'_val hm_end
    set v₁ := vecToEO (matVec (stripMat m a c (rs'.map Prod.fst).flatten)
                (rowSum (stripMat m a c u_end)))
    set v₂ := vecToEO (matVec (stripMat m a c (rs'.map posWord).flatten)
                (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
    set M₁ := toEO (stripMat m a c p.1)
    set M₂ := toEO (stripMat m a c (posWord p))
    have hret := return_toEO_nonneg m hm a c ha hc hp_val.2.1
    have hpos_ne : posWord p ≠ [] := by
      cases hσ : p.2 <;> simp [posWord, hσ, hp_val.1, flipWord]
    have hret_str := hret.2.2 hpos_ne
    have hM_sign : ∀ x y : Fin m, M₁ x y = (if p.2 then 1 else eoSign m x * eoSign m y) * M₂ x y := by
      intro x y
      cases hσ : p.2
      · simp only [M₁, M₂, posWord, hσ, Bool.false_eq_true, ↓reduceIte]
        have hfl : p.1 = flipWord (flipWord p.1) := (flipWord_involutive p.1).symm
        conv_lhs => rw [hfl, stripMat_flipWord]
        exact toEO_revMat _ x y
      · simp [M₁, M₂, posWord, hσ]
    have hM_dom : EODomMat M₁ M₂ := by
      intro x y
      rw [hM_sign x y, abs_mul]
      have habs : |if p.2 then (1 : ℝ) else eoSign m x * eoSign m y| = 1 := by
        cases p.2
        · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
        · norm_num
      rw [habs, one_mul, abs_of_nonneg (hret.1 x y)]
    have hu₁_eq : u₁ = matVec M₁ v₁ := by
      have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
          matVec (matMul A B) f = matVec A (matVec B f) := by
        intro A B f; funext i
        simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [u₁, v₁, M₁, List.map_cons, List.flatten_cons, stripMat_append]
      rw [hmatVec_mul, vecToEO_matVec]
    have hu₂_eq : u₂ = matVec M₂ v₂ := by
      have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
          matVec (matMul A B) f = matVec A (matVec B f) := by
        intro A B f; funext i
        simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [u₂, v₂, M₂, List.map_cons, List.flatten_cons, stripMat_append]
      rw [hmatVec_mul, vecToEO_matVec]
    have heo0 : eoSign m i0 = 1 := by simp [eoSign, i0]; omega
    have heol : eoSign m il = -1 := by
      unfold eoSign; have : ¬(2 * il.1 + 1 ≤ m) := by dsimp [il]; omega
      simp [this]
    have hM00 : M₁ i0 i0 = M₂ i0 i0 := by rw [hM_sign, heo0]; cases p.2 <;> simp
    have hprop_strict : v₁ i0 < v₂ i0 → u₁ i0 < u₂ i0 := by
      intro hv_lt
      rw [hu₁_eq, hu₂_eq]
      exact eo_dot_strict_of_entry (fun b => hM_dom i0 b) hih.1 i0
        (by rw [hM00]; exact mul_lt_mul_of_pos_left hv_lt hret.2.1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu₁_eq, hu₂_eq]; exact eoDomVec_matVec hM_dom hih.1
    · rw [hu₂_eq]
      have hterm : 0 < M₂ i0 i0 * v₂ i0 := mul_pos hret.2.1 hih.2.1
      have hle : M₂ i0 i0 * v₂ i0 ≤ matVec M₂ v₂ i0 :=
        Finset.single_le_sum (fun b _ => mul_nonneg (hret.1 i0 b) (le_trans (abs_nonneg _) (hih.1 b)))
          (Finset.mem_univ i0)
      linarith
    · rintro ⟨i, hi, hne⟩
      cases i with
      | zero =>
        cases hrs'_eq : rs' with
        | nil => simp [hrs'_eq] at hi
        | cons q rs'' =>
          have hpq : p.2 ≠ q.2 := by simpa [hrs'_eq] using hne
          set w₁ := vecToEO (matVec (stripMat m a c (rs''.map Prod.fst).flatten)
                      (rowSum (stripMat m a c u_end)))
          set w₂ := vecToEO (matVec (stripMat m a c (rs''.map posWord).flatten)
                      (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
          set N₁ := toEO (stripMat m a c q.1)
          set N₂ := toEO (stripMat m a c (posWord q))
          have hq_val := hrs'_val q (by rw [hrs'_eq]; exact List.mem_cons_self ..)
          have hq_ret := return_toEO_nonneg m hm a c ha hc hq_val.2.1
          have hq_ne : posWord q ≠ [] := by
            cases hσ : q.2 <;> simp [posWord, hσ, hq_val.1, flipWord]
          have hq_str := hq_ret.2.2 hq_ne
          have hN_sign : ∀ x y : Fin m, N₁ x y = (if q.2 then 1 else eoSign m x * eoSign m y) * N₂ x y := by
            intro x y
            cases hσ : q.2
            · simp only [N₁, N₂, posWord, hσ, Bool.false_eq_true, ↓reduceIte]
              have hfl : q.1 = flipWord (flipWord q.1) := (flipWord_involutive q.1).symm
              conv_lhs => rw [hfl, stripMat_flipWord]; exact toEO_revMat _ x y
            · simp [N₁, N₂, posWord, hσ]
          have hN_dom : EODomMat N₁ N₂ := by
            intro x y; rw [hN_sign x y, abs_mul]
            have habs : |if q.2 then (1 : ℝ) else eoSign m x * eoSign m y| = 1 := by
              cases q.2
              · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
              · norm_num
            rw [habs, one_mul, abs_of_nonneg (hq_ret.1 x y)]
          have hw_dom_pos : EODomVec w₁ w₂ ∧ 0 < w₂ i0 :=
            right_chain_eo_dom m hm a c ha hc rs'' u_end σ_end
              (fun z hz => hrs'_val z (by rw [hrs'_eq]; exact List.mem_cons_of_mem _ hz)) hm_end
          have hv₁_eq : v₁ = matVec N₁ w₁ := by
            have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
                matVec (matMul A B) f = matVec A (matVec B f) := by
              intro A B f; funext i
              simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
            simp only [v₁, w₁, N₁, hrs'_eq, List.map_cons, List.flatten_cons, stripMat_append]
            rw [hmatVec_mul, vecToEO_matVec]
          have hv₂_eq : v₂ = matVec N₂ w₂ := by
            have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
                matVec (matMul A B) f = matVec A (matVec B f) := by
              intro A B f; funext i
              simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
            simp only [v₂, w₂, N₂, hrs'_eq, List.map_cons, List.flatten_cons, stripMat_append]
            rw [hmatVec_mul, vecToEO_matVec]
          have hN00 : N₁ i0 i0 = N₂ i0 i0 := by rw [hN_sign, heo0]; cases q.2 <;> simp
          have hMN_flip : M₁ i0 il * N₁ il i0 = -(M₂ i0 il * N₂ il i0) := by
            rw [hM_sign, hN_sign, heo0, heol]
            cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all
          rw [hu₁_eq, hu₂_eq, hv₁_eq, hv₂_eq]
          simp only [matVec, Finset.mul_sum]
          by_cases hw_lt : w₁ i0 < w₂ i0
          · refine Finset.sum_lt_sum (fun b _ => Finset.sum_le_sum fun d _ => ?_)
              ⟨i0, Finset.mem_univ i0, Finset.sum_lt_sum (fun d _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩⟩
            · have h1 : M₁ i0 b * (N₁ b d * w₁ d) ≤ |M₁ i0 b * (N₁ b d * w₁ d)| := le_abs_self _
              rw [abs_mul, abs_mul] at h1
              have h2 := mul_le_mul (hM_dom i0 b)
                (mul_le_mul (hN_dom b d) (hw_dom_pos.1 d) (abs_nonneg _) (le_trans (abs_nonneg _) (hN_dom b d)))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) (hM_dom i0 b))
              linarith
            · have h1 : M₁ i0 i0 * (N₁ i0 d * w₁ d) ≤ |M₁ i0 i0 * (N₁ i0 d * w₁ d)| := le_abs_self _
              rw [abs_mul, abs_mul] at h1
              have h2 := mul_le_mul (hM_dom i0 i0)
                (mul_le_mul (hN_dom i0 d) (hw_dom_pos.1 d) (abs_nonneg _) (le_trans (abs_nonneg _) (hN_dom i0 d)))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) (hM_dom i0 i0))
              linarith
            · rw [hM00, hN00]
              exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw_lt hq_ret.2.1) hret.2.1
          · have hw_eq : w₁ i0 = w₂ i0 := le_antisymm (le_trans (le_abs_self _) (hw_dom_pos.1 i0)) (not_lt.mp hw_lt)
            refine Finset.sum_lt_sum (fun b _ => Finset.sum_le_sum fun d _ => ?_)
              ⟨il, Finset.mem_univ il, Finset.sum_lt_sum (fun d _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩⟩
            · have h1 : M₁ i0 b * (N₁ b d * w₁ d) ≤ |M₁ i0 b * (N₁ b d * w₁ d)| := le_abs_self _
              rw [abs_mul, abs_mul] at h1
              have h2 := mul_le_mul (hM_dom i0 b)
                (mul_le_mul (hN_dom b d) (hw_dom_pos.1 d) (abs_nonneg _) (le_trans (abs_nonneg _) (hN_dom b d)))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) (hM_dom i0 b))
              linarith
            · have h1 : M₁ i0 il * (N₁ il d * w₁ d) ≤ |M₁ i0 il * (N₁ il d * w₁ d)| := le_abs_self _
              rw [abs_mul, abs_mul] at h1
              have h2 := mul_le_mul (hM_dom i0 il)
                (mul_le_mul (hN_dom il d) (hw_dom_pos.1 d) (abs_nonneg _) (le_trans (abs_nonneg _) (hN_dom il d)))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) (hM_dom i0 il))
              linarith
            · have hpos_prod : 0 < M₂ i0 il * N₂ il i0 * w₂ i0 :=
                mul_pos (mul_pos hret_str.1 hq_str.2) hw_dom_pos.2
              have hfl : M₁ i0 il * (N₁ il i0 * w₁ i0) = -(M₂ i0 il * N₂ il i0 * w₂ i0) := by
                rw [hw_eq, ← mul_assoc, hMN_flip]; ring
              rw [hfl]; linarith
      | succ i' =>
        exact hprop_strict (hih.2.2.1 ⟨i', Nat.lt_of_succ_lt_succ hi, by simpa using hne⟩)
    · intro p_last hlast hu_ne hne
      cases hrs'_eq : rs' with
      | nil =>
        have hpeq : p = p_last := by simpa [hrs'_eq] using hlast
        subst hpeq
        have hme := meander_vecToEO_nonneg m hm a c ha hc hm_end
        have hu_pos_ne : (if σ_end then u_end else flipWord u_end) ≠ [] := by
          cases σ_end <;> simp [hu_ne, flipWord]
        have hv_l_pos : 0 < v₂ il := by
          have hm2 : matVec (matId m) (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) =
              rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end)) := by
            funext i; simp [matVec, matId]
          simpa [v₂, hrs'_eq, stripMat, hm2] using hme.2.2 hu_pos_ne
        have hv_l_sign : v₁ il = (if σ_end then 1 else -1) * v₂ il := by
          have hm1 : matVec (matId m) (rowSum (stripMat m a c u_end)) = rowSum (stripMat m a c u_end) := by
            funext i; simp [matVec, matId]
          have hm2 : matVec (matId m) (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) =
              rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end)) := by
            funext i; simp [matVec, matId]
          simp only [v₁, v₂, hrs'_eq, List.map_nil, List.flatten_nil, stripMat, hm1, hm2]
          cases hσ : σ_end
          · have hrev : rowSum (stripMat m a c u_end) =
                revVec (rowSum (stripMat m a c (flipWord u_end))) := by
              funext x; simp only [revVec, rowSum, stripMat_flipWord, revMat, revIdx_involutive]
              exact (Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c u_end x j)).symm
            rw [hrev, vecToEO_revVec, heol]; simp
          · simp
        rw [hu₁_eq, hu₂_eq]
        refine eo_dot_strict_of_entry (fun b => hM_dom i0 b) hih.1 il ?_
        have hflip : M₁ i0 il * v₁ il = -(M₂ i0 il * v₂ il) := by
          rw [hM_sign, hv_l_sign, heo0, heol]
          cases hp2 : p.2 <;> cases hσ : σ_end <;> simp_all
        have hpos_t : 0 < M₂ i0 il * v₂ il := mul_pos hret_str.1 hv_l_pos
        rw [hflip]; linarith
      | cons q rs'' =>
        have hlast' : rs'.getLast? = some p_last := by
          rw [hrs'_eq]; simpa [hrs'_eq] using hlast
        exact hprop_strict (hih.2.2.2 p_last hlast' hu_ne hne)

/-- Core strip-sum strict increase for any folding at a strict interior height (`SI-05b`). -/
private lemma stripSum_fold_strict (m : ℕ) (hm : 2 ≤ m) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (w : List Bool) (b : ℤ)
    (hlo : ∃ i ≤ w.length, origHeight w i < b)
    (hhi : ∃ j ≤ w.length, b < origHeight w j) :
    stripSum m a c w < stripSum m a c (foldWord w b) := by
  classical
  -- Step 1: find the FIRST visit `k₀` to height `b`.
  have hex_hit : ∃ k, k ≤ w.length ∧ origHeight w k = b := by
    rcases hlo with ⟨i, hi, hlt⟩
    rcases hhi with ⟨j, hj, hgt⟩
    rcases le_total i j with hij | hji
    · rcases origHeight_ivt w b i j hij hj (Or.inl ⟨le_of_lt hlt, le_of_lt hgt⟩) with ⟨k, _, hk2, hkb⟩
      exact ⟨k, by omega, hkb⟩
    · rcases origHeight_ivt w b j i hji hi (Or.inr ⟨le_of_lt hlt, le_of_lt hgt⟩) with ⟨k, _, hk2, hkb⟩
      exact ⟨k, by omega, hkb⟩
  let k₀ := Nat.find hex_hit
  rcases Nat.find_spec hex_hit with ⟨hk₀_le, hk₀_eq⟩
  have hk₀_min : ∀ t < k₀, origHeight w t ≠ b := fun t ht heq =>
    Nat.find_min hex_hit ht ⟨by omega, heq⟩
  let u₀ := w.take k₀
  let tail := w.drop k₀
  have hu₀_len : u₀.length = k₀ := by simp [u₀]; omega
  have hw_split : w = u₀ ++ tail := (List.take_append_drop k₀ w).symm
  have hu₀_end : origHeight u₀ u₀.length = b := by
    rw [hu₀_len]; simp only [u₀, origHeight, List.take_take, min_self]; exact hk₀_eq
  -- Orientation `σ₀` of initial piece `u₀` (when `u₀ ≠ []`, `b ≠ 0`, so `σ₀ = decide (b < 0)`).
  let σ₀ : Bool := decide (b < 0)
  have hu₀_side : ∀ t ≤ u₀.length, if σ₀ then b ≤ origHeight u₀ t else origHeight u₀ t ≤ b := by
    intro t ht
    by_cases htk : t = u₀.length
    · rw [htk, hu₀_end]; cases σ₀ <;> simp
    · have hne_b : origHeight w t ≠ b := hk₀_min t (by omega)
      have heq : origHeight u₀ t = origHeight w t := by
        rw [hw_split, origHeight_append_left _ _ ht]
      rw [heq]
      by_cases hb0 : b < 0
      · simp only [σ₀, hb0, decide_true, ↓reduceIte]
        by_contra hlt; push Not at hlt
        have h0 : origHeight w 0 = 0 := origHeight_zero w
        rcases origHeight_ivt w b 0 t (Nat.zero_le t) (by omega) (Or.inr ⟨by omega, by omega⟩) with ⟨k', _, hk'2, hk'b⟩
        exact hk₀_min k' (by omega) hk'b
      · simp only [σ₀, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_contra hgt; push Not at hgt
        have hb_pos : 0 < b := by
          by_contra h0; have : b = 0 := by omega
          subst this; exact hk₀_min 0 (by omega) (origHeight_zero w)
        have h0 : origHeight w 0 = 0 := origHeight_zero w
        rcases origHeight_ivt w b 0 t (Nat.zero_le t) (by omega) (Or.inl ⟨by omega, by omega⟩) with ⟨k', _, hk'2, hk'b⟩
        exact hk₀_min k' (by omega) hk'b
  have hu₀_fold : foldWordFrom 0 b u₀ = if σ₀ then u₀ else flipWord u₀ := by
    cases hσ : σ₀
    · exact foldWordFrom_le 0 b u₀ (fun t ht => by simpa [hσ] using hu₀_side t ht)
    · exact foldWordFrom_ge 0 b u₀ (fun t ht => by simpa [hσ] using hu₀_side t ht)
  -- Initial meander `m₀` (transposed): `flipWord (if σ₀ then u₀ else flipWord u₀).reverse` is a positive meander!
  let u₀_pos := if σ₀ then u₀ else flipWord u₀
  let m₀ := flipWord u₀_pos.reverse
  have hm₀ : IsMeander m₀ := by
    intro k hk
    rw [flipWord_length, List.length_reverse] at hk
    rw [origHeight_flip_reverse u₀_pos k hk]
    cases hσ : σ₀
    · simp only [u₀_pos, hσ, Bool.false_eq_true, ↓reduceIte, flipWord_length] at hk ⊢
      rw [origHeight_flipWord, origHeight_flipWord]
      have h1 := hu₀_side (u₀.length - k) (by omega)
      simp [hσ] at h1; rw [hu₀_end]; omega
    · simp only [u₀_pos, hσ, ↓reduceIte] at hk ⊢
      have h1 := hu₀_side (u₀.length - k) (by omega)
      simp [hσ] at h1; rw [hu₀_end]; omega
  -- Step 2: decompose `tail` at level `0` (equivalently `b` shifted by `b`).
  rcases decompose_tail tail.length tail (le_refl _) with
    ⟨rs, u_end, σ_end, htail_eq, htail_fold, hrs_val, hm_end, hu_end_side, hu_end_nil, htail_pos, htail_neg⟩
  -- Check that `foldWordFrom b b tail = foldWordFrom 0 0 tail`.
  have hshift_fold : ∀ (v : List Bool), foldWordFrom b b v = foldWordFrom 0 0 v := by
    intro v
    apply List.ext_getElem
    · simp [foldWordFrom_length]
    · intro k hk1 hk2
      have hk : k < v.length := by rw [foldWordFrom_length] at hk1; exact hk1
      rw [foldWordFrom_getElem b b v k hk, foldWordFrom_getElem 0 0 v k hk]
      have h1 : b + origHeight v k - b = 0 + origHeight v k - 0 := by omega
      have h2 : b + origHeight v (k + 1) - b = 0 + origHeight v (k + 1) - 0 := by omega
      rw [h1, h2]
  have hfold_total : foldWord w b =
      u₀_pos ++ (rs.map posWord).flatten ++ (if σ_end then u_end else flipWord u_end) := by
    rw [← foldWordFrom_zero_eq, hw_split, foldWordFrom_append, zero_add, hu₀_end, hu₀_fold,
      hshift_fold, htail_fold, List.append_assoc]
  -- Step 3: express `stripSum w` and `stripSum (foldWord w b)` as E/O inner products!
  let i0 : Fin m := ⟨0, by omega⟩
  let il : Fin m := ⟨m - 1, by omega⟩
  let g₁ := rowToEO (rowSum (stripMat m a c (flipWord u₀.reverse)))
  let g₂ := rowToEO (rowSum (stripMat m a c m₀))
  let v₁ := vecToEO (matVec (stripMat m a c (rs.map Prod.fst).flatten) (rowSum (stripMat m a c u_end)))
  let v₂ := vecToEO (matVec (stripMat m a c (rs.map posWord).flatten)
              (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
  have hsum_eq : ∀ (x y z : List Bool),
      stripSum m a c (x ++ y ++ z) =
        ∑ q : Fin m, rowToEO (rowSum (stripMat m a c (flipWord x.reverse))) q *
          vecToEO (matVec (stripMat m a c y) (rowSum (stripMat m a c z))) q := by
    intro x y z
    rw [← dot_eq_eo]
    have htr : ∀ r : Fin m, rowSum (stripMat m a c (flipWord x.reverse)) r =
        ∑ i : Fin m, stripMat m a c x i r := by
      intro r
      rw [← stripMat_transpose]; rfl
    simp_rw [htr]
    simp only [stripSum, stripMat_append, rowSum, matVec, matMul]
    -- Expand `∑ i, ∑ j, ((K_x * K_y) * K_z) i j` = `∑ r, (∑ i, K_x i r) * (∑ s, K_y r s * (∑ j, K_z s j))`
    calc ∑ i : Fin m, ∑ j : Fin m,
          ∑ s : Fin m, (∑ r : Fin m, stripMat m a c x i r * stripMat m a c y r s) * stripMat m a c z s j
        = ∑ i : Fin m, ∑ r : Fin m, ∑ s : Fin m, ∑ j : Fin m,
            stripMat m a c x i r * stripMat m a c y r s * stripMat m a c z s j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            have h1 : ∀ s : Fin m,
                (∑ j : Fin m, (∑ r : Fin m, stripMat m a c x i r * stripMat m a c y r s) * stripMat m a c z s j) =
                ∑ r : Fin m, ∑ j : Fin m, stripMat m a c x i r * stripMat m a c y r s * stripMat m a c z s j := by
              intro s
              simp_rw [Finset.sum_mul]; exact Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
      _ = ∑ r : Fin m, (∑ i : Fin m, stripMat m a c x i r) *
            (∑ s : Fin m, stripMat m a c y r s * ∑ j : Fin m, stripMat m a c z s j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hw_sum : stripSum m a c w = ∑ q : Fin m, g₁ q * v₁ q := by
    have : w = u₀ ++ (rs.map Prod.fst).flatten ++ u_end := by
      rw [hw_split, htail_eq, List.append_assoc]
    rw [this]; exact hsum_eq u₀ (rs.map Prod.fst).flatten u_end
  have hfold_sum : stripSum m a c (foldWord w b) = ∑ q : Fin m, g₂ q * v₂ q := by
    rw [hfold_total]
    exact hsum_eq u₀_pos (rs.map posWord).flatten (if σ_end then u_end else flipWord u_end)
  rw [hw_sum, hfold_sum]
  -- Properties of `g₁, g₂` from `meander_vecToEO_nonneg` (noting `rowToEO f q = basisWt m q * vecToEO f q`)
  have hrow_eq_wt : ∀ (f : Fin m → ℝ) (q : Fin m), rowToEO f q = basisWt m q * vecToEO f q := by
    intro f q; simp only [rowToEO, vecToEO]
    have hwt : basisWt m q ≠ 0 := ne_of_gt (basisWt_pos m q)
    have hcomm : (∑ i : Fin m, f i * basisVec m q i) = ∑ i : Fin m, basisVec m q i * f i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, mul_div_cancel₀ _ hwt]
  have hm₀_eo := meander_vecToEO_nonneg m hm a c ha hc hm₀
  have hg_sign : ∀ q : Fin m, g₁ q = (if σ₀ then 1 else eoSign m q) * g₂ q := by
    intro q
    cases hσ : σ₀
    · simp only [g₁, g₂, m₀, u₀_pos, hσ, Bool.false_eq_true, ↓reduceIte]
      have hfl : flipWord u₀.reverse = flipWord (flipWord (flipWord u₀).reverse) := by
        simp [flipWord, List.map_reverse]
      have hrev : rowSum (stripMat m a c (flipWord u₀.reverse)) =
          revVec (rowSum (stripMat m a c (flipWord (flipWord u₀).reverse))) := by
        funext x; simp only [revVec, rowSum]
        conv_lhs => rw [hfl, stripMat_flipWord]
        simp only [revMat]
        exact Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c (flipWord (flipWord u₀).reverse) (revIdx x) j)
      rw [hrev, rowToEO_revVec]
    · simp [g₁, g₂, m₀, u₀_pos, hσ]
  have hg₂_nn : ∀ q : Fin m, 0 ≤ g₂ q := fun q => by
    dsimp only [g₂]; rw [hrow_eq_wt]; exact mul_nonneg (le_of_lt (basisWt_pos m q)) (hm₀_eo.1 q)
  have hg_dom : EODomVec g₁ g₂ := fun q => by
    rw [hg_sign q, abs_mul]
    have habs : |if σ₀ then (1 : ℝ) else eoSign m q| = 1 := by
      cases σ₀
      · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      · norm_num
    rw [habs, one_mul, abs_of_nonneg (hg₂_nn q)]
  have hg₂_0 : 0 < g₂ i0 := by
    dsimp only [g₂]; rw [hrow_eq_wt]; exact mul_pos (basisWt_pos m i0) hm₀_eo.2.1
  have heo0 : eoSign m i0 = 1 := by simp [eoSign, i0]; omega
  have heol : eoSign m il = -1 := by
    unfold eoSign; have : ¬(2 * il.1 + 1 ≤ m) := by dsimp [il]; omega
    simp [this]
  have hg_0_eq : g₁ i0 = g₂ i0 := by rw [hg_sign, heo0]; cases σ₀ <;> simp
  have hrc := right_chain_eo m hm a c ha hc rs u_end σ_end hrs_val hm_end
  -- Step 4: Both orientations `true` and `false` occur among nonempty pieces!
  have hhas_true : (u₀ ≠ [] ∧ σ₀ = true) ∨ (∃ p ∈ rs, p.2 = true) ∨ (u_end ≠ [] ∧ σ_end = true) := by
    rcases hhi with ⟨j, hj, hgt⟩
    by_cases hju : j ≤ u₀.length
    · left
      have hu_ne : u₀ ≠ [] := by
        intro hnil; rw [hnil] at hju; have : j = 0 := by simpa using hju
        subst this; rw [origHeight_zero] at hgt
        -- if `u₀ = []`, `b = 0`, contradicting `0 < b`
        have : origHeight u₀ u₀.length = 0 := by simp [hnil, origHeight]
        omega
      have h1 : origHeight u₀ j = origHeight w j := by
        rw [hw_split, origHeight_append_left _ _ hju]
      have hσt : σ₀ = true := by
        cases hσ : σ₀
        · have := hu₀_side j hju; simp [hσ] at this; omega
        · rfl
      exact ⟨hu_ne, hσt⟩
    · right
      obtain ⟨q, rfl⟩ : ∃ q, j = u₀.length + q := ⟨j - u₀.length, by omega⟩
      have hq : q ≤ tail.length := by
        have : w.length = u₀.length + tail.length := by rw [hw_split, List.length_append]
        omega
      rw [hw_split, origHeight_append_right, hu₀_end] at hgt
      exact htail_pos ⟨q, hq, by omega⟩
  have hhas_false : (u₀ ≠ [] ∧ σ₀ = false) ∨ (∃ p ∈ rs, p.2 = false) ∨ (u_end ≠ [] ∧ σ_end = false) := by
    rcases hlo with ⟨i, hi, hlt⟩
    by_cases hiu : i ≤ u₀.length
    · left
      have hu_ne : u₀ ≠ [] := by
        intro hnil; rw [hnil] at hiu; have : i = 0 := by simpa using hiu
        subst this; rw [origHeight_zero] at hlt
        have : origHeight u₀ u₀.length = 0 := by simp [hnil, origHeight]
        omega
      have h1 : origHeight u₀ i = origHeight w i := by
        rw [hw_split, origHeight_append_left _ _ hiu]
      have hσf : σ₀ = false := by
        cases hσ : σ₀
        · rfl
        · have := hu₀_side i hiu; simp [hσ] at this; omega
      exact ⟨hu_ne, hσf⟩
    · right
      obtain ⟨q, rfl⟩ : ∃ q, i = u₀.length + q := ⟨i - u₀.length, by omega⟩
      have hq : q ≤ tail.length := by
        have : w.length = u₀.length + tail.length := by rw [hw_split, List.length_append]
        omega
      rw [hw_split, origHeight_append_right, hu₀_end] at hlt
      exact htail_neg ⟨q, hq, by omega⟩
  -- Build the list of orientations of all nonempty pieces:
  let s_init : List Bool := if u₀ = [] then [] else [σ₀]
  let s_mid : List Bool := rs.map Prod.snd
  let s_end : List Bool := if u_end = [] then [] else [σ_end]
  let s_all : List Bool := s_init ++ s_mid ++ s_end
  have hmem_t : true ∈ s_all := by
    rcases hhas_true with ⟨hne, hσ⟩ | ⟨p, hp, hσ⟩ | ⟨hne, hσ⟩
    · simp [s_all, s_init, hne, hσ]
    · simp only [s_all, s_mid, List.mem_append, List.mem_map]
      left; right; exact ⟨p, hp, hσ⟩
    · simp [s_all, s_end, hne, hσ]
  have hmem_f : false ∈ s_all := by
    rcases hhas_false with ⟨hne, hσ⟩ | ⟨p, hp, hσ⟩ | ⟨hne, hσ⟩
    · simp [s_all, s_init, hne, hσ]
    · simp only [s_all, s_mid, List.mem_append, List.mem_map]
      left; right; exact ⟨p, hp, hσ⟩
    · simp [s_all, s_end, hne, hσ]
  -- Check if there is an opposite-sign transition inside `rs` or between `rs` and `u_end`:
  by_cases hflip_rs : ∃ (i : ℕ) (hi : i + 1 < rs.length), (rs[i]'(by omega)).2 ≠ (rs[i + 1]'hi).2
  · exact eo_dot_strict_of_entry hg_dom hrc.1 i0
      (by rw [hg_0_eq]; exact mul_lt_mul_of_pos_left (hrc.2.2.1 hflip_rs) hg₂_0)
  · by_cases hflip_end : ∃ p, rs.getLast? = some p ∧ u_end ≠ [] ∧ p.2 ≠ σ_end
    · rcases hflip_end with ⟨p, hlast, hu_ne, hne⟩
      exact eo_dot_strict_of_entry hg_dom hrc.1 i0
        (by rw [hg_0_eq]; exact mul_lt_mul_of_pos_left (hrc.2.2.2 p hlast hu_ne hne) hg₂_0)
    · -- Otherwise, the sign flip MUST occur right at the boundary of `u₀` (so `u₀ ≠ []`)!
      have hu₀_ne : u₀ ≠ [] := by
        intro hnil
        have hs_all_eq : s_all = s_mid ++ s_end := by simp [s_all, s_init, hnil]
        rw [hs_all_eq] at hmem_t hmem_f
        rcases list_bool_adj_flip (s_mid ++ s_end) hmem_t hmem_f with ⟨idx, hidx, hne_adj⟩
        by_cases h1 : idx + 1 < s_mid.length
        · apply hflip_rs
          have hml : s_mid.length = rs.length := by simp [s_mid]
          refine ⟨idx, by omega, ?_⟩
          have ha : (s_mid ++ s_end)[idx]'(by omega) = (rs[idx]'(by omega)).2 := by
            rw [List.getElem_append_left (by omega)]; simp [s_mid]
          have hb : (s_mid ++ s_end)[idx + 1]'hidx = (rs[idx + 1]'(by omega)).2 := by
            rw [List.getElem_append_left h1]; simp [s_mid]
          rwa [ha, hb] at hne_adj
        · have hne_end : u_end ≠ [] := by
            intro he
            have hel : s_end = [] := by simp [s_end, he]
            rw [hel, List.append_nil] at hidx
            omega
          have hmid_pos : 0 < rs.length := by
            by_contra h0; push Not at h0
            have hml : s_mid.length = 0 := by simp only [s_mid, List.length_map]; omega
            have hel : s_end.length = 1 := by simp [s_end, hne_end]
            rw [List.length_append, hml, hel] at hidx
            omega
          have hidx_eq : idx = rs.length - 1 := by
            have hml : s_mid.length = rs.length := by simp [s_mid]
            have hel : s_end.length = 1 := by simp [s_end, hne_end]
            rw [List.length_append, hml, hel] at hidx
            omega
          apply hflip_end
          have hlast_eq : rs.getLast? = some (rs[rs.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_getElem?]
            simp [List.getElem?_eq_getElem (by omega : rs.length - 1 < rs.length)]
          refine ⟨rs[rs.length - 1]'(by omega), hlast_eq, hne_end, ?_⟩
          have ha : (s_mid ++ s_end)[idx]'(by omega) = (rs[rs.length - 1]'(by omega)).2 := by
            rw [List.getElem_append_left (by simp [s_mid]; omega)]; simp [s_mid, hidx_eq]
          have hb : (s_mid ++ s_end)[idx + 1]'hidx = σ_end := by
            rw [List.getElem_append_right (by simp [s_mid]; omega)]
            have : idx + 1 - s_mid.length = 0 := by simp [s_mid]; omega
            simp [s_end, hne_end, this]
          rwa [ha, hb] at hne_adj
      have hm₀_ne : m₀ ≠ [] := by
        cases hσ : σ₀ <;> simp [m₀, u₀_pos, hσ, hu₀_ne, flipWord]
      have hg₂_l : 0 < g₂ il := by
        dsimp only [g₂]; rw [hrow_eq_wt]; exact mul_pos (basisWt_pos m il) (hm₀_eo.2.2 hm₀_ne)
      cases hrs_eq : rs with
      | nil =>
        have hu_end_ne : u_end ≠ [] := by
          intro hnil
          have : s_all = [σ₀] := by simp [s_all, s_init, s_mid, s_end, hu₀_ne, hrs_eq, hnil]
          rw [this] at hmem_t hmem_f; simp at hmem_t hmem_f
          rw [hmem_t] at hmem_f; cases hmem_f
        have hσ_ne : σ₀ ≠ σ_end := by
          intro heq
          have : s_all = [σ₀, σ₀] := by simp [s_all, s_init, s_mid, s_end, hu₀_ne, hrs_eq, hu_end_ne, heq]
          rw [this] at hmem_t hmem_f; simp at hmem_t hmem_f
          rw [hmem_t] at hmem_f; cases hmem_f
        have hme := meander_vecToEO_nonneg m hm a c ha hc hm_end
        have hu_pos_ne : (if σ_end then u_end else flipWord u_end) ≠ [] := by
          cases σ_end <;> simp [hu_end_ne, flipWord]
        have hv₂_l : 0 < v₂ il := by
          have hm2 : matVec (matId m) (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) =
              rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end)) := by
            funext i; simp [matVec, matId]
          simpa [v₂, hrs_eq, stripMat, hm2] using hme.2.2 hu_pos_ne
        have hv₁_l : v₁ il = (if σ_end then 1 else -1) * v₂ il := by
          have hm1 : matVec (matId m) (rowSum (stripMat m a c u_end)) = rowSum (stripMat m a c u_end) := by
            funext i; simp [matVec, matId]
          have hm2 : matVec (matId m) (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))) =
              rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end)) := by
            funext i; simp [matVec, matId]
          simp only [v₁, v₂, hrs_eq, List.map_nil, List.flatten_nil, stripMat, hm1, hm2]
          cases hσ : σ_end
          · have hrev : rowSum (stripMat m a c u_end) =
                revVec (rowSum (stripMat m a c (flipWord u_end))) := by
              funext x; simp only [revVec, rowSum, stripMat_flipWord, revMat, revIdx_involutive]
              exact (Equiv.sum_comp (revEquiv m) (fun j => stripMat m a c u_end x j)).symm
            rw [hrev, vecToEO_revVec, heol]; simp
          · simp
        refine eo_dot_strict_of_entry hg_dom hrc.1 il ?_
        have hflip : g₁ il * v₁ il = -(g₂ il * v₂ il) := by
          rw [hg_sign, hv₁_l, heol]
          cases hσ0 : σ₀ <;> cases hσe : σ_end <;> simp_all
        have hpos_t : 0 < g₂ il * v₂ il := mul_pos hg₂_l hv₂_l
        rw [hflip]; linarith
      | cons p rs' =>
        have hσ_ne : σ₀ ≠ p.2 := by
          intro heq
          have hall_idx : ∀ (idx : ℕ) (hidx : idx < (p :: rs').length), ((p :: rs')[idx]'hidx).2 = σ₀ := by
            intro idx
            induction idx with
            | zero => intro _; simpa using heq.symm
            | succ idx ihidx =>
              intro hidx
              have hprev := ihidx (by omega)
              by_contra hne_s
              apply hflip_rs
              rw [hrs_eq]
              refine ⟨idx, hidx, ?_⟩
              rw [hprev]; exact Ne.symm hne_s
          have hall_rs : ∀ q ∈ p :: rs', q.2 = σ₀ := by
            intro q hq
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
            exact hall_idx idx hidx
          have hall_end : u_end ≠ [] → σ_end = σ₀ := by
            intro hne_e
            by_contra hne_s
            apply hflip_end
            have hne_rs : (p :: rs') ≠ [] := List.cons_ne_nil p rs'
            have hlast_mem : (p :: rs').getLast hne_rs ∈ p :: rs' := List.getLast_mem hne_rs
            refine ⟨(p :: rs').getLast hne_rs, ?_, hne_e, ?_⟩
            · rw [hrs_eq, List.getLast?_eq_some_getLast hne_rs]
            · rw [hall_rs _ hlast_mem]; exact Ne.symm hne_s
          have hall_all : ∀ x ∈ s_all, x = σ₀ := by
            intro x hx
            simp only [s_all, s_init, s_mid, s_end, hrs_eq, List.mem_append, List.mem_map] at hx
            rcases hx with (h1 | ⟨q, hq, rfl⟩) | h3
            · simp [hu₀_ne] at h1; exact h1
            · exact hall_rs q hq
            · by_cases he : u_end = []
              · simp [he] at h3
              · simp [he] at h3; rw [h3, hall_end he]
          have h1 := hall_all true hmem_t
          have h2 := hall_all false hmem_f
          rw [← h1] at h2; cases h2
        -- Expand `∑ x, g₁ x * (M₁ * w₁) x < ∑ x, g₂ x * (M₂ * w₂) x`!
        set M₁ := toEO (stripMat m a c p.1)
        set M₂ := toEO (stripMat m a c (posWord p))
        set w₁ := vecToEO (matVec (stripMat m a c (rs'.map Prod.fst).flatten)
                    (rowSum (stripMat m a c u_end)))
        set w₂ := vecToEO (matVec (stripMat m a c (rs'.map posWord).flatten)
                    (rowSum (stripMat m a c (if σ_end then u_end else flipWord u_end))))
        have hp_val := hrs_val p (by rw [hrs_eq]; exact List.mem_cons_self ..)
        have hret := return_toEO_nonneg m hm a c ha hc hp_val.2.1
        have hp_ne : posWord p ≠ [] := by
          cases hσ : p.2 <;> simp [posWord, hσ, hp_val.1, flipWord]
        have hret_str := hret.2.2 hp_ne
        have hM_sign : ∀ x y : Fin m, M₁ x y = (if p.2 then 1 else eoSign m x * eoSign m y) * M₂ x y := by
          intro x y
          cases hσ : p.2
          · simp only [M₁, M₂, posWord, hσ, Bool.false_eq_true, ↓reduceIte]
            have hfl : p.1 = flipWord (flipWord p.1) := (flipWord_involutive p.1).symm
            conv_lhs => rw [hfl, stripMat_flipWord]; exact toEO_revMat _ x y
          · simp [M₁, M₂, posWord, hσ]
        have hM_dom : EODomMat M₁ M₂ := by
          intro x y; rw [hM_sign x y, abs_mul]
          have habs : |if p.2 then (1 : ℝ) else eoSign m x * eoSign m y| = 1 := by
            cases p.2
            · unfold eoSign; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
            · norm_num
          rw [habs, one_mul, abs_of_nonneg (hret.1 x y)]
        have hw_sub := right_chain_eo m hm a c ha hc rs' u_end σ_end
          (fun q hq => hrs_val q (by rw [hrs_eq]; exact List.mem_cons_of_mem _ hq)) hm_end
        have hv₁_eq : v₁ = matVec M₁ w₁ := by
          have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
              matVec (matMul A B) f = matVec A (matVec B f) := by
            intro A B f; funext i
            simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          simp only [v₁, w₁, M₁, hrs_eq, List.map_cons, List.flatten_cons, stripMat_append]
          rw [hmatVec_mul, vecToEO_matVec]
        have hv₂_eq : v₂ = matVec M₂ w₂ := by
          have hmatVec_mul : ∀ (A B : Mat m) (f : Fin m → ℝ),
              matVec (matMul A B) f = matVec A (matVec B f) := by
            intro A B f; funext i
            simp only [matVec, matMul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          simp only [v₂, w₂, M₂, hrs_eq, List.map_cons, List.flatten_cons, stripMat_append]
          rw [hmatVec_mul, vecToEO_matVec]
        have hM00 : M₁ i0 i0 = M₂ i0 i0 := by rw [hM_sign, heo0]; cases p.2 <;> simp
        rw [hv₁_eq, hv₂_eq]
        simp only [matVec, Finset.mul_sum]
        by_cases hw_lt : w₁ i0 < w₂ i0
        · refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => ?_)
            ⟨i0, Finset.mem_univ i0, Finset.sum_lt_sum (fun y _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩⟩
          · have h1 : g₁ x * (M₁ x y * w₁ y) ≤ |g₁ x * (M₁ x y * w₁ y)| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have h2 := mul_le_mul (hg_dom x)
              (mul_le_mul (hM_dom x y) (hw_sub.1 y) (abs_nonneg _) (le_trans (abs_nonneg _) (hM_dom x y)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hg₂_nn x)
            linarith
          · have h1 : g₁ i0 * (M₁ i0 y * w₁ y) ≤ |g₁ i0 * (M₁ i0 y * w₁ y)| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have h2 := mul_le_mul (hg_dom i0)
              (mul_le_mul (hM_dom i0 y) (hw_sub.1 y) (abs_nonneg _) (le_trans (abs_nonneg _) (hM_dom i0 y)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hg₂_nn i0)
            linarith
          · rw [hg_0_eq, hM00]
            exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw_lt hret.2.1) hg₂_0
        · have hw_eq : w₁ i0 = w₂ i0 := le_antisymm (le_trans (le_abs_self _) (hw_sub.1 i0)) (not_lt.mp hw_lt)
          refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => ?_)
            ⟨il, Finset.mem_univ il, Finset.sum_lt_sum (fun y _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩⟩
          · have h1 : g₁ x * (M₁ x y * w₁ y) ≤ |g₁ x * (M₁ x y * w₁ y)| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have h2 := mul_le_mul (hg_dom x)
              (mul_le_mul (hM_dom x y) (hw_sub.1 y) (abs_nonneg _) (le_trans (abs_nonneg _) (hM_dom x y)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hg₂_nn x)
            linarith
          · have h1 : g₁ il * (M₁ il y * w₁ y) ≤ |g₁ il * (M₁ il y * w₁ y)| := le_abs_self _
            rw [abs_mul, abs_mul] at h1
            have h2 := mul_le_mul (hg_dom il)
              (mul_le_mul (hM_dom il y) (hw_sub.1 y) (abs_nonneg _) (le_trans (abs_nonneg _) (hM_dom il y)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hg₂_nn il)
            linarith
          · have hflip : g₁ il * (M₁ il i0 * w₁ i0) = -(g₂ il * (M₂ il i0 * w₂ i0)) := by
              rw [hg_sign, hM_sign, hw_eq, heo0, heol]
              cases hσ0 : σ₀ <;> cases hp2 : p.2 <;> simp_all
            have hpos_t : 0 < g₂ il * (M₂ il i0 * w₂ i0) :=
              mul_pos hg₂_l (mul_pos hret_str.2 hw_sub.2.1)
            rw [hflip]; linarith

/-- Verification of `SI-05b`: strict increase of `expectedClippedRange` under any strict interior fold. -/
theorem strict_fold_gain_verified : StrictFoldGainProp := by
  intro m hm a c ha hc w b hlo hhi
  rw [mask_strip_identity_verified m (by omega) a c w,
    mask_strip_identity_verified m (by omega) a c (foldWord w b)]
  exact stripSum_fold_strict m hm a c ha hc w b hlo hhi

/-! ### Part 4: Unique Optimality of Alternating Words (`SI-05c`, `SI-05d`) -/

private def origMax (w : List Bool) : ℤ :=
  (Finset.univ.image (fun k : Fin (w.length + 1) => origHeight w k.1)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

private def origMin (w : List Bool) : ℤ :=
  (Finset.univ.image (fun k : Fin (w.length + 1) => origHeight w k.1)).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

private def origRange (w : List Bool) : ℕ :=
  (origMax w - origMin w).toNat

private lemma origMin_le (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    origMin w ≤ origHeight w k :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(⟨k, Nat.lt_succ_of_le hk⟩ : Fin (w.length + 1)), Finset.mem_univ _, rfl⟩)

private lemma le_origMax (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    origHeight w k ≤ origMax w := by
  unfold origMax
  exact Finset.le_max' (Finset.univ.image (fun j : Fin (w.length + 1) => origHeight w j.1)) _
    (Finset.mem_image.mpr ⟨(⟨k, Nat.lt_succ_of_le hk⟩ : Fin (w.length + 1)), Finset.mem_univ _, rfl⟩)

private lemma exists_origMin (w : List Bool) : ∃ i ≤ w.length, origHeight w i = origMin w := by
  have hmem := Finset.min'_mem (Finset.univ.image (fun k : Fin (w.length + 1) => origHeight w k.1))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  exact ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩

private lemma exists_origMax (w : List Bool) : ∃ j ≤ w.length, origHeight w j = origMax w := by
  have hmem := Finset.max'_mem (Finset.univ.image (fun k : Fin (w.length + 1) => origHeight w k.1))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  exact ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩

private lemma origRange_fold_lt (w : List Bool) (b : ℤ)
    (hlo : origMin w < b) (hhi : b < origMax w) :
    origRange (foldWord w b) < origRange w := by
  have hlen : (foldWord w b).length = w.length := by simp [foldWord]
  rcases exists_origMin (foldWord w b) with ⟨i, hi, hmin_eq⟩
  rcases exists_origMax (foldWord w b) with ⟨j, hj, hmax_eq⟩
  have hfi := origHeight_foldWord b w i (by omega)
  have hfj := origHeight_foldWord b w j (by omega)
  have hi_lo := origMin_le w i (by omega)
  have hi_hi := le_origMax w i (by omega)
  have hj_lo := origMin_le w j (by omega)
  have hj_hi := le_origMax w j (by omega)
  have hnonneg : 0 ≤ |origHeight w i - b| := abs_nonneg _
  have hupper : |origHeight w j - b| ≤ max (origMax w - b) (b - origMin w) := by
    have h1 : origHeight w j - b ≤ max (origMax w - b) (b - origMin w) :=
      le_trans (by omega) (le_max_left _ _)
    have h2 : -(origHeight w j - b) ≤ max (origMax w - b) (b - origMin w) :=
      le_trans (by omega) (le_max_right _ _)
    rw [abs_le]; exact ⟨by linarith, h1⟩
  have hstrict : max (origMax w - b) (b - origMin w) < origMax w - origMin w := by
    rw [max_lt_iff]; omega
  simp only [origRange]
  omega

private lemma isAlternating_iff_origRange_le_one (w : List Bool) :
    IsAlternating w ↔ origRange w ≤ 1 := by
  constructor
  · intro halt
    -- Strong 2-step induction: every even index has height 0, every odd index has height `signStep w[0]`!
    have hbound : ∀ k ≤ w.length,
        (Even k → origHeight w k = 0) ∧
        (Odd k → ∃ h0 : 0 < w.length, origHeight w k = signStep (w[0]'h0)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 =>
          refine ⟨fun _ => origHeight_zero w, fun hodd => ?_⟩
          rcases hodd with ⟨m, hm⟩; omega
        | 1 =>
          refine ⟨fun hev => ?_, fun _ => ⟨by omega, ?_⟩⟩
          · rcases hev with ⟨m, hm⟩; omega
          · rw [origHeight_succ w (by omega), origHeight_zero, zero_add]
        | k' + 2 =>
          have hne := halt k' (by omega)
          have hstep : origHeight w (k' + 2) = origHeight w k' +
              (signStep (w[k']'(by omega)) + signStep (w[k' + 1]'(by omega))) := by
            rw [origHeight_succ w (by omega), origHeight_succ w (by omega)]; ring
          have hcancel : signStep (w[k']'(by omega)) + signStep (w[k' + 1]'(by omega)) = 0 := by
            cases ha : w[k']'(by omega) <;> cases hb : w[k' + 1]'(by omega) <;> simp_all [signStep]
          rw [hstep, hcancel, add_zero]
          have hih := ih k' (by omega) (by omega)
          refine ⟨fun hev => hih.1 (by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩),
            fun hodd => hih.2 (by rcases hodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)⟩
    rcases exists_origMin w with ⟨i, hi, hmin_eq⟩
    rcases exists_origMax w with ⟨j, hj, hmax_eq⟩
    have hi_val : origHeight w i = 0 ∨ ∃ h0 : 0 < w.length, origHeight w i = signStep (w[0]'h0) := by
      rcases Nat.even_or_odd i with hev | hodd
      · left; exact (hbound i hi).1 hev
      · right; exact (hbound i hi).2 hodd
    have hj_val : origHeight w j = 0 ∨ ∃ h0 : 0 < w.length, origHeight w j = signStep (w[0]'h0) := by
      rcases Nat.even_or_odd j with hev | hodd
      · left; exact (hbound j hj).1 hev
      · right; exact (hbound j hj).2 hodd
    simp only [origRange]
    rcases hi_val with h1 | ⟨h0, h1⟩ <;> rcases hj_val with h2 | ⟨h0', h2⟩
    · omega
    · cases hs : w[0]'h0' <;> rw [hs] at h2 <;> simp [signStep] at h2 <;> omega
    · cases hs : w[0]'h0 <;> rw [hs] at h1 <;> simp [signStep] at h1 <;> omega
    · have : w[0]'h0 = w[0]'h0' := rfl
      omega
  · intro hle i hi heq
    have h1 : origHeight w (i + 2) = origHeight w i + 2 * signStep (w[i]'(by omega)) := by
      rw [origHeight_succ w hi, origHeight_succ w (by omega), ← heq]; ring
    have hlo1 := origMin_le w i (by omega)
    have hhi1 := le_origMax w i (by omega)
    have hlo2 := origMin_le w (i + 2) (by omega)
    have hhi2 := le_origMax w (i + 2) (by omega)
    simp only [origRange] at hle
    cases hs : w[i]'(by omega) <;> rw [hs] at h1 <;> simp [signStep] at h1 <;> omega

private lemma alternating_eq_or_flip {w v : List Bool}
    (hlen : w.length = v.length) (hw : IsAlternating w) (hv : IsAlternating v) :
    w = v ∨ w = flipWord v := by
  by_cases h0 : w.length = 0
  · left
    have h1 : w = [] := List.eq_nil_of_length_eq_zero h0
    have h2 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  · have hpos : 0 < w.length := by omega
    by_cases hhead : w[0]'hpos = v[0]'(by omega)
    · left
      apply List.ext_getElem hlen
      intro k hk1 hk2
      induction k with
      | zero => exact hhead
      | succ k ih =>
        have hprev := ih (by omega) (by omega)
        have h1 := hw k hk1
        have h2 := hv k hk2
        rw [hprev] at h1
        cases ha : w[k + 1]'hk1 <;> cases hb : v[k + 1]'hk2 <;> cases hc : v[k]'(by omega) <;>
          simp_all
    · right
      apply List.ext_getElem (by rw [flipWord_length]; exact hlen)
      intro k hk1 hk2
      have hk2' : k < v.length := by rw [flipWord_length] at hk2; exact hk2
      simp only [flipWord, List.getElem_map]
      induction k with
      | zero =>
        cases ha : w[0]'hpos <;> cases hb : v[0]'(by omega) <;> simp_all
      | succ k ih =>
        have hprev := ih (by omega) (by omega) (by omega)
        have h1 := hw k hk1
        have h2 := hv k hk2'
        rw [hprev] at h1
        cases ha : w[k + 1]'hk1 <;> cases hb : v[k + 1]'hk2' <;> cases hc : v[k]'(by omega) <;>
          simp_all

/-- Verification of `SI-05c`: alternating words are the unique maximizers of `L_m` for every `m ≥ 2`. -/
theorem alternating_unique_max_verified : AlternatingUniqueMaxProp := by
  intro m hm a c ha hc n hn w v hwl hvl hv_alt
  -- Strong induction on `origRange w`
  have hmain : ∀ (R : ℕ) (u : List Bool), origRange u = R → u.length = n →
      expectedClippedRange m a c u ≤ expectedClippedRange m a c v ∧
      (expectedClippedRange m a c u = expectedClippedRange m a c v ↔ IsAlternating u) := by
    intro R
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro u hR hul
      by_cases hle1 : R ≤ 1
      · have hu_alt : IsAlternating u := (isAlternating_iff_origRange_le_one u).mpr (by omega)
        have heq_val : expectedClippedRange m a c u = expectedClippedRange m a c v := by
          rcases alternating_eq_or_flip (by omega : u.length = v.length) hu_alt hv_alt with rfl | rfl
          · rfl
          · rw [mask_strip_identity_verified m (by omega) a c (flipWord v),
              mask_strip_identity_verified m (by omega) a c v, stripSum_flipWord]
        exact ⟨le_of_eq heq_val, ⟨fun _ => hu_alt, fun _ => heq_val⟩⟩
      · have hnot_alt : ¬IsAlternating u := fun h =>
          hle1 (by rw [← hR]; exact (isAlternating_iff_origRange_le_one u).mp h)
        let b : ℤ := origMin u + 1
        have hmin_lt : origMin u < b := by dsimp [b]; omega
        have hmax_gt : b < origMax u := by
          have : 2 ≤ origRange u := by omega
          simp only [origRange] at this
          dsimp [b]; omega
        rcases exists_origMin u with ⟨i, hi, hmin_eq⟩
        rcases exists_origMax u with ⟨j, hj, hmax_eq⟩
        have hgain : expectedClippedRange m a c u < expectedClippedRange m a c (foldWord u b) :=
          strict_fold_gain_verified m hm a c ha hc u b ⟨i, hi, by omega⟩ ⟨j, hj, by omega⟩
        have hR_lt : origRange (foldWord u b) < R := by
          rw [← hR]; exact origRange_fold_lt u b hmin_lt hmax_gt
        have hflen : (foldWord u b).length = n := by simp [foldWord, hul]
        have hih := ih (origRange (foldWord u b)) hR_lt (foldWord u b) rfl hflen
        have hstrict : expectedClippedRange m a c u < expectedClippedRange m a c v :=
          lt_of_lt_of_le hgain hih.1
        exact ⟨le_of_lt hstrict, ⟨fun h => absurd h (ne_of_lt hstrict), fun h => absurd h hnot_alt⟩⟩
  exact hmain (origRange w) w rfl hwl

private lemma sum_maskWeight_one (r : ℝ) : ∀ (n : ℕ),
    (∑ mask : Fin n → Bool, maskWeight (1 - r) r mask) = 1 := by
  intro n
  induction n with
  | zero => simp [maskWeight]
  | succ n ih =>
    have heq := (Equiv.sum_comp (maskConsEquiv n) (fun mask => maskWeight (1 - r) r mask)).symm
    rw [heq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, maskConsEquiv, Equiv.coe_fn_mk, maskWeight_cons,
      Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum, ih]
    ring

private lemma retainedRange_le_length (w : List Bool) (mask : Fin w.length → Bool) :
    retainedRange w mask ≤ (w.length : ℤ) := by
  have hmin_mem : retainedMin w mask ∈ Finset.univ.image (retainedHeight w mask) :=
    Finset.min'_mem _ _
  have hmax_mem : retainedMax w mask ∈ Finset.univ.image (retainedHeight w mask) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmin_mem with ⟨k₁, _, hk₁⟩
  rcases Finset.mem_image.mp hmax_mem with ⟨k₂, _, hk₂⟩
  have hdiff_le : ∀ a b : Fin (w.length + 1),
      retainedHeight w mask a - retainedHeight w mask b ≤ (w.length : ℤ) := by
    intro a b
    simp only [retainedHeight, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin w.length,
          ((if i.1 < a.1 ∧ mask i then signStep w[i] else (0 : ℤ)) -
           (if i.1 < b.1 ∧ mask i then signStep w[i] else 0))
        ≤ ∑ _i : Fin w.length, (1 : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs <;> cases w[i] <;> simp [signStep]
      _ = (w.length : ℤ) := by simp
  simp only [retainedRange, ← hk₁, ← hk₂]
  exact hdiff_le k₂ k₁

/-- Verification of `SI-05d`: alternating words uniquely minimize the expected retained range `E[D_w]`. -/
theorem expected_range_unique_min_verified : ExpectedRangeUniqueMinProp := by
  intro r hr0 hr1 n hn w v hwl hvl hv_alt
  have hrel : ∀ (u : List Bool), u.length = n →
      expectedClippedRange (n + 1) (1 - r) r u = (n + 1 : ℝ) - expectedRange r u := by
    intro u hul
    simp only [expectedClippedRange, expectedRange]
    have hterm : ∀ mask : Fin u.length → Bool,
        maskWeight (1 - r) r mask * ((((n + 1 : ℕ) : ℤ) - retainedRange u mask).toNat : ℝ) =
        maskWeight (1 - r) r mask * (n + 1 : ℝ) -
        maskWeight (1 - r) r mask * (retainedRange u mask : ℝ) := by
      intro mask
      have hle : retainedRange u mask ≤ (n : ℤ) := by
        rw [← hul]; exact retainedRange_le_length u mask
      have hcast : ((((n + 1 : ℕ) : ℤ) - retainedRange u mask).toNat : ℝ) =
          (n + 1 : ℝ) - (retainedRange u mask : ℝ) := by
        have hnn : 0 ≤ ((n + 1 : ℕ) : ℤ) - retainedRange u mask := by omega
        have h1 : ((((n + 1 : ℕ) : ℤ) - retainedRange u mask).toNat : ℤ) =
            ((n + 1 : ℕ) : ℤ) - retainedRange u mask := Int.toNat_of_nonneg hnn
        have h2 : (((((n + 1 : ℕ) : ℤ) - retainedRange u mask).toNat : ℤ) : ℝ) =
            ((((n + 1 : ℕ) : ℤ) - retainedRange u mask : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        exact h2
      rw [hcast]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_maskWeight_one r u.length, one_mul]
  have hmax := alternating_unique_max_verified (n + 1) (by omega) (1 - r) r (by linarith) hr0
    n hn w v hwl hvl hv_alt
  rw [hrel w hwl, hrel v hvl] at hmax
  constructor
  · linarith [hmax.1]
  · constructor
    · intro heq; exact hmax.2.mp (by linarith)
    · intro halt; have := hmax.2.mpr halt; linarith

end ShannonInvestigations.AlternatingDeletion
