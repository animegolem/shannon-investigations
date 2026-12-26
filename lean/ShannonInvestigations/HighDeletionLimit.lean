import ShannonInvestigations.HighDeletion.DuplicationLoss
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of SI-06: High-Deletion Limit and Sharpened Quadratic Remainder for the BDC

Zero-`sorry`, `-DwarningAsError=true` Lean 4.34.1 verification of all four public claims in
`ShannonInvestigations.Statements.HighDeletionLimitStatement`:

- `SI-06a` (`bdc_capacity_limit_verified`): subadditivity of `blockCap`, Fekete convergence
  `blockCap n p / n → bdcCapacity p`, and `0 ≤ bdcCapacity p ≤ p` for all `p ∈ [0, 1]`.
- `SI-06b` (`rahmati_duman_mono_and_kappa_verified`): Rahmati–Duman monotonicity
  `bdcCapacity s / s ≤ bdcCapacity p / p` (`0 < s ≤ p ≤ 1`) and convergence
  `bdcCapacity p / p → highDeletionKappa ∈ [0, 1]` as `p → 0⁺`.
- `SI-06c` (`duplication_loss_verified`): sharpened Zhang–Yang Lemma 12 with `4e²`
  (`I(X; Y) - I(X; Z) ≤ n * s² * log₂(4e² + 2e² / (ns))`).
- `SI-06d` (`high_deletion_quadratic_verified`): sharpened Zhang–Yang Theorem 11 with
  `B = sharpDupConst = log₂(4e²)`, finite-`p` lower bound on `κ`, and sharpened `6p²` bound on
  `(0, 1/2]`.
-/

namespace ShannonInvestigations.HighDeletionLimit

open scoped BigOperators
open Filter Set

/-! ### Part 1: Asymptotic Doubling Inequality `C(2s - s²) ≤ 2 C(s) + B s²` -/

lemma bdcCapacity_doubling_ineq {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    bdcCapacity (2 * s - s ^ 2) ≤ 2 * bdcCapacity s + sharpDupConst * s ^ 2 := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  set p := 2 * s - s ^ 2
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hstep : ∀ n : ℕ, 1 ≤ n →
      blockCap n p / (n : ℝ) ≤
        2 * (blockCap (2 * n) s / ((2 * n : ℕ) : ℝ)) +
          s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcap : blockCap n p ≤
        blockCap (2 * n) s +
          (n : ℝ) * s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)) := by
      refine csSup_le (blockCap_set_nonempty n p) ?_
      rintro r ⟨P, hP, rfl⟩
      have hdup := duplication_loss_proof n hn s hs P hP
      have hle2 := mutualInfo_le_blockCap hs_mem (isDist_doubleDist hP)
      linarith
    have hdiv := div_le_div_of_nonneg_right hcap hn_pos.le
    have hrhs : (blockCap (2 * n) s +
          (n : ℝ) * s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s))) /
          (n : ℝ) =
        2 * (blockCap (2 * n) s / ((2 * n : ℕ) : ℝ)) +
          s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)) := by
      push_cast
      field_simp [hn_pos.ne']
    linarith
  have ht_lhs : Tendsto (fun n : ℕ => blockCap n p / (n : ℝ)) atTop (nhds (bdcCapacity p)) :=
    tendsto_blockCap_div hp_mem
  have ht_2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have ht_cap2 : Tendsto (fun n : ℕ => 2 * (blockCap (2 * n) s / ((2 * n : ℕ) : ℝ)))
      atTop (nhds (2 * bdcCapacity s)) :=
    ((tendsto_blockCap_div hs_mem).comp ht_2n).const_mul 2
  have ht_arg : Tendsto (fun n : ℕ => 4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s))
      atTop (nhds (4 * Real.exp 2)) := by
    have hdenom : Tendsto (fun n : ℕ => (n : ℝ) * s) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hs0
    have hdiv0 : Tendsto (fun n : ℕ => 2 * Real.exp 2 / ((n : ℝ) * s)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hdenom
    simpa only [add_zero] using tendsto_const_nhds.add hdiv0
  have hcont_logb : ContinuousAt (Real.logb 2) (4 * Real.exp 2) := by
    have hpos : (4 * Real.exp 2 : ℝ) ≠ 0 := by positivity
    exact (Real.continuousAt_log hpos).div_const (Real.log 2)
  have ht_log : Tendsto (fun n : ℕ =>
        s ^ 2 * Real.logb 2 (4 * Real.exp 2 + 2 * Real.exp 2 / ((n : ℝ) * s)))
      atTop (nhds (s ^ 2 * sharpDupConst)) :=
    (hcont_logb.tendsto.comp ht_arg).const_mul (s ^ 2)
  have ht_rhs := ht_cap2.add ht_log
  have hlim := le_of_tendsto_of_tendsto ht_lhs ht_rhs (eventually_atTop.mpr ⟨1, hstep⟩)
  linarith

/-! ### Part 2: Elementary Calculus Helpers for `SI-06d` -/

lemma one_sub_exp_neg_ge {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by
  let ψ : ℝ → ℝ := fun t => 1 - Real.exp (-t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt ψ (Real.exp (-t) - 1 + t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hfun : (Real.exp ∘ fun x : ℝ => -x) = fun x => Real.exp (-x) := rfl
      rw [hfun] at hc
      have hmul : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
      rwa [hmul] at hc
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
      have hc := h1.const_sub 1
      have hval : -(-Real.exp (-t)) = Real.exp (-t) := by ring
      rwa [hval] at hc
    have h3 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hsub := (hasDerivAt_id' t).sub (hp.div_const 2)
      have hval : 1 - 2 * t / 2 = 1 - t := by ring
      rwa [hval] at hsub
    have htot := h2.sub h3
    have hval : Real.exp (-t) - (1 - t) = Real.exp (-t) - 1 + t := by ring
    rwa [hval] at htot
  have hmono : MonotoneOn ψ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have hle := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hge : 0 ≤ 1 - Real.exp (-u) - (u - u ^ 2 / 2) := by
    simpa [ψ, h0] using hle
  linarith

lemma neg_log_one_sub_sub_nonneg {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ -Real.log (1 - p) - p := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hp.2)
  linarith

lemma neg_log_one_sub_sub_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -Real.log (1 - p) - p ≤ p ^ 2 / (2 * (1 - p)) := by
  let g : ℝ → ℝ := fun t => t ^ 2 / (2 * (1 - t)) - (-Real.log (1 - t) - t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) p, HasDerivAt g (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2, hp.2]
    have hd_num : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hd_den : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hc := hsub.const_mul 2
      have hval : 2 * (-1 : ℝ) = -2 := by ring
      rwa [hval] at hc
    have hd_frac : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x)))
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t :=
      hd_num.div hd_den (by positivity)
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hcomp := (Real.hasDerivAt_log h1mt.ne').comp t hsub
      have hfun : (Real.log ∘ fun x : ℝ => 1 - x) = fun x => Real.log (1 - x) := rfl
      rw [hfun] at hcomp
      have hval : (1 - t)⁻¹ * (-1) = -1 / (1 - t) := by ring
      rwa [hval] at hcomp
    have hd_rhs : HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x) (1 / (1 - t) - 1) t := by
      have htot := hd_log.neg.sub (hasDerivAt_id' t)
      have hval : -(-1 / (1 - t)) - 1 = 1 / (1 - t) - 1 := by ring
      rwa [hval] at htot
    have htot := hd_frac.sub hd_rhs
    have hval : (2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2 - (1 / (1 - t) - 1) =
        t ^ 2 / (2 * (1 - t) ^ 2) := by
      field_simp [h1mt.ne']
      ring
    rwa [hval] at htot
  have hmono : MonotoneOn g (Set.Icc 0 p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 p) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      positivity
  have hle := hmono ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1.le
  have h0 : g 0 = 0 := by simp [g]
  linarith [show g 0 ≤ g p from hle]

lemma sharpDupConst_nonneg : 0 ≤ sharpDupConst := by
  unfold sharpDupConst
  refine Real.logb_nonneg (by norm_num) ?_
  have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  linarith

lemma sharpDupConst_le_five : sharpDupConst ≤ 5 := by
  unfold sharpDupConst
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hle : 4 * Real.exp 2 ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num; linarith
  have hlog : Real.logb 2 (4 * Real.exp 2) ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  simpa using hlog

/-! ### Part 3: Dyadic Iteration and Proof of `SI-06d` -/

/-- Complete proof of `SI-06d` (Sharpened Zhang–Yang Theorem 11 with `B = log₂(4e²)`). -/
theorem high_deletion_quadratic_proof : HighDeletionQuadraticProp := by
  have hmain : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ bdcCapacity p - highDeletionKappa * p ∧
      bdcCapacity p - highDeletionKappa * p ≤
        (highDeletionKappa + sharpDupConst) * (-Real.log (1 - p) - p) ∧
      (highDeletionKappa + sharpDupConst) * (-Real.log (1 - p) - p) ≤
        (1 + sharpDupConst) * p ^ 2 / (2 * (1 - p)) ∧
      (bdcCapacity p - sharpDupConst * (-Real.log (1 - p) - p)) / (-Real.log (1 - p)) ≤
        highDeletionKappa := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p < 1 := hp.2
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    set lam := -Real.log (1 - p)
    have hlam_pos : 0 < lam := by
      simp only [lam, neg_pos]
      exact Real.log_neg h1mp (by linarith)
    -- Lower bound: 0 ≤ C(p) - κ p
    have hlo : 0 ≤ bdcCapacity p - highDeletionKappa * p := by
      have hk := highDeletionKappa_le_div ⟨hp0, hp1.le⟩
      have hmul := (le_div_iff₀ hp0).mp hk
      linarith
    -- Dyadic sequence p_r = 1 - exp (-lam / 2^r)
    let seq : ℕ → ℝ := fun r => 1 - Real.exp (-lam / (2 : ℝ) ^ r)
    have hseq0 : seq 0 = p := by
      simp only [seq, pow_zero, div_one, lam, neg_neg, Real.exp_log h1mp]
      ring
    have hseq_mem : ∀ r : ℕ, seq r ∈ Set.Ioo (0 : ℝ) 1 := by
      intro r
      have hneg : -lam / (2 : ℝ) ^ r < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam_pos) (by positivity)
      constructor
      · simp only [seq, sub_pos]; exact Real.exp_lt_one_iff.mpr hneg
      · simp only [seq, sub_lt_self_iff]; exact Real.exp_pos _
    have hseq_rec : ∀ r : ℕ, 2 * seq (r + 1) - seq (r + 1) ^ 2 = seq r := by
      intro r
      simp only [seq]
      have hsq : Real.exp (-lam / (2 : ℝ) ^ (r + 1)) ^ 2 = Real.exp (-lam / (2 : ℝ) ^ r) := by
        rw [sq, ← Real.exp_add]
        congr 1
        rw [pow_succ]
        field_simp
        ring
      calc 2 * (1 - Real.exp (-lam / (2 : ℝ) ^ (r + 1))) -
              (1 - Real.exp (-lam / (2 : ℝ) ^ (r + 1))) ^ 2
          = 1 - Real.exp (-lam / (2 : ℝ) ^ (r + 1)) ^ 2 := by ring
        _ = 1 - Real.exp (-lam / (2 : ℝ) ^ r) := by rw [hsq]
    have hiter : ∀ r : ℕ,
        bdcCapacity p ≤ (2 : ℝ) ^ r * bdcCapacity (seq r) +
          sharpDupConst * ((2 : ℝ) ^ r * seq r - p) := by
      intro r
      induction r with
      | zero =>
        simp [hseq0]
      | succ r ih =>
        have hdoub := bdcCapacity_doubling_ineq (hseq_mem (r + 1))
        rw [hseq_rec r] at hdoub
        have hmul := mul_le_mul_of_nonneg_left hdoub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
        have hsq_alg : (2 : ℝ) ^ r * seq (r + 1) ^ 2 =
            (2 : ℝ) ^ (r + 1) * seq (r + 1) - (2 : ℝ) ^ r * seq r := by
          rw [← hseq_rec r, pow_succ (2 : ℝ) r]
          ring
        have hpow : (2 : ℝ) ^ r * (2 * bdcCapacity (seq (r + 1))) =
            (2 : ℝ) ^ (r + 1) * bdcCapacity (seq (r + 1)) := by
          rw [pow_succ (2 : ℝ) r]; ring
        have hmul_rhs : (2 : ℝ) ^ r * (2 * bdcCapacity (seq (r + 1)) + sharpDupConst * seq (r + 1) ^ 2) =
            (2 : ℝ) ^ (r + 1) * bdcCapacity (seq (r + 1)) +
              sharpDupConst * ((2 : ℝ) ^ (r + 1) * seq (r + 1) - (2 : ℝ) ^ r * seq r) := by
          rw [mul_add, hpow, ← hsq_alg]; ring
        linarith
    -- Limits as r → ∞: 2^r * seq r → lam and seq r → 0⁺
    have ht_inv2 : Tendsto (fun r : ℕ => (2 : ℝ)⁻¹ ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht_scaled : Tendsto (fun r : ℕ => (2 : ℝ) ^ r * seq r) atTop (nhds lam) := by
      have hlo_b : ∀ r : ℕ, lam - lam ^ 2 / 2 * (2 : ℝ)⁻¹ ^ r ≤ (2 : ℝ) ^ r * seq r := by
        intro r
        have hu : 0 ≤ lam / (2 : ℝ) ^ r := by positivity
        have hge := one_sub_exp_neg_ge hu
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
        have hlhs : (2 : ℝ) ^ r * (lam / (2 : ℝ) ^ r - (lam / (2 : ℝ) ^ r) ^ 2 / 2) =
            lam - lam ^ 2 / 2 * (2 : ℝ)⁻¹ ^ r := by
          rw [inv_pow]
          field_simp
        have hrhs : (2 : ℝ) ^ r * (1 - Real.exp (-(lam / (2 : ℝ) ^ r))) = (2 : ℝ) ^ r * seq r := by
          simp only [seq, neg_div]
        linarith
      have hhi_b : ∀ r : ℕ, (2 : ℝ) ^ r * seq r ≤ lam := by
        intro r
        have hle := Real.add_one_le_exp (-(lam / (2 : ℝ) ^ r))
        have hle' : -(lam / (2 : ℝ) ^ r) + 1 ≤ Real.exp (-lam / (2 : ℝ) ^ r) := by
          simpa [neg_div] using hle
        have hseq_le : seq r ≤ lam / (2 : ℝ) ^ r := by
          simp only [seq]; linarith
        have hmul := mul_le_mul_of_nonneg_left hseq_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
        have hrhs : (2 : ℝ) ^ r * (lam / (2 : ℝ) ^ r) = lam := by field_simp
        linarith
      have ht_lo : Tendsto (fun r : ℕ => lam - lam ^ 2 / 2 * (2 : ℝ)⁻¹ ^ r) atTop (nhds lam) := by
        simpa only [mul_zero, sub_zero] using
          tendsto_const_nhds.sub (ht_inv2.const_mul (lam ^ 2 / 2))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo tendsto_const_nhds hlo_b hhi_b
    have ht_seq_zero : Tendsto seq atTop (nhds 0) := by
      have hlo0 : ∀ r : ℕ, (0 : ℝ) ≤ seq r := fun r => (hseq_mem r).1.le
      have hhi0 : ∀ r : ℕ, seq r ≤ lam * (2 : ℝ)⁻¹ ^ r := by
        intro r
        have hle := Real.add_one_le_exp (-(lam / (2 : ℝ) ^ r))
        have hle' : -(lam / (2 : ℝ) ^ r) + 1 ≤ Real.exp (-lam / (2 : ℝ) ^ r) := by
          simpa [neg_div] using hle
        have h1 : seq r ≤ lam / (2 : ℝ) ^ r := by simp only [seq]; linarith
        rw [inv_pow, ← div_eq_mul_inv]
        exact h1
      have ht_hi : Tendsto (fun r : ℕ => lam * (2 : ℝ)⁻¹ ^ r) atTop (nhds 0) := by
        simpa only [mul_zero] using ht_inv2.const_mul lam
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_hi hlo0 hhi0
    have ht_seq_gt : Tendsto seq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_seq_zero, Eventually.of_forall fun r => (hseq_mem r).1⟩
    have ht_ratio : Tendsto (fun r : ℕ => bdcCapacity (seq r) / seq r)
        atTop (nhds highDeletionKappa) :=
      tendsto_bdcCapacity_div_kappa.comp ht_seq_gt
    have ht_rhs : Tendsto (fun r : ℕ =>
          (2 : ℝ) ^ r * bdcCapacity (seq r) + sharpDupConst * ((2 : ℝ) ^ r * seq r - p))
        atTop (nhds (lam * highDeletionKappa + sharpDupConst * (lam - p))) := by
      have hrew : (fun r : ℕ => (2 : ℝ) ^ r * bdcCapacity (seq r)) =
          fun r : ℕ => ((2 : ℝ) ^ r * seq r) * (bdcCapacity (seq r) / seq r) := by
        funext r
        have hpos : seq r ≠ 0 := (hseq_mem r).1.ne'
        field_simp [hpos]
      have ht_left : Tendsto (fun r : ℕ => (2 : ℝ) ^ r * bdcCapacity (seq r))
          atTop (nhds (lam * highDeletionKappa)) := by
        rw [hrew]
        exact ht_scaled.mul ht_ratio
      exact ht_left.add ((ht_scaled.sub tendsto_const_nhds).const_mul sharpDupConst)
    have hcap_le : bdcCapacity p ≤ lam * highDeletionKappa + sharpDupConst * (lam - p) :=
      ge_of_tendsto ht_rhs (Eventually.of_forall hiter)
    have hquad1 : bdcCapacity p - highDeletionKappa * p ≤
        (highDeletionKappa + sharpDupConst) * (lam - p) := by
      linarith
    have hquad2 : (highDeletionKappa + sharpDupConst) * (lam - p) ≤
        (1 + sharpDupConst) * p ^ 2 / (2 * (1 - p)) := by
      have hlam_ge : 0 ≤ lam - p := neg_log_one_sub_sub_nonneg hp
      have hlam_le : lam - p ≤ p ^ 2 / (2 * (1 - p)) := neg_log_one_sub_sub_le hp
      have hcoeff_le : highDeletionKappa + sharpDupConst ≤ 1 + sharpDupConst := by
        linarith [highDeletionKappa_le_one]
      have hcoeff_nonneg : 0 ≤ 1 + sharpDupConst := by linarith [sharpDupConst_nonneg]
      calc (highDeletionKappa + sharpDupConst) * (lam - p)
          ≤ (1 + sharpDupConst) * (lam - p) := mul_le_mul_of_nonneg_right hcoeff_le hlam_ge
        _ ≤ (1 + sharpDupConst) * (p ^ 2 / (2 * (1 - p))) :=
            mul_le_mul_of_nonneg_left hlam_le hcoeff_nonneg
        _ = (1 + sharpDupConst) * p ^ 2 / (2 * (1 - p)) := by ring
    have hcor : (bdcCapacity p - sharpDupConst * (lam - p)) / lam ≤ highDeletionKappa := by
      rw [div_le_iff₀ hlam_pos]
      linarith
    exact ⟨hlo, hquad1, hquad2, hcor⟩
  refine ⟨hmain, fun p hp => ?_⟩
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  rcases hmain p hp_ioo with ⟨_, h1, h2, _⟩
  have h21mp : (1 : ℝ) ≤ 2 * (1 - p) := by linarith [hp.2]
  have hB : 1 + sharpDupConst ≤ 6 := by linarith [sharpDupConst_le_five]
  have hB_nonneg : 0 ≤ 1 + sharpDupConst := by linarith [sharpDupConst_nonneg]
  have h3 : (1 + sharpDupConst) * p ^ 2 / (2 * (1 - p)) ≤ (1 + sharpDupConst) * p ^ 2 :=
    div_le_self (mul_nonneg hB_nonneg (sq_nonneg p)) h21mp
  have h4 : (1 + sharpDupConst) * p ^ 2 ≤ 6 * p ^ 2 :=
    mul_le_mul_of_nonneg_right hB (sq_nonneg p)
  linarith

/-! ### Verified Public Theorems (`SI-06a`–`SI-06d`) -/

/-- Verified public theorem `SI-06a`. -/
theorem bdc_capacity_limit_verified : BdcCapacityLimitProp :=
  bdc_capacity_limit_proof

/-- Verified public theorem `SI-06b`. -/
theorem rahmati_duman_mono_and_kappa_verified : RahmatiDumanMonoAndKappaProp :=
  rahmati_duman_mono_and_kappa_proof

/-- Verified public theorem `SI-06c`. -/
theorem duplication_loss_verified : DuplicationLossProp :=
  duplication_loss_proof

/-- Verified public theorem `SI-06d`. -/
theorem high_deletion_quadratic_verified : HighDeletionQuadraticProp :=
  high_deletion_quadratic_proof

end ShannonInvestigations.HighDeletionLimit
