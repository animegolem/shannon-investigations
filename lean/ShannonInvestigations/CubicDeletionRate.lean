import ShannonInvestigations.Statements.CubicDeletionRateStatement
import ShannonInvestigations.CubicDeletion.ChannelRate
import ShannonInvestigations.CubicDeletion.Chi2Collision
import ShannonInvestigations.CubicDeletion.Eigenfunction
import ShannonInvestigations.CubicDeletion.CollisionRemainder
import ShannonInvestigations.CubicDeletion.SubQuarterEngine
import ShannonInvestigations.CubicDeletion.MatchedFilterDV
import ShannonInvestigations.CubicDeletion.LowerBoundEngine

/-!
# Cubic Deletion-Channel Rates for I.I.D. Inputs (`SI-07`)

Top-level verification module bundling all four public claims of `SI-07`:
- `SI-07a` (`iidDelRate_and_sun_upper_verified : IidDelRateAndSunUpperProp`):
  subadditivity & Fekete convergence of `iidDelRate`, exact finite-horizon `χ²` collision identity,
  quenched-mask Jensen inequality, repaired Theorem C eigenfunction, variational recovery
  `R_JP < R_coll`, and the end-to-end Sun Theorem 2(b) rate upper bound.
- `SI-07b` (`discrete_sub_quarter_engine_verified : DiscreteSubQuarterEngineProp`):
  pure-discrete `ℓ²(ℤ)` sub-`1/4` analytic engine (Theorem D, Lemmas 1.1–1.5, Theorem E).
- `SI-07c` (`end_to_end_sub_quarter_rate_verified : EndToEndSubQuarterRateProp`):
  end-to-end strictly sub-`1/4` upper bound directly on the actual i.i.d. binary deletion channel:
  `∀ a ∈ (0, 1/500], ∀ p ∈ [0, 1], iidDelRate a (bernDist p) idChannel ≤ (249/1000) * a^3 < (1/4) * a^3`.
- `SI-07d` (`end_to_end_cubic_lower_verified : EndToEndCubicLowerProp`):
  Matched-Filter Donsker–Varadhan engine, dithered-grid bounds, discrete `θ₃` Gibbs bound, and
  end-to-end all-`a` cubic lower bound `iidDelRate a PX W ≥ (γ / Kf)^4 * a^3 / 800`
  (including `iidDelRate a (bernDist (1/2)) idChannel ≥ a^3 / 800` for all `a ∈ (0, 1)`).
-/

namespace ShannonInvestigations.CubicDeletionRate

open scoped BigOperators
open Filter Set

/-! ### Part 1: Elementary Limit & Positivity Helpers -/

private lemma isProb_bernDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProb (bernDist p) := by
  refine ⟨fun b => by cases b <;> simp [bernDist] <;> linarith, ?_⟩
  simp [bernDist]

private lemma isStoch_idChannel {α : Type*} [Fintype α] [DecidableEq α] :
    IsStoch (idChannel (α := α)) := by
  intro x
  refine ⟨fun y => by simp only [idChannel]; split_ifs <;> norm_num, ?_⟩
  simp [idChannel]

private lemma chi2MI_bernDist_id_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    chi2MI (bernDist p) (idChannel (α := Bool)) ≤ 1 := by
  rw [chi2MI_id_eq_support_card_sub_one (bernDist p) (isProb_bernDist hp0 hp1)]
  have hcard : (Finset.univ.filter (fun x : Bool => bernDist p x ≠ 0)).card ≤ 2 := by
    calc (Finset.univ.filter (fun x : Bool => bernDist p x ≠ 0)).card
        ≤ (Finset.univ : Finset Bool).card := Finset.card_filter_le _ _
      _ = 2 := by decide
  have hcard_r : ((Finset.univ.filter (fun x : Bool => bernDist p x ≠ 0)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  linarith

private lemma truncMaskUnnorm_eq_ite_geomGapProd {M m : ℕ} {a : ℝ} (t : Fin m → Fin M) :
    truncMaskUnnorm M m a t = if StrictMono t then geomGapProd a t else 0 := by
  classical
  unfold truncMaskUnnorm geomGapProd
  split_ifs with h
  · refine Finset.prod_congr rfl fun j _ => ?_
    rfl
  · rfl

private lemma geomGapProd_pos {M m : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin m → Fin M) : 0 < geomGapProd a t := by
  unfold geomGapProd
  exact Finset.prod_pos fun j _ => mul_pos ha0 (pow_pos (by linarith) _)

private lemma blockMixGapProd_pos {M K b : ℕ} {a θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hrp : (1 - a) * Real.exp θ < 1)
    (t : Fin (b * K) → Fin M) : 0 < blockMixGapProd a θ K b t := by
  have hρ_pos : 0 < 1 - a := by linarith
  have hρp_pos : 0 < (1 - a) * Real.exp θ := mul_pos hρ_pos (Real.exp_pos θ)
  have hap_pos : 0 < 1 - (1 - a) * Real.exp θ := by linarith
  have hρm_pos : 0 < (1 - a) * Real.exp (-θ) := mul_pos hρ_pos (Real.exp_pos (-θ))
  have hexp_neg_lt : Real.exp (-θ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have ham_pos : 0 < 1 - (1 - a) * Real.exp (-θ) := by
    have : (1 - a) * Real.exp (-θ) < 1 - a := by nlinarith
    linarith
  unfold blockMixGapProd
  refine Finset.prod_pos fun s _ => ?_
  have h1 : 0 < (1 / 2 : ℝ) * ∏ r : Fin K,
      (1 - (1 - a) * Real.exp θ) * ((1 - a) * Real.exp θ) ^
        gapTuple t ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩ :=
    mul_pos (by norm_num) (Finset.prod_pos fun r _ => mul_pos hap_pos (pow_pos hρp_pos _))
  have h2 : 0 < (1 / 2 : ℝ) * ∏ r : Fin K,
      (1 - (1 - a) * Real.exp (-θ)) * ((1 - a) * Real.exp (-θ)) ^
        gapTuple t ⟨s.1 * K + r.1, by nlinarith [s.2, r.2]⟩ :=
    mul_pos (by norm_num) (Finset.prod_pos fun r _ => mul_pos ham_pos (pow_pos hρm_pos _))
  linarith

private lemma neg_mul_log_le_one {z : ℝ} (hz0 : 0 < z) : -z * Real.log z ≤ 1 := by
  have h1 : Real.log (z⁻¹) ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz0)
  rw [Real.log_inv] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hz0.le
  rw [mul_sub, mul_inv_cancel₀ hz0.ne', mul_one] at h2
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
  linarith

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using h1.const_mul c

private lemma tendsto_log_div_self_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ => Real.log (f n) / f n) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (f n)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hf ⊢
    intro M
    obtain ⟨N, hN⟩ := hf (max M 0 ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : max M 0 ≤ Real.sqrt (f n) := by
      rw [← Real.sqrt_sq (le_max_right M 0)]
      exact Real.sqrt_le_sqrt (hN n hn)
    exact le_trans (le_max_left M 0) h1
  have hhi : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (f n)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [hf.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    exact div_nonneg (Real.log_nonneg hn) (by linarith)
  · filter_upwards [hf.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    have hpos : 0 < f n := by linarith
    have hlog := log_le_two_mul_sqrt hpos
    have hdiv : Real.log (f n) / f n ≤ 2 * Real.sqrt (f n) / f n :=
      div_le_div_of_nonneg_right hlog hpos.le
    have hsimp : 2 * Real.sqrt (f n) / f n = 2 / Real.sqrt (f n) := by
      have hs : 0 < Real.sqrt (f n) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (f n) * Real.sqrt (f n) = f n := Real.mul_self_sqrt hpos.le
      field_simp [hs.ne', hpos.ne']
      linarith
    linarith

/-! ### Part 2: End-to-End Pure-Discrete Sub-`1/4` Rate Bound (`SI-07c`) -/

/-- Finite-`b` KL-to-blockMix bound for binary `Bern(p)` inputs on a truncated horizon `M`. -/
private lemma truncMask_KL_le_blockMix_bound
    {a p θ : ℝ} {K b M : ℕ}
    (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ0 : 0 < θ) (hrp : (1 - a) * Real.exp θ < 1)
    (hrp_e : (2 * ((1 - a) * Real.exp (θ / 2)) /
      (1 + ((1 - a) * Real.exp (θ / 2)) ^ 2)) * Real.exp (θ / 2) < 1)
    (hK1 : 1 ≤ K) (hb1 : 1 ≤ b) (hmM : b * K ≤ M)
    {klCap : ℝ}
    (hKL_cap :
      (∑ tstar : Fin (b * K) → Fin M, if StrictMono tstar then
        geomGapProd a tstar * Real.log (geomGapProd a tstar / blockMixGapProd a θ K b tstar)
      else 0) ≤ klCap) :
    truncMaskMass M (b * K) a *
      KL_nats (jointLaw (bernDist p) (idChannel (α := Bool)) (truncMaskCond M (b * K) a))
        (prodLaw (bernDist p) (idChannel (α := Bool))) ≤
    klCap + Real.log (b : ℝ) + (K : ℝ) * Real.log 2 +
      (b : ℝ) * Real.log (pureDiscreteOpBound a θ K) + 2 := by
  classical
  set m : ℕ := b * K
  set Z : ℝ := truncMaskMass M m a
  have hPX : IsProb (bernDist p) := isProb_bernDist hp0 hp1
  have hW : IsStoch (idChannel (α := Bool)) := isStoch_idChannel
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hZ_pos : 0 < Z := truncMaskMass_pos hmM ha0 ha1
  have hZ_le1 : Z ≤ 1 := truncMaskMass_le_one ha_Icc
  have hI2_le : 1 + chi2MI (bernDist p) (idChannel (α := Bool)) ≤ 2 := by
    linarith [chi2MI_bernDist_id_le_one hp0 hp1]
  have hI2_nn : 0 ≤ 1 + chi2MI (bernDist p) (idChannel (α := Bool)) := by
    linarith [chi2MI_nonneg (bernDist p) (idChannel (α := Bool)) hPX hW]
  have hU_ge1 : 1 ≤ pureDiscreteOpBound a θ K :=
    pureDiscreteOpBound_ge_one ha0 ha1 hθ0 hrp hrp_e
  have hU_pos : 0 < pureDiscreteOpBound a θ K := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPmask_prob : IsProb (truncMaskCond M m a) := isProb_truncMaskCond hmM ha0 ha1
  have hPmask_mono : ∀ t : Fin m → Fin M, truncMaskCond M m a t ≠ 0 → StrictMono t :=
    fun t ht => strictMono_of_truncMaskCond_ne_zero ht
  have hQJ := quenched_mask_jensen (bernDist p) (idChannel (α := Bool)) hPX hW
    (truncMaskCond M m a) hPmask_prob hPmask_mono
  let Wbin : (Fin m → Fin M) → ℝ := fun tstar =>
    ∑ t : Fin m → Fin M, if StrictMono t then
      geomGapProd a t * (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card
    else 0
  have hWbin_pos : ∀ tstar : Fin m → Fin M, StrictMono tstar → 0 < Wbin tstar := by
    intro tstar htstar
    have hterm_pos : 0 < (if StrictMono tstar then
        geomGapProd a tstar *
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => tstar j = tstar j)).card else 0) := by
      simp only [htstar, ↓reduceIte]
      exact mul_pos (geomGapProd_pos ha0 ha1 tstar) (pow_pos (by norm_num) _)
    have hle := Finset.single_le_sum
      (f := fun t : Fin m → Fin M => if StrictMono t then
        geomGapProd a t *
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card else 0)
      (fun t _ => by
        split_ifs
        · exact mul_nonneg (geomGapProd_pos ha0 ha1 t).le (pow_nonneg (by norm_num) _)
        · exact le_rfl)
      (Finset.mem_univ tstar)
    linarith only [hterm_pos, hle]
  -- Step 1: `Z * KL ≤ ∑ P0 * log Wbin - Z * log Z`
  have hZ_KL_le : Z * KL_nats (jointLaw (bernDist p) (idChannel (α := Bool)) (truncMaskCond M m a))
        (prodLaw (bernDist p) (idChannel (α := Bool))) ≤
      (∑ tstar : Fin m → Fin M, if StrictMono tstar then
        geomGapProd a tstar * Real.log (Wbin tstar) else 0) - Z * Real.log Z := by
    have h1 := mul_le_mul_of_nonneg_left hQJ hZ_pos.le
    have h2 : Z * ∑ tstar : Fin m → Fin M, truncMaskCond M m a tstar *
          Real.log (∑ t : Fin m → Fin M, truncMaskCond M m a t *
            (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
              (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) ≤
        ∑ tstar : Fin m → Fin M, if StrictMono tstar then
          geomGapProd a tstar * Real.log (Wbin tstar / Z) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun tstar _ => ?_
      change Z * (truncMaskUnnorm M m a tstar / Z *
          Real.log (∑ t : Fin m → Fin M, (truncMaskUnnorm M m a t / Z) *
            (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
              (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card)) ≤ _
      rw [truncMaskUnnorm_eq_ite_geomGapProd]
      split_ifs with htstar
      · have hZmul : Z * (geomGapProd a tstar / Z *
            Real.log (∑ t : Fin m → Fin M, (truncMaskUnnorm M m a t / Z) *
              (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
                (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card)) =
            geomGapProd a tstar *
              Real.log (∑ t : Fin m → Fin M, (truncMaskUnnorm M m a t / Z) *
                (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
                  (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) := by
          field_simp [hZ_pos.ne']
        rw [hZmul]
        refine mul_le_mul_of_nonneg_left ?_ (geomGapProd_pos ha0 ha1 tstar).le
        have hinner_pos : 0 < ∑ t : Fin m → Fin M, (truncMaskUnnorm M m a t / Z) *
            (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
              (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card := by
          have ht0 : 0 < (truncMaskUnnorm M m a tstar / Z) *
              (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
                (Finset.univ.filter (fun j : Fin m => tstar j = tstar j)).card := by
            rw [truncMaskUnnorm_eq_ite_geomGapProd]
            simp only [htstar, ↓reduceIte]
            refine mul_pos (div_pos (geomGapProd_pos ha0 ha1 tstar) hZ_pos) ?_
            exact pow_pos (by linarith [chi2MI_nonneg (bernDist p) (idChannel (α := Bool)) hPX hW]) _
          have hle := Finset.single_le_sum
            (f := fun t : Fin m → Fin M => (truncMaskUnnorm M m a t / Z) *
              (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
                (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card)
            (fun t _ => mul_nonneg (div_nonneg (truncMaskUnnorm_nonneg ha_Icc t) hZ_pos.le)
              (pow_nonneg hI2_nn _))
            (Finset.mem_univ tstar)
          linarith only [ht0, hle]
        have hinner_le : (∑ t : Fin m → Fin M, (truncMaskUnnorm M m a t / Z) *
            (1 + chi2MI (bernDist p) (idChannel (α := Bool))) ^
              (Finset.univ.filter (fun j : Fin m => t j = tstar j)).card) ≤ Wbin tstar / Z := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun t _ => ?_
          rw [truncMaskUnnorm_eq_ite_geomGapProd]
          split_ifs with ht
          · rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI2_nn hI2_le _)
                (geomGapProd_pos ha0 ha1 t).le) hZ_pos.le
          · simp
        exact Real.log_le_log hinner_pos hinner_le
      · simp
    have h3 : (∑ tstar : Fin m → Fin M, if StrictMono tstar then
          geomGapProd a tstar * Real.log (Wbin tstar / Z) else 0) =
        (∑ tstar : Fin m → Fin M, if StrictMono tstar then
          geomGapProd a tstar * Real.log (Wbin tstar) else 0) - Z * Real.log Z := by
      have hsplit : ∀ tstar : Fin m → Fin M,
          (if StrictMono tstar then geomGapProd a tstar * Real.log (Wbin tstar / Z) else 0) =
          (if StrictMono tstar then geomGapProd a tstar * Real.log (Wbin tstar) else 0) -
            truncMaskUnnorm M m a tstar * Real.log Z := by
        intro tstar
        rw [truncMaskUnnorm_eq_ite_geomGapProd]
        split_ifs with htstar
        · rw [Real.log_div (hWbin_pos tstar htstar).ne' hZ_pos.ne']; ring
        · ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_truncMaskUnnorm]
      rfl
    linarith only [h1, h2, h3]
  -- Step 2: Radon-Nikodym split with `Q := blockMixGapProd a θ K b`
  let Q : (Fin m → Fin M) → ℝ := blockMixGapProd a θ K b
  have hQ_pos : ∀ tstar, 0 < Q tstar := blockMixGapProd_pos ha0 ha1 hθ0 hrp
  have hRN_split :
      (∑ tstar : Fin m → Fin M, if StrictMono tstar then
        geomGapProd a tstar * Real.log (Wbin tstar) else 0) =
      (∑ tstar : Fin m → Fin M, if StrictMono tstar then
        geomGapProd a tstar * Real.log (geomGapProd a tstar / Q tstar) else 0) +
      Z * (∑ tstar : Fin m → Fin M,
        if truncMaskCond M m a tstar = 0 then 0
        else truncMaskCond M m a tstar *
          Real.log (Q tstar * Wbin tstar / geomGapProd a tstar)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun tstar _ => ?_
    by_cases htstar : StrictMono tstar
    · have hpg : 0 < geomGapProd a tstar := geomGapProd_pos ha0 ha1 tstar
      have hq : 0 < Q tstar := hQ_pos tstar
      have hw : 0 < Wbin tstar := hWbin_pos tstar htstar
      have hcond_eq : truncMaskCond M m a tstar = geomGapProd a tstar / Z := by
        change truncMaskUnnorm M m a tstar / Z = geomGapProd a tstar / Z
        rw [truncMaskUnnorm_eq_ite_geomGapProd]
        simp only [htstar, ↓reduceIte]
      have hcond_ne : truncMaskCond M m a tstar ≠ 0 := by
        rw [hcond_eq]; exact (div_pos hpg hZ_pos).ne'
      simp only [htstar, ↓reduceIte, hcond_ne]
      rw [hcond_eq]
      have hlog : Real.log (Wbin tstar) =
          Real.log (geomGapProd a tstar / Q tstar) +
            Real.log (Q tstar * Wbin tstar / geomGapProd a tstar) := by
        rw [← Real.log_mul (div_pos hpg hq).ne' (div_pos (mul_pos hq hw) hpg).ne']
        congr 1; field_simp [hpg.ne', hq.ne']
      rw [hlog]
      field_simp [hZ_pos.ne']
    · have hcond_zero : truncMaskCond M m a tstar = 0 := by
        change truncMaskUnnorm M m a tstar / Z = 0
        rw [truncMaskUnnorm_eq_ite_geomGapProd]
        simp only [htstar, ↓reduceIte, zero_div]
      simp only [htstar, ↓reduceIte, hcond_zero, mul_zero, add_zero]
  -- Step 3: Jensen + `trunc_collision_sum_le_blockMix_iter`
  have hJensen_Q :
      (∑ tstar : Fin m → Fin M,
        if truncMaskCond M m a tstar = 0 then 0
        else truncMaskCond M m a tstar *
          Real.log (Q tstar * Wbin tstar / geomGapProd a tstar)) ≤
      Real.log (∑ tstar : Fin m → Fin M,
        truncMaskCond M m a tstar * (Q tstar * Wbin tstar / geomGapProd a tstar)) := by
    refine sum_mul_log_le_log_sum hPmask_prob ?_
    intro tstar htstar_ne
    have htstar : StrictMono tstar := hPmask_mono tstar htstar_ne
    exact div_pos (mul_pos (hQ_pos tstar) (hWbin_pos tstar htstar))
      (geomGapProd_pos ha0 ha1 tstar)
  have hQsum_eq :
      (∑ tstar : Fin m → Fin M,
        truncMaskCond M m a tstar * (Q tstar * Wbin tstar / geomGapProd a tstar)) =
      (∑ tstar : Fin m → Fin M, if StrictMono tstar then Q tstar * Wbin tstar else 0) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun tstar _ => ?_
    change (truncMaskUnnorm M m a tstar / Z) * (Q tstar * Wbin tstar / geomGapProd a tstar) = _
    rw [truncMaskUnnorm_eq_ite_geomGapProd]
    split_ifs with htstar
    · have hpg := (geomGapProd_pos ha0 ha1 tstar).ne'
      field_simp [hpg, hZ_pos.ne']
    · simp
  have hQsum_pos : 0 < ∑ tstar : Fin m → Fin M, if StrictMono tstar then Q tstar * Wbin tstar else 0 := by
    let t0 : Fin m → Fin M := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hmM⟩
    have ht0 : StrictMono t0 := fun i j hij => hij
    have hterm : 0 < (if StrictMono t0 then Q t0 * Wbin t0 else 0) := by
      simp only [ht0, ↓reduceIte]
      exact mul_pos (hQ_pos t0) (hWbin_pos t0 ht0)
    have hle := Finset.single_le_sum
      (f := fun tstar : Fin m → Fin M => if StrictMono tstar then Q tstar * Wbin tstar else 0)
      (fun tstar _ => by
        split_ifs with ht
        · exact mul_nonneg (hQ_pos tstar).le (hWbin_pos tstar ht).le
        · exact le_rfl)
      (Finset.mem_univ t0)
    linarith only [hterm, hle]
  have hQsum_le := trunc_collision_sum_le_blockMix_iter a θ K b M hK1 hb1 hmM ha0 ha1 hθ0 hrp hrp_e
  have hLog_Q_le :
      Z * (∑ tstar : Fin m → Fin M,
        if truncMaskCond M m a tstar = 0 then 0
        else truncMaskCond M m a tstar *
          Real.log (Q tstar * Wbin tstar / geomGapProd a tstar)) ≤
      Real.log (b : ℝ) + (K : ℝ) * Real.log 2 +
        (b : ℝ) * Real.log (pureDiscreteOpBound a θ K) + 1 := by
    have hstep1 : Z * Real.log ((∑ tstar : Fin m → Fin M,
          if StrictMono tstar then Q tstar * Wbin tstar else 0) / Z) ≤
        Z * Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) -
          Z * Real.log Z := by
      rw [Real.log_div hQsum_pos.ne' hZ_pos.ne', mul_sub]
      have hlog_le : Real.log (∑ tstar : Fin m → Fin M,
            if StrictMono tstar then Q tstar * Wbin tstar else 0) ≤
          Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) :=
        Real.log_le_log hQsum_pos hQsum_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hZ_pos.le
      linarith only [hmul]
    have hRHS_ge1 : (1 : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b := by
      have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hUb : (1 : ℝ) ≤ (pureDiscreteOpBound a θ K) ^ b := one_le_pow₀ hU_ge1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1r h2K) hUb
    have hlog_nn : 0 ≤ Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) :=
      Real.log_nonneg hRHS_ge1
    have hZmul_le : Z * Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) ≤
        Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) := by
      nlinarith only [hZ_le1, hlog_nn]
    have hlog_expand : Real.log ((b : ℝ) * (2 : ℝ) ^ K * (pureDiscreteOpBound a θ K) ^ b) =
        Real.log (b : ℝ) + (K : ℝ) * Real.log 2 +
          (b : ℝ) * Real.log (pureDiscreteOpBound a θ K) := by
      rw [Real.log_mul (mul_pos hb_pos (pow_pos (by norm_num) K)).ne'
            (pow_pos hU_pos b).ne',
          Real.log_mul hb_pos.ne' (pow_pos (by norm_num) K).ne',
          Real.log_pow, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left hJensen_Q hZ_pos.le
    rw [hQsum_eq] at h1
    have hneg := neg_mul_log_le_one hZ_pos
    linarith only [h1, hstep1, hZmul_le, hlog_expand, hneg]
  have hnegZ := neg_mul_log_le_one hZ_pos
  change (∑ tstar : Fin m → Fin M, if StrictMono tstar then
      geomGapProd a tstar * Real.log (geomGapProd a tstar / Q tstar) else 0) ≤ klCap at hKL_cap
  linarith only [hZ_KL_le, hRN_split, hKL_cap, hLog_Q_le, hnegZ]

/-- For fixed `a ∈ (0, 1/500]`, `p ∈ [0, 1]`, and any `ε ∈ (0, 1/2)`, the asymptotic binary
deletion-channel rate obeys the `(1 - ε)`-inflated pure-discrete block-mixture bound. -/
private lemma iidDelRate_bern_le_eps {a p ε : ℝ}
    (ha0 : 0 < a) (ha_small : a ≤ 1 / 500)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
    let θ : ℝ := (3 / 20 : ℝ) * a ^ 2
    iidDelRate a (bernDist p) (idChannel (α := Bool)) ≤
      (a / ((1 - ε) * (K : ℝ))) *
        (Real.log (pureDiscreteOpBound a θ K) + pureDiscreteKLBound a θ K + ε) := by
  intro K θ
  have hparams := small_a_params_valid ha0 ha_small
  rcases hparams with ⟨ha1, hθ0, hrp, hrp_e, hK1, _, _⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPX : IsProb (bernDist p) := isProb_bernDist hp0 hp1
  have hW : IsStoch (idChannel (α := Bool)) := isStoch_idChannel
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  obtain ⟨M₀, hM₀⟩ := trunc_blockMix_KL_le_pureDiscrete a ε ha0 ha_small hε0
  let NSeq : ℕ → ℕ := fun b => Nat.floor ((1 - ε) * ((b * K : ℕ) : ℝ) / a)
  let MSeq : ℕ → ℕ := fun b => Nat.ceil (2 * ((b * K : ℕ) : ℝ) / a)
  let C_blk : ℝ := Real.log (pureDiscreteOpBound a θ K) + pureDiscreteKLBound a θ K + ε
  let rhsSeq : ℕ → ℝ := fun b =>
    ((b : ℝ) / (NSeq b : ℝ)) * C_blk +
    (Real.log (b : ℝ) / (NSeq b : ℝ)) +
    (((K : ℝ) * Real.log 2 + 3 + Real.log 2) / (NSeq b : ℝ)) +
    (Real.log ((NSeq b + 1 : ℕ) : ℝ) / (NSeq b : ℝ)) +
    ((1 - a) / (ε ^ 2 * ((b * K : ℕ) : ℝ)) +
      (2 * ((b * K : ℕ) : ℝ) + a) * (1 - a) / (((b * K : ℕ) : ℝ) ^ 2)) *
      Real.log 2
  have hB_bound : ∀ᶠ b : ℕ in atTop,
      iidDelRate a (bernDist p) (idChannel (α := Bool)) ≤ rhsSeq b := by
    let B₀ : ℕ := max 1 (max M₀ (Nat.ceil (2 * a / ((1 - ε) * (K : ℝ))) + 2))
    filter_upwards [eventually_ge_atTop B₀] with b hb_ge
    have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
    have hb_M0 : M₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb_ge
    set m : ℕ := b * K
    set N : ℕ := NSeq b
    set M : ℕ := MSeq b
    have hm_pos_nat : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hm_cast : (m : ℝ) = (b : ℝ) * (K : ℝ) := by simp [m]
    have hN_ge_two : (2 : ℝ) ≤ (1 - ε) * (m : ℝ) / a := by
      have h1 : (Nat.ceil (2 * a / ((1 - ε) * (K : ℝ))) : ℝ) ≤ (b : ℝ) := by
        have : Nat.ceil (2 * a / ((1 - ε) * (K : ℝ))) ≤ b := by
          have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb_ge
          omega
        exact_mod_cast this
      have h2 : 2 * a / ((1 - ε) * (K : ℝ)) ≤ (b : ℝ) := le_trans (Nat.le_ceil _) h1
      have hden_pos : 0 < (1 - ε) * (K : ℝ) := mul_pos (by linarith) hK_pos
      have h3 : 2 * a ≤ (b : ℝ) * ((1 - ε) * (K : ℝ)) := (div_le_iff₀ hden_pos).mp h2
      rw [le_div_iff₀ ha0, hm_cast]; linarith only [h3]
    have hN1 : 1 ≤ N := Nat.le_floor (by linarith only [hN_ge_two])
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_le_real : (N : ℝ) ≤ (1 - ε) * (m : ℝ) / a :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hm_pos.le) ha0.le)
    have hM_ge_real : 2 * (m : ℝ) / a ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt_real : (M : ℝ) < 2 * (m : ℝ) / a + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hm_pos.le) ha0.le)
    have hNM : N ≤ M := by
      have : (N : ℝ) ≤ (M : ℝ) := by
        have h1 : (1 - ε) * (m : ℝ) / a ≤ 2 * (m : ℝ) / a :=
          div_le_div_of_nonneg_right (by nlinarith only [hε0, hm_pos]) ha0.le
        linarith only [hN_le_real, h1, hM_ge_real]
      exact_mod_cast this
    have hmM : m ≤ M := by
      have : (m : ℝ) ≤ (M : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * (m : ℝ) / a := by
          rw [le_div_iff₀ ha0]; nlinarith only [ha1, hm_pos]
        linarith only [h1, hM_ge_real]
      exact_mod_cast this
    have hM_ge_max : max M₀ m ≤ M :=
      max_le (le_trans hb_M0 (le_trans (Nat.le_mul_of_pos_right b (by omega)) hmM)) hmM
    have hrate_le := iidDelRate_le_div hPX hW ha_Icc hN1
    have hcoup := iidDelMutualInfoNats_le_truncMask_KL hNM hmM ha0 ha1 hPX hW
    have hKL_bound := truncMask_KL_le_blockMix_bound ha0 ha1 hp0 hp1 hθ0 hrp hrp_e hK1 hb1 hmM
      (hM₀ b M hb1 hM_ge_max)
    have hNa_lt_m : (N : ℝ) * a < (m : ℝ) := by
      have h1 : (N : ℝ) * a ≤ (1 - ε) * (m : ℝ) := (le_div_iff₀ ha0).mp hN_le_real
      nlinarith only [h1, hε0, hm_pos]
    have hm_lt_Ma : (m : ℝ) < (M : ℝ) * a := by
      have h1 : 2 * (m : ℝ) ≤ (M : ℝ) * a := (div_le_iff₀ ha0).mp hM_ge_real
      linarith only [h1, hm_pos]
    have hprobGt_le : probMaskCountGt N m a ≤ (1 - a) / (ε ^ 2 * (m : ℝ)) := by
      have hch := probMaskCountGt_le_chebyshev ha_Icc hNa_lt_m
      have hgap : ε * (m : ℝ) ≤ (m : ℝ) - (N : ℝ) * a := by
        have h1 : (N : ℝ) * a ≤ (1 - ε) * (m : ℝ) := (le_div_iff₀ ha0).mp hN_le_real
        nlinarith only [h1]
      have hgap_pos : 0 < ε * (m : ℝ) := mul_pos hε0 hm_pos
      have hsq : (ε * (m : ℝ)) ^ 2 ≤ ((m : ℝ) - (N : ℝ) * a) ^ 2 :=
        pow_le_pow_left₀ hgap_pos.le hgap 2
      calc probMaskCountGt N m a
          ≤ (N : ℝ) * a * (1 - a) / ((m : ℝ) - (N : ℝ) * a) ^ 2 := hch
        _ ≤ (m : ℝ) * (1 - a) / ((m : ℝ) - (N : ℝ) * a) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNa_lt_m.le (by linarith))
              (sq_nonneg _)
        _ ≤ (m : ℝ) * (1 - a) / (ε * (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (by linarith))
              (sq_pos_of_pos hgap_pos) hsq
        _ = (1 - a) / (ε ^ 2 * (m : ℝ)) := by field_simp [hε0.ne', hm_pos.ne']
    have hprobLt_le : probMaskCountLt M m a ≤ (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2) := by
      have hch := probMaskCountLt_le_chebyshev ha_Icc hm_lt_Ma
      have hgap : (m : ℝ) ≤ (M : ℝ) * a - (m : ℝ) := by
        have h1 : 2 * (m : ℝ) ≤ (M : ℝ) * a := (div_le_iff₀ ha0).mp hM_ge_real
        linarith only [h1]
      have hMa_le : (M : ℝ) * a ≤ 2 * (m : ℝ) + a := by
        have h1 : (M : ℝ) * a < (2 * (m : ℝ) / a + 1) * a :=
          mul_lt_mul_of_pos_right hM_lt_real ha0
        have hEq : (2 * (m : ℝ) / a + 1) * a = 2 * (m : ℝ) + a := by field_simp [ha0.ne']
        linarith only [h1, hEq]
      have hsq : (m : ℝ) ^ 2 ≤ ((M : ℝ) * a - (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hm_pos.le hgap 2
      calc probMaskCountLt M m a
          ≤ (M : ℝ) * a * (1 - a) / ((M : ℝ) * a - (m : ℝ)) ^ 2 := hch
        _ ≤ (2 * (m : ℝ) + a) * (1 - a) / ((M : ℝ) * a - (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMa_le (by linarith))
              (sq_nonneg _)
        _ ≤ (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
              (sq_pos_of_pos hm_pos) hsq
    have hcardBool : (Fintype.card Bool : ℝ) = 2 := by norm_num
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have htail : (probMaskCountGt N m a + probMaskCountLt M m a) *
          ((N : ℝ) * Real.log (Fintype.card Bool : ℝ)) ≤
        ((1 - a) / (ε ^ 2 * (m : ℝ)) + (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2)) *
          ((N : ℝ) * Real.log 2) := by
      rw [hcardBool]
      exact mul_le_mul_of_nonneg_right (by linarith only [hprobGt_le, hprobLt_le])
        (mul_nonneg hN_pos.le hlog2_nn)
    have hCblk_expand : (b : ℝ) * (pureDiscreteKLBound a θ K + ε) + 1 +
          Real.log (b : ℝ) + (K : ℝ) * Real.log 2 +
          (b : ℝ) * Real.log (pureDiscreteOpBound a θ K) + 2 =
        (b : ℝ) * C_blk + Real.log (b : ℝ) + (K : ℝ) * Real.log 2 + 3 := by
      dsimp only [C_blk]; ring
    have hMI_le : iidDelMutualInfoNats N a (bernDist p) (idChannel (α := Bool)) ≤
        (b : ℝ) * C_blk + Real.log (b : ℝ) + ((K : ℝ) * Real.log 2 + 3 + Real.log 2) +
          Real.log ((N + 1 : ℕ) : ℝ) +
        ((1 - a) / (ε ^ 2 * (m : ℝ)) + (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2)) *
          ((N : ℝ) * Real.log 2) := by
      linarith only [hcoup, hKL_bound, htail, hCblk_expand]
    have hdiv := div_le_div_of_nonneg_right hMI_le hN_pos.le
    have hcalc : ((b : ℝ) * C_blk + Real.log (b : ℝ) + ((K : ℝ) * Real.log 2 + 3 + Real.log 2) +
          Real.log ((N + 1 : ℕ) : ℝ) +
          ((1 - a) / (ε ^ 2 * (m : ℝ)) + (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2)) *
            ((N : ℝ) * Real.log 2)) / (N : ℝ) = rhsSeq b := by
      change ((b : ℝ) * C_blk + Real.log (b : ℝ) + ((K : ℝ) * Real.log 2 + 3 + Real.log 2) +
          Real.log ((N + 1 : ℕ) : ℝ) +
          ((1 - a) / (ε ^ 2 * (m : ℝ)) + (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2)) *
            ((N : ℝ) * Real.log 2)) / (N : ℝ) =
        ((b : ℝ) / (N : ℝ)) * C_blk + (Real.log (b : ℝ) / (N : ℝ)) +
          (((K : ℝ) * Real.log 2 + 3 + Real.log 2) / (N : ℝ)) +
          (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)) +
          ((1 - a) / (ε ^ 2 * (m : ℝ)) + (2 * (m : ℝ) + a) * (1 - a) / ((m : ℝ) ^ 2)) *
            Real.log 2
      have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
      rw [add_div, add_div, add_div, add_div, mul_div_right_comm (b : ℝ) C_blk (N : ℝ),
        mul_div_assoc, mul_div_cancel_left₀ (Real.log 2) hne]
    linarith only [hrate_le, hdiv, hcalc]
  -- Take `b → ∞` on `rhsSeq b`
  have hN_div_b : Tendsto (fun b : ℕ => (NSeq b : ℝ) / (b : ℝ)) atTop
      (nhds ((1 - ε) * (K : ℝ) / a)) := by
    have hlo : Tendsto (fun b : ℕ => (1 - ε) * (K : ℝ) / a - 1 / (b : ℝ)) atTop
        (nhds ((1 - ε) * (K : ℝ) / a)) := by
      simpa using (tendsto_const_nhds (x := (1 - ε) * (K : ℝ) / a)).sub (tendsto_const_div_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgt : (1 - ε) * ((b * K : ℕ) : ℝ) / a - 1 < (NSeq b : ℝ) := Nat.sub_one_lt_floor _
      have h1 := div_le_div_of_nonneg_right hgt.le hb_pos.le
      have hEq : ((1 - ε) * ((b * K : ℕ) : ℝ) / a - 1) / (b : ℝ) =
          (1 - ε) * (K : ℝ) / a - 1 / (b : ℝ) := by
        push_cast; field_simp [hb_pos.ne', ha0.ne']
      linarith only [h1, hEq]
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (NSeq b : ℝ) ≤ (1 - ε) * ((b * K : ℕ) : ℝ) / a :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ha0.le)
      have h1 := div_le_div_of_nonneg_right hle hb_pos.le
      have hEq : ((1 - ε) * ((b * K : ℕ) : ℝ) / a) / (b : ℝ) = (1 - ε) * (K : ℝ) / a := by
        push_cast; field_simp [hb_pos.ne', ha0.ne']
      linarith only [h1, hEq]
  have hlim_pos : 0 < (1 - ε) * (K : ℝ) / a := div_pos (mul_pos (by linarith) hK_pos) ha0
  have hb_div_N : Tendsto (fun b : ℕ => (b : ℝ) / (NSeq b : ℝ)) atTop
      (nhds (a / ((1 - ε) * (K : ℝ)))) := by
    have hinv := hN_div_b.inv₀ hlim_pos.ne'
    have hEq : ((1 - ε) * (K : ℝ) / a)⁻¹ = a / ((1 - ε) * (K : ℝ)) := by
      field_simp [ha0.ne', hK_pos.ne', (show 1 - ε ≠ 0 by linarith)]
    rw [hEq] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b _
    rw [inv_div]
  have hN_atTop : Tendsto (fun b : ℕ => (NSeq b : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun b : ℕ => ((NSeq b : ℝ) / (b : ℝ)) * (b : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hlim_pos hN_div_b tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_mul_cancel₀ _ hb_ne
  have hlogb_div_N : Tendsto (fun b : ℕ => Real.log (b : ℝ) / (NSeq b : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun b : ℕ => (Real.log (b : ℝ) / (b : ℝ)) * ((b : ℝ) / (NSeq b : ℝ)))
        atTop (nhds (0 * (a / ((1 - ε) * (K : ℝ))))) :=
      (tendsto_log_div_self_comp tendsto_natCast_atTop_atTop).mul hb_div_N
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hb_ne]
  have hconst_div_N :
      Tendsto (fun b : ℕ => ((K : ℝ) * Real.log 2 + 3 + Real.log 2) / (NSeq b : ℝ))
        atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hN_atTop).const_mul ((K : ℝ) * Real.log 2 + 3 + Real.log 2)
  have hlogN1_div_N :
      Tendsto (fun b : ℕ => Real.log ((NSeq b + 1 : ℕ) : ℝ) / (NSeq b : ℝ)) atTop (nhds 0) := by
    have hN1_atTop : Tendsto (fun b : ℕ => ((NSeq b + 1 : ℕ) : ℝ)) atTop atTop := by
      have h := hN_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      exact h.congr fun b => by push_cast; rfl
    have hratio : Tendsto (fun b : ℕ => ((NSeq b + 1 : ℕ) : ℝ) / (NSeq b : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun b : ℕ => (1 : ℝ) + ((NSeq b : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hN_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hN_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with b hb
      have hne : (NSeq b : ℝ) ≠ 0 := by linarith
      push_cast; field_simp [hne]
    have hprod := (tendsto_log_div_self_comp hN1_atTop).mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with b hb
    have hne : ((NSeq b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have htail1 : Tendsto (fun b : ℕ => (1 - a) / (ε ^ 2 * ((b * K : ℕ) : ℝ))) atTop (nhds 0) := by
    have h := tendsto_const_div_nat ((1 - a) / (ε ^ 2 * (K : ℝ)))
    refine h.congr fun b => ?_
    push_cast; ring
  have htail2 :
      Tendsto (fun b : ℕ => (2 * ((b * K : ℕ) : ℝ) + a) * (1 - a) / (((b * K : ℕ) : ℝ) ^ 2))
        atTop (nhds 0) := by
    have h1 := tendsto_const_div_nat (2 * (1 - a) / (K : ℝ))
    have h2 : Tendsto (fun b : ℕ => (a * (1 - a) / (K : ℝ) ^ 2) * ((b : ℝ)⁻¹ * (b : ℝ)⁻¹))
        atTop (nhds ((a * (1 - a) / (K : ℝ) ^ 2) * (0 * 0))) :=
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul _
    simp only [mul_zero] at h2
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hb_ne, hK_pos.ne']
  have hrhs_tendsto : Tendsto rhsSeq atTop (nhds ((a / ((1 - ε) * (K : ℝ))) * C_blk)) := by
    have hmain := hb_div_N.mul_const C_blk
    have hsum := (((hmain.add hlogb_div_N).add hconst_div_N).add hlogN1_div_N).add
      ((htail1.add htail2).mul_const (Real.log 2))
    simpa [rhsSeq] using hsum
  exact ge_of_tendsto hrhs_tendsto hB_bound

/-- Public claim `SI-07c`: end-to-end pure-discrete strictly sub-`1/4` upper bound directly on
the actual i.i.d. binary deletion channel for all `a ∈ (0, 1/500]` and `p ∈ [0, 1]`. -/
theorem end_to_end_sub_quarter_rate_verified : EndToEndSubQuarterRateProp := by
  intro a ha0 ha_small p hp0 hp1
  refine ⟨?_, by nlinarith [pow_pos ha0 3]⟩
  set K : ℕ := Nat.floor ((41 / 2 : ℝ) / a ^ 2)
  set θ : ℝ := (3 / 20 : ℝ) * a ^ 2
  have hparams := small_a_params_valid ha0 ha_small
  rcases hparams with ⟨ha1, _, _, _, hK1, _, _⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set R : ℝ := iidDelRate a (bernDist p) (idChannel (α := Bool))
  set R0 : ℝ :=
    (a / (K : ℝ)) * Real.log (pureDiscreteOpBound a θ K) +
      (a / (K : ℝ)) * pureDiscreteKLBound a θ K
  have hR_le_R0 : R ≤ R0 := by
    by_contra hgt
    push Not at hgt
    have hdiff : 0 < R - R0 := by linarith only [hgt]
    have hR_nn : 0 ≤ R :=
      iidDelRate_nonneg (isProb_bernDist hp0 hp1) isStoch_idChannel ⟨ha0.le, ha1.le⟩
    set D : ℝ := R + a / (K : ℝ) + 1
    have hD_pos : 0 < D := by positivity
    set ε : ℝ := min (1 / 4) ((R - R0) / (2 * D))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hdiff (by linarith only [hD_pos]))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ (R - R0) / (2 * D) := min_le_right _ _
    have hbound : R ≤ (a / ((1 - ε) * (K : ℝ))) *
        (Real.log (pureDiscreteOpBound a θ K) + pureDiscreteKLBound a θ K + ε) :=
      iidDelRate_bern_le_eps ha0 ha_small hp0 hp1 hε0 hε1
    have h1mε_pos : 0 < 1 - ε := by linarith only [hε1]
    have hmul := mul_le_mul_of_nonneg_left hbound h1mε_pos.le
    have hEq : (1 - ε) * ((a / ((1 - ε) * (K : ℝ))) *
        (Real.log (pureDiscreteOpBound a θ K) + pureDiscreteKLBound a θ K + ε)) =
        R0 + (a / (K : ℝ)) * ε := by
      dsimp only [R0]
      field_simp [h1mε_pos.ne', hK_pos.ne']
    rw [hEq] at hmul
    have hεD : ε * D ≤ (R - R0) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hε_le hD_pos.le
      have hEq2 : (R - R0) / (2 * D) * D = (R - R0) / 2 := by field_simp [hD_pos.ne']
      linarith only [h1, hEq2]
    have hstrict : ε * (R + a / (K : ℝ)) < R - R0 := by
      have h1 : ε * (R + a / (K : ℝ)) < ε * D := by dsimp only [D]; nlinarith only [hε0]
      linarith only [h1, hεD, hdiff]
    linarith only [hmul, hstrict]
  exact le_trans hR_le_R0 (pure_discrete_sub_quarter_all_small_a a ha0 ha_small)

/-! ### Part 3: End-to-End All-`a` Cubic Lower Bound (`SI-07d`) -/

private lemma iidDelRate_tier1_ge_eps
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    (a ε : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) :
    iidDelRate a PX W ≥ (1 / (1 + ε)) * ((γ / Kf) ^ 4 * a ^ 3 / 800) := by
  set κ : ℝ := γ / Kf
  have hκ0 : 0 < κ := div_pos hγ hKf
  have hκ1 : κ ≤ 1 := test_pair_kappa_le_one PX W hPX hW f g Kf γ hKf hγ hf_bdd hg_var hcorr
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  set ch : ℝ := 3 / 5
  set β_ent : ℝ := 3 / 20
  set ℓ : ℕ := Nat.ceil ((40 / (κ ^ 2 * a)) ^ 2)
  set h : ℕ := Nat.ceil (ch * Real.sqrt (ℓ : ℝ) / a)
  set segGain : ℝ :=
    (κ ^ 2 / 2) * ∑ j ∈ Finset.Icc 1 ℓ, ∑' y : ℕ, (unifPlusNegBinPMF h j a y) ^ 2
  set segEnt : ℝ := β_ent * (1 / ch ^ 2 + 1 / 2) + Real.log (theta3 β_ent)
  have hℓ_pos_nat : 1 ≤ ℓ := by
    have hpos : 0 < (40 / (κ ^ 2 * a)) ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have htier1 : a * ((segGain - segEnt) / (ℓ : ℝ)) ≥ κ ^ 4 * a ^ 3 / 800 :=
    cubic_lower_bound_all_a_tier1 a κ ha0 ha1 hκ0 hκ1
  let NSeq : ℕ → ℕ := fun B => Nat.ceil ((1 + ε) * ((B * ℓ : ℕ) : ℝ) / a)
  let δSeq : ℕ → ℝ := fun B => probMaskCountLt (NSeq B) (B * ℓ) a
  have hNB_ge_Bℓ : ∀ B : ℕ, B * ℓ ≤ NSeq B := by
    intro B
    have h1 : ((B * ℓ : ℕ) : ℝ) ≤ (1 + ε) * ((B * ℓ : ℕ) : ℝ) / a := by
      rw [le_div_iff₀ ha0]
      have hnn : (0 : ℝ) ≤ ((B * ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [ha1, hε0, hnn]
    have h2 : ((B * ℓ : ℕ) : ℝ) ≤ (NSeq B : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hNB_atTop : Tendsto NSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨M, fun B hB => ?_⟩
    calc M ≤ B := hB
      _ ≤ B * ℓ := Nat.le_mul_of_pos_right B (by omega)
      _ ≤ NSeq B := hNB_ge_Bℓ B
  have hNB_div_B : Tendsto (fun B : ℕ => (NSeq B : ℝ) / (B : ℝ)) atTop
      (nhds ((1 + ε) * (ℓ : ℝ) / a)) := by
    have hhi : Tendsto (fun B : ℕ => (1 + ε) * (ℓ : ℝ) / a + 1 / (B : ℝ)) atTop
        (nhds ((1 + ε) * (ℓ : ℝ) / a)) := by
      simpa using (tendsto_const_nhds (x := (1 + ε) * (ℓ : ℝ) / a)).add (tendsto_const_div_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with B hB
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge : (1 + ε) * ((B * ℓ : ℕ) : ℝ) / a ≤ (NSeq B : ℝ) := Nat.le_ceil _
      have h1 := div_le_div_of_nonneg_right hge hB_pos.le
      have hEq : ((1 + ε) * ((B * ℓ : ℕ) : ℝ) / a) / (B : ℝ) = (1 + ε) * (ℓ : ℝ) / a := by
        push_cast; field_simp [hB_pos.ne', ha0.ne']
      linarith only [h1, hEq]
    · filter_upwards [eventually_ge_atTop 1] with B hB
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (NSeq B : ℝ) < (1 + ε) * ((B * ℓ : ℕ) : ℝ) / a + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ha0.le)
      have h1 := div_le_div_of_nonneg_right hlt.le hB_pos.le
      have hEq : ((1 + ε) * ((B * ℓ : ℕ) : ℝ) / a + 1) / (B : ℝ) =
          (1 + ε) * (ℓ : ℝ) / a + 1 / (B : ℝ) := by
        push_cast; field_simp [hB_pos.ne', ha0.ne']
      linarith only [h1, hEq]
  have hlim_pos : 0 < (1 + ε) * (ℓ : ℝ) / a := div_pos (mul_pos (by linarith) hℓ_pos) ha0
  have hB_div_NB : Tendsto (fun B : ℕ => (B : ℝ) / (NSeq B : ℝ)) atTop
      (nhds (a / ((1 + ε) * (ℓ : ℝ)))) := by
    have hinv := hNB_div_B.inv₀ hlim_pos.ne'
    have hEq : ((1 + ε) * (ℓ : ℝ) / a)⁻¹ = a / ((1 + ε) * (ℓ : ℝ)) := by
      field_simp [ha0.ne', hℓ_pos.ne', (show 1 + ε ≠ 0 by linarith)]
    rw [hEq] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B _
    rw [inv_div]
  have hδ_tendsto : Tendsto δSeq atTop (nhds 0) := by
    have hhi : Tendsto (fun B : ℕ =>
        ((1 + ε) * (1 - a) / (ε ^ 2 * (ℓ : ℝ))) / (B : ℝ) +
          (a * (1 - a) / (ε ^ 2 * (ℓ : ℝ) ^ 2)) * ((B : ℝ)⁻¹ * (B : ℝ)⁻¹))
        atTop (nhds 0) := by
      have h1 := tendsto_const_div_nat ((1 + ε) * (1 - a) / (ε ^ 2 * (ℓ : ℝ)))
      have h2 : Tendsto (fun B : ℕ =>
            (a * (1 - a) / (ε ^ 2 * (ℓ : ℝ) ^ 2)) * ((B : ℝ)⁻¹ * (B : ℝ)⁻¹))
          atTop (nhds ((a * (1 - a) / (ε ^ 2 * (ℓ : ℝ) ^ 2)) * (0 * 0))) :=
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul _
      simp only [mul_zero] at h2
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with B _
      exact probMaskCountLt_nonneg ha_Icc
    · filter_upwards [eventually_ge_atTop 1] with B hB
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
      have hBℓ_pos : (0 : ℝ) < ((B * ℓ : ℕ) : ℝ) := by positivity
      have hN_ge : (1 + ε) * ((B * ℓ : ℕ) : ℝ) / a ≤ (NSeq B : ℝ) := Nat.le_ceil _
      have hN_lt : (NSeq B : ℝ) < (1 + ε) * ((B * ℓ : ℕ) : ℝ) / a + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) hBℓ_pos.le) ha0.le)
      have hNa_ge : (1 + ε) * ((B * ℓ : ℕ) : ℝ) ≤ (NSeq B : ℝ) * a := (div_le_iff₀ ha0).mp hN_ge
      have hNa_le : (NSeq B : ℝ) * a ≤ (1 + ε) * ((B * ℓ : ℕ) : ℝ) + a := by
        have h1 : (NSeq B : ℝ) * a < ((1 + ε) * ((B * ℓ : ℕ) : ℝ) / a + 1) * a :=
          mul_lt_mul_of_pos_right hN_lt ha0
        have hEq : ((1 + ε) * ((B * ℓ : ℕ) : ℝ) / a + 1) * a =
            (1 + ε) * ((B * ℓ : ℕ) : ℝ) + a := by field_simp [ha0.ne']
        linarith only [h1, hEq]
      have hlt : ((B * ℓ : ℕ) : ℝ) < (NSeq B : ℝ) * a := by nlinarith only [hNa_ge, hε0, hBℓ_pos]
      have hch := probMaskCountLt_le_chebyshev ha_Icc hlt
      have hgap : ε * ((B * ℓ : ℕ) : ℝ) ≤ (NSeq B : ℝ) * a - ((B * ℓ : ℕ) : ℝ) := by
        linarith only [hNa_ge]
      have hgap_pos : 0 < ε * ((B * ℓ : ℕ) : ℝ) := mul_pos hε0 hBℓ_pos
      have hsq : (ε * ((B * ℓ : ℕ) : ℝ)) ^ 2 ≤ ((NSeq B : ℝ) * a - ((B * ℓ : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hgap_pos.le hgap 2
      calc δSeq B
          ≤ (NSeq B : ℝ) * a * (1 - a) / ((NSeq B : ℝ) * a - ((B * ℓ : ℕ) : ℝ)) ^ 2 := hch
        _ ≤ ((1 + ε) * ((B * ℓ : ℕ) : ℝ) + a) * (1 - a) /
              ((NSeq B : ℝ) * a - ((B * ℓ : ℕ) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNa_le (by linarith))
              (sq_nonneg _)
        _ ≤ ((1 + ε) * ((B * ℓ : ℕ) : ℝ) + a) * (1 - a) / (ε * ((B * ℓ : ℕ) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
              (sq_pos_of_pos hgap_pos) hsq
        _ = ((1 + ε) * (1 - a) / (ε ^ 2 * (ℓ : ℝ))) / (B : ℝ) +
              (a * (1 - a) / (ε ^ 2 * (ℓ : ℝ) ^ 2)) * ((B : ℝ)⁻¹ * (B : ℝ)⁻¹) := by
            push_cast
            field_simp [hB_pos.ne', hℓ_pos.ne', hε0.ne']
  have hLHS_tendsto : Tendsto (fun B : ℕ => iidDelMutualInfoNats (NSeq B) a PX W / (NSeq B : ℝ))
      atTop (nhds (iidDelRate a PX W)) :=
    (tendsto_iidDelMutualInfoNats_div hPX hW ha_Icc).comp hNB_atTop
  let lowSeq : ℕ → ℝ := fun B =>
    (1 - δSeq B) * ((B : ℝ) / (NSeq B : ℝ)) * (segGain - κ ^ 2 * (ℓ : ℝ) * δSeq B) -
      ((B : ℝ) / (NSeq B : ℝ)) * segEnt
  have hRHS_tendsto : Tendsto lowSeq atTop
      (nhds ((1 / (1 + ε)) * (a * ((segGain - segEnt) / (ℓ : ℝ))))) := by
    have h1 : Tendsto (fun B : ℕ => 1 - δSeq B) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hδ_tendsto
    have h2 : Tendsto (fun B : ℕ => segGain - κ ^ 2 * (ℓ : ℝ) * δSeq B) atTop
        (nhds (segGain - κ ^ 2 * (ℓ : ℝ) * 0)) :=
      tendsto_const_nhds.sub (hδ_tendsto.const_mul _)
    have hcomb := ((h1.mul hB_div_NB).mul h2).sub (hB_div_NB.mul_const segEnt)
    have hEq : (1 - 0) * (a / ((1 + ε) * (ℓ : ℝ))) * (segGain - κ ^ 2 * (ℓ : ℝ) * 0) -
        a / ((1 + ε) * (ℓ : ℝ)) * segEnt =
        (1 / (1 + ε)) * (a * ((segGain - segEnt) / (ℓ : ℝ))) := by
      simp only [sub_zero, one_mul, mul_zero]
      field_simp [hℓ_pos.ne', (show 1 + ε ≠ 0 by linarith)]
    rw [hEq] at hcomb
    exact hcomb
  have hev_le : ∀ᶠ B : ℕ in atTop,
      lowSeq B ≤ iidDelMutualInfoNats (NSeq B) a PX W / (NSeq B : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hNB_pos : (0 : ℝ) < (NSeq B : ℝ) := by
      have : 1 ≤ NSeq B := le_trans (Nat.mul_pos (by omega) (by omega)) (hNB_ge_Bℓ B)
      exact Nat.cast_pos.mpr (by omega)
    have hfin : (1 - δSeq B) * (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δSeq B) - (B : ℝ) * segEnt ≤
        iidDelMutualInfoNats (NSeq B) a PX W :=
      iidDelMutualInfoNats_tier1_finite_block_lower PX W hPX hW f g Kf γ hKf hγ
        hf_mean hf_bdd hg_mean hg_var hcorr a ha0 ha1 B (NSeq B) hB (hNB_ge_Bℓ B)
    have hdiv := div_le_div_of_nonneg_right hfin hNB_pos.le
    have hEq : ((1 - δSeq B) * (B : ℝ) * (segGain - κ ^ 2 * (ℓ : ℝ) * δSeq B) -
        (B : ℝ) * segEnt) / (NSeq B : ℝ) = lowSeq B := by
      dsimp only [lowSeq]
      field_simp [hNB_pos.ne']
    exact le_trans hEq.ge hdiv
  have hlim_le : (1 / (1 + ε)) * (a * ((segGain - segEnt) / (ℓ : ℝ))) ≤ iidDelRate a PX W :=
    le_of_tendsto_of_tendsto hRHS_tendsto hLHS_tendsto hev_le
  have h1 : (1 / (1 + ε)) * (κ ^ 4 * a ^ 3 / 800) ≤
      (1 / (1 + ε)) * (a * ((segGain - segEnt) / (ℓ : ℝ))) :=
    mul_le_mul_of_nonneg_left htier1 (by positivity)
  exact le_trans h1 hlim_le

/-- End-to-end all-`a` cubic lower bound on `iidDelRate a PX W`. -/
theorem iidDelRate_cubic_lower_all_a
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (PX : α → ℝ) (W : α → β → ℝ) (hPX : IsProb PX) (hW : IsStoch W)
    (f : α → ℝ) (g : β → ℝ) (Kf γ : ℝ) (hKf : 0 < Kf) (hγ : 0 < γ)
    (hf_mean : ∑ x : α, PX x * f x = 0) (hf_bdd : ∀ x : α, |f x| ≤ Kf)
    (hg_mean : ∑ y : β, PY PX W y * g y = 0) (hg_var : ∑ y : β, PY PX W y * (g y) ^ 2 = 1)
    (hcorr : ∑ x : α, ∑ y : β, PX x * W x y * f x * g y = γ)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    iidDelRate a PX W ≥ (γ / Kf) ^ 4 * a ^ 3 / 800 := by
  set R : ℝ := iidDelRate a PX W
  set C : ℝ := (γ / Kf) ^ 4 * a ^ 3 / 800
  have hR_nn : 0 ≤ R := iidDelRate_nonneg hPX hW ⟨ha0.le, ha1.le⟩
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < C - R := by linarith only [hlt]
  set ε : ℝ := (C - R) / (2 * (R + 1))
  have hε0 : 0 < ε := div_pos hdiff (by linarith only [hR_nn])
  have hbound : R ≥ (1 / (1 + ε)) * C :=
    iidDelRate_tier1_ge_eps PX W hPX hW f g Kf γ hKf hγ
      hf_mean hf_bdd hg_mean hg_var hcorr a ε ha0 ha1 hε0
  have h1pε_pos : 0 < 1 + ε := by linarith only [hε0]
  have hmul : C ≤ (1 + ε) * R := by
    have h1 := mul_le_mul_of_nonneg_left hbound h1pε_pos.le
    have hEq : (1 + ε) * ((1 / (1 + ε)) * C) = C := by field_simp [h1pε_pos.ne']
    linarith only [h1, hEq]
  have hεR : ε * R < C - R := by
    have h1 : ε * (R + 1) = (C - R) / 2 := by
      dsimp only [ε]
      field_simp [(show R + 1 ≠ 0 by linarith only [hR_nn])]
    nlinarith only [h1, hε0, hdiff]
  linarith only [hmul, hεR]

/-- Public claim `SI-07d`: Matched-Filter Donsker–Varadhan engine, dithered-grid & `θ₃` bounds,
Tier 1 arithmetic bound, and end-to-end all-`a` cubic lower bound on `iidDelRate`. -/
theorem end_to_end_cubic_lower_verified : EndToEndCubicLowerProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ M PX W hPX hW f g Kf γ hKf hγ hf_mean hf_bdd hg_mean hg_var hcorr p hp
    exact matched_filter_dv_single_coord PX W hPX hW f g Kf γ hKf hγ
      hf_mean hf_bdd hg_mean hg_var hcorr p hp
  · intro α β _ _ M ℓ PX W hPX hW f g Kf γ hKf hγ hf_mean hf_bdd hg_mean hg_var hcorr P_mask hPm h_inj
    exact matched_filter_dv_lower_bound PX W hPX hW f g Kf γ hKf hγ
      hf_mean hf_bdd hg_mean hg_var hcorr P_mask hPm h_inj
  · intro h t0 N hh
    exact dithered_increment_var_bound h t0 N hh
  · intro h j a lam hh hj ha0 ha1 hlam
    exact chebyshev_cs_collision_lower h j a lam hh hj ha0 ha1 hlam
  · intro p hp_nn hp_sum V β hβ hsum_var hvar
    exact discrete_gibbs_theta3_entropy_bound p hp_nn hp_sum V β hβ hsum_var hvar
  · intro a κ ha0 ha1 hκ0 hκ1
    exact cubic_lower_bound_all_a_tier1 a κ ha0 ha1 hκ0 hκ1
  · intro α β _ _ _ PX W hPX hW f g Kf γ hKf hγ hf_mean hf_bdd hg_mean hg_var hcorr a ha0 ha1
    exact iidDelRate_cubic_lower_all_a PX W hPX hW f g Kf γ hKf hγ
      hf_mean hf_bdd hg_mean hg_var hcorr a ha0 ha1
  · intro a ha0 ha1
    rcases fair_binary_test_pair with ⟨hPX, hW, h1pos, hf_mean, hf_bdd, hg_mean, hg_var, hcorr, hdiv⟩
    have h := iidDelRate_cubic_lower_all_a (bernDist (1 / 2)) (idChannel (α := Bool)) hPX hW
      (fun b => if b then 1 else -1) (fun b => if b then 1 else -1) 1 1 h1pos h1pos
      hf_mean hf_bdd hg_mean hg_var hcorr a ha0 ha1
    simpa [hdiv] using h

end ShannonInvestigations.CubicDeletionRate
