import ShannonInvestigations.Statements.AlphabetRoundingStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof: Exact Sparse-Alphabet Causal Second-Order Sign Rounding

Machine-checked proof in pure integer arithmetic (`ℤ`) of both public propositions in
`ShannonInvestigations.Statements.AlphabetRoundingStatement`:
- `alpha_linear_optimal_verified : AlphaLinearOptimalProp`
- `alpha_region_verified : AlphaRegionProp`

Handles both odd and even group orders `T > 2h > 0` and arbitrary sparse asymmetric alphabets
`K ⊆ [h, T - h]` containing `{h, T - h}` with `GeneratesMod T K`, using the two-case parity proof
(odd `T`: at most one `2 - T` parity-flipping escape; even `T`: swapping `(k, h)` vs `(h, k)` for an
odd generator `k ∈ K` flips the final position parity regardless of policy choices).
-/

namespace ShannonInvestigations.AlphabetRounding

open ShannonInvestigations.GridRounding

/-! ## Section 1: Pure-Integer Properties of `phi` -/

private lemma phi_nonpos (h : ℕ) {v : ℤ} (hv : v ≤ 0) : phi h v = 0 := by
  unfold phi
  have hnot : ¬(0 < v) := by omega
  simp [hnot]

private lemma phi_pos {h : ℕ} (hh : 0 < h) {v : ℤ} (hv : 0 < v) :
    phi h v = v + phi h (v - (h : ℤ)) := by
  conv_lhs => unfold phi
  simp [hv, hh]

private lemma phi_unfold {h : ℕ} (hh : 0 < h) (v : ℤ) :
    phi h v = max v 0 + phi h (v - (h : ℤ)) := by
  by_cases hv : 0 < v
  · rw [phi_pos hh hv, max_eq_left (by omega)]
  · rw [phi_nonpos h (by omega), phi_nonpos h (by omega), max_eq_right (by omega)]
    ring

private lemma phi_nonneg (h : ℕ) (v : ℤ) : 0 ≤ phi h v := by
  induction hn : v.toNat using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : 0 < v
    · by_cases hh : 0 < h
      · rw [phi_pos hh hv]
        have hlt : (v - (h : ℤ)).toNat < n := by omega
        have hrec := ih _ hlt (v - (h : ℤ)) rfl
        omega
      · unfold phi
        simp [hv, hh]
    · rw [phi_nonpos h (by omega)]

private lemma phi_le_h {h : ℕ} (hh : 0 < h) {v : ℤ} (hv0 : 0 ≤ v) (hvh : v ≤ (h : ℤ)) :
    phi h v = v := by
  by_cases hv : 0 < v
  · rw [phi_pos hh hv, phi_nonpos h (by omega)]
    ring
  · have : v = 0 := by omega
    subst this
    exact phi_nonpos h (le_refl 0)

private lemma phi_mono {h : ℕ} (hh : 0 < h) {v₁ v₂ : ℤ} (hle : v₁ ≤ v₂) :
    phi h v₁ ≤ phi h v₂ := by
  induction hn : v₂.toNat using Nat.strong_induction_on generalizing v₁ v₂ with
  | h n ih =>
    by_cases hv₂ : 0 < v₂
    · rw [phi_pos hh hv₂]
      by_cases hv₁ : 0 < v₁
      · rw [phi_pos hh hv₁]
        have hlt : (v₂ - (h : ℤ)).toNat < n := by omega
        have hrec := ih _ hlt (v₁ := v₁ - (h : ℤ)) (v₂ := v₂ - (h : ℤ)) (by omega) rfl
        omega
      · rw [phi_nonpos h (by omega)]
        have hnn := phi_nonneg h (v₂ - (h : ℤ))
        omega
    · rw [phi_nonpos h (by omega), phi_nonpos h (by omega)]

private def diffPhi (h : ℕ) (a : ℤ) : ℤ :=
  phi h (a + 1) - phi h a

private lemma diffPhi_neg (h : ℕ) {a : ℤ} (ha : a < 0) : diffPhi h a = 0 := by
  unfold diffPhi
  rw [phi_nonpos h (by omega), phi_nonpos h (by omega)]
  ring

private lemma diffPhi_nonneg_step {h : ℕ} (hh : 0 < h) {a : ℤ} (ha : 0 ≤ a) :
    diffPhi h a = 1 + diffPhi h (a - (h : ℤ)) := by
  unfold diffPhi
  have h1 : phi h (a + 1) = (a + 1) + phi h (a + 1 - (h : ℤ)) := phi_pos hh (by omega)
  have h2 : phi h a = a + phi h (a - (h : ℤ)) := by
    by_cases ha0 : 0 < a
    · exact phi_pos hh ha0
    · have : a = 0 := by omega
      subst this
      rw [phi_nonpos h (le_refl 0), phi_nonpos h (by omega)]
      ring
  rw [h1, h2]
  have harg : a + 1 - (h : ℤ) = a - (h : ℤ) + 1 := by ring
  rw [harg]
  ring

private lemma diffPhi_nonneg {h : ℕ} (hh : 0 < h) (a : ℤ) : 0 ≤ diffPhi h a := by
  unfold diffPhi
  have := phi_mono hh (v₁ := a) (v₂ := a + 1) (by omega)
  omega

private lemma diffPhi_mono {h : ℕ} (hh : 0 < h) {a b : ℤ} (hle : a ≤ b) :
    diffPhi h a ≤ diffPhi h b := by
  induction hn : (b + 1).toNat using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hb : b < 0
    · rw [diffPhi_neg h (by omega), diffPhi_neg h hb]
    · by_cases ha : a < 0
      · rw [diffPhi_neg h ha]
        exact diffPhi_nonneg hh b
      · rw [diffPhi_nonneg_step hh (a := a) (by omega), diffPhi_nonneg_step hh (a := b) (by omega)]
        have hlt : (b - (h : ℤ) + 1).toNat < n := by omega
        have hrec := ih _ hlt (a := a - (h : ℤ)) (b := b - (h : ℤ)) (by omega) rfl
        omega

private lemma left_secant {h : ℕ} (hh : 0 < h) (x : ℤ) (k : ℕ) :
    phi h x - phi h (x - (k : ℤ)) ≤ (k : ℤ) * diffPhi h (x - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : diffPhi h (x - (k : ℤ) - 1) ≤ diffPhi h (x - 1) :=
      diffPhi_mono hh (by omega)
    have hrew : x - (k : ℤ) - 1 + 1 = x - (k : ℤ) := by ring
    have hstep' : phi h (x - (k : ℤ)) - phi h (x - (k : ℤ) - 1) ≤ diffPhi h (x - 1) := by
      unfold diffPhi at hstep
      rw [hrew] at hstep
      exact hstep
    have hrew2 : x - ((k + 1 : ℕ) : ℤ) = x - (k : ℤ) - 1 := by push_cast; ring
    rw [hrew2]
    push_cast
    linarith

private lemma right_secant {h : ℕ} (hh : 0 < h) (x : ℤ) (k : ℕ) :
    (k : ℤ) * diffPhi h (x - 1) ≤ phi h (x + (k : ℤ)) - phi h x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : diffPhi h (x - 1) ≤ diffPhi h (x + (k : ℤ)) :=
      diffPhi_mono hh (by omega)
    have hstep' : diffPhi h (x - 1) ≤ phi h (x + (k : ℤ) + 1) - phi h (x + (k : ℤ)) := hstep
    have hrew : x + ((k + 1 : ℕ) : ℤ) = x + (k : ℤ) + 1 := by push_cast; ring
    rw [hrew]
    push_cast
    linarith

private lemma phi_chord {h : ℕ} (hh : 0 < h) {p x r : ℤ} (hpx : p ≤ x) (hxr : x ≤ r) :
    (r - p) * phi h x ≤ (r - x) * phi h p + (x - p) * phi h r := by
  set k₁ : ℕ := (x - p).toNat
  set k₂ : ℕ := (r - x).toNat
  have hk₁ : (k₁ : ℤ) = x - p := Int.toNat_of_nonneg (by omega)
  have hk₂ : (k₂ : ℤ) = r - x := Int.toNat_of_nonneg (by omega)
  have hL := left_secant hh x k₁
  have hR := right_secant hh x k₂
  have hxp : x - (k₁ : ℤ) = p := by omega
  have hxr' : x + (k₂ : ℤ) = r := by omega
  rw [hxp, hk₁] at hL
  rw [hxr', hk₂] at hR
  nlinarith

/-! ## Section 2: Upper Bound via the Cleared-Denominator Integer Selector -/

private def runAlphaLinear (T h : ℕ) (f : AlphaSignal) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let st := runAlphaLinear T h f n
    let w := chooseAlphaLinear T h st.1 st.2 (f n)
    let u' := st.1 + f n + w
    (u', st.2 + u')

private def alphaLinearPolicy (T h : ℕ) : AlphaPolicy :=
  fun f n =>
    let st := runAlphaLinear T h f n
    chooseAlphaLinear T h st.1 st.2 (f n)

private lemma runAlphaLinear_causal (T h : ℕ) (f g : AlphaSignal) (n : ℕ)
    (hfg : ∀ j < n, f j = g j) : runAlphaLinear T h f n = runAlphaLinear T h g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runAlphaLinear]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (by omega)]

private lemma alphaLinearPolicy_causal (T h : ℕ) : AlphaCausal (alphaLinearPolicy T h) := by
  intro f g n hfg
  simp only [alphaLinearPolicy]
  rw [runAlphaLinear_causal T h f g n (fun j hj => hfg j (by omega)), hfg n (le_refl n)]

private lemma alphaFirst_second_linear (T h : ℕ) (f : AlphaSignal) (n : ℕ) :
    (alphaFirst (alphaLinearPolicy T h) f n, alphaSecond (alphaLinearPolicy T h) f n) =
      runAlphaLinear T h f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : alphaFirst (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).1 := congrArg Prod.fst ih
    have h2 : alphaSecond (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).2 := congrArg Prod.snd ih
    simp only [alphaFirst, alphaSecond, runAlphaLinear, alphaLinearPolicy, h1, h2]

private lemma alphaLinearPolicy_mem (T h : ℕ) (f : AlphaSignal) (n : ℕ) :
    alphaLinearPolicy T h f n = 0 ∨ alphaLinearPolicy T h f n = -(T : ℤ) := by
  simp only [alphaLinearPolicy, chooseAlphaLinear]
  split_ifs
  · left; rfl
  · right; rfl

private def AlphaSafe (T h : ℕ) (u z : ℤ) : Prop :=
  let r := alphaOptA T h
  let B := alphaOptB T h
  |u| ≤ r ∧ |z| ≤ B ∧ |z - u| ≤ B ∧
    z + phi h (u - (h : ℤ)) ≤ B ∧ -z + phi h (-u - (h : ℤ)) ≤ B

private lemma alpha_params {T h : ℕ} (hh : 0 < h) (h2h : 2 * h < T) :
    let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    let r : ℤ := alphaOptA T h
    let B : ℤ := alphaOptB T h
    1 ≤ p ∧ p ≤ (h : ℤ) ∧ 1 ≤ (T : ℤ) - 2 * p ∧ (h : ℤ) < r ∧ r < phi h r ∧
      0 ≤ B ∧ 2 * B ≤ p + phi h r ∧ p + phi h r ≤ 2 * B + 1 := by
  intro p r B
  have hp1 : 1 ≤ p := by omega
  have hph : p ≤ (h : ℤ) := by omega
  have hT2p : 1 ≤ (T : ℤ) - 2 * p := by omega
  have hr : r = (T : ℤ) - p := rfl
  have hhr : (h : ℤ) < r := by omega
  have hphir : r < phi h r := by
    rw [phi_pos hh (by omega)]
    have hrem : 0 < r - (h : ℤ) := by omega
    rw [phi_pos hh hrem]
    have hnn := phi_nonneg h (r - (h : ℤ) - (h : ℤ))
    omega
  have hB : B = (p + phi h r) / 2 := rfl
  refine ⟨hp1, hph, hT2p, hhr, hphir, ?_, ?_, ?_⟩ <;> omega

private lemma alphaSafe_init {T h : ℕ} (hh : 0 < h) (h2h : 2 * h < T) : AlphaSafe T h 0 0 := by
  obtain ⟨_, _, _, hhr, _, hB0, _, _⟩ := alpha_params hh h2h
  unfold AlphaSafe
  simp only [abs_zero, sub_zero, neg_zero, zero_sub, zero_add]
  rw [phi_nonpos h (by omega)]
  exact ⟨by omega, hB0, hB0, hB0, hB0⟩

private lemma alphaSafe_landing {T h : ℕ} (hh : 0 < h)
    {z a : ℤ} (hz : |z| ≤ alphaOptB T h)
    (ha : |a| ≤ alphaOptA T h)
    (hpos : z + phi h a ≤ alphaOptB T h)
    (hneg : -z + phi h (-a) ≤ alphaOptB T h) :
    AlphaSafe T h a (z + a) := by
  have hup := phi_unfold hh a
  have hun := phi_unfold hh (-a)
  have hnn1 := phi_nonneg h (a - (h : ℤ))
  have hnn2 := phi_nonneg h (-a - (h : ℤ))
  have hmax1 : a ≤ max a 0 := le_max_left a 0
  have hmax2 : -a ≤ max (-a) 0 := le_max_left (-a) 0
  unfold AlphaSafe
  refine ⟨ha, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, by linarith, by linarith⟩
  have hrew : z + a - a = z := by ring
  rw [hrew]; exact hz

private lemma alphaSafe_step {T h : ℕ} (hh : 0 < h) (h2h : 2 * h < T)
    {u z k : ℤ} (hs : AlphaSafe T h u z) (hk_lo : (h : ℤ) ≤ k) (hk_hi : k ≤ (T : ℤ) - (h : ℤ)) :
    let w := chooseAlphaLinear T h u z k
    let u' := u + k + w
    AlphaSafe T h u' (z + u') := by
  obtain ⟨hp1, hph, hT2p, hhr, hphir, hB0, hB_lo, hB_hi⟩ := alpha_params hh h2h
  set p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  set r : ℤ := alphaOptA T h
  set B : ℤ := alphaOptB T h
  have hr_eq : r = (T : ℤ) - p := rfl
  rcases hs with ⟨hu_abs, hz_abs, hzu_abs, hbr_pos_raw, hbr_neg_raw⟩
  have hbr_pos : z + phi h (u - (h : ℤ)) ≤ B := hbr_pos_raw
  have hbr_neg : -z + phi h (-u - (h : ℤ)) ≤ B := hbr_neg_raw
  have hu_lo : -r ≤ u := (abs_le.mp hu_abs).1
  have hu_hi : u ≤ r := (abs_le.mp hu_abs).2
  have hzu_lo : -B ≤ z - u := (abs_le.mp hzu_abs).1
  have hzu_hi : z - u ≤ B := (abs_le.mp hzu_abs).2
  set y : ℤ := u + k
  have hphi_p : phi h p = p := phi_le_h hh (by omega) hph
  -- Three regimes for `y = u + k`: `y > r`, `y < p`, and `p ≤ y ≤ r`
  by_cases hy_hi : r < y
  · -- Positive exterior: `y ≥ T - p + 1`, forced `w = -T`
    have hu_ge : p - 1 ≤ u := by omega
    have hz_ge : -B + (p - 1) ≤ z := by omega
    have hscore_pos : 0 < 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) := by
      have h1 : 2 * ((T : ℤ) - 2 * p) * (-B + (p - 1)) ≤ 2 * ((T : ℤ) - 2 * p) * z :=
        mul_le_mul_of_nonneg_left hz_ge (by omega)
      have h2 : (phi h r - p) * ((T : ℤ) - 2 * p + 2) ≤ (phi h r - p) * (2 * y - (T : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3 : 2 * ((T : ℤ) - 2 * p) * (-B + (p - 1)) + (phi h r - p) * ((T : ℤ) - 2 * p + 2) =
          ((T : ℤ) - 2 * p) * (p + phi h r - 2 * B) + 2 * (phi h r - ((T : ℤ) - p)) := by ring
      have h4 : 0 ≤ ((T : ℤ) - 2 * p) * (p + phi h r - 2 * B) :=
        mul_nonneg (by omega) (by omega)
      linarith
    have hw : chooseAlphaLinear T h u z k = -(T : ℤ) := by
      unfold chooseAlphaLinear
      change (if 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0 then 0 else -(T : ℤ)) = -(T : ℤ)
      have hnot : ¬(2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0) := by omega
      simp [hnot]
    dsimp only
    rw [hw]
    have ha_eq : u + k + -(T : ℤ) = y - (T : ℤ) := by ring
    rw [ha_eq]
    refine alphaSafe_landing hh hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
    · change z + phi h (y - (T : ℤ)) ≤ B
      have hle : y - (T : ℤ) ≤ u - (h : ℤ) := by omega
      have := phi_mono hh hle
      omega
    · change -z + phi h (-(y - (T : ℤ))) ≤ B
      have hnv_le : -(y - (T : ℤ)) ≤ p - 1 := by omega
      have hphi_nv : phi h (-(y - (T : ℤ))) ≤ p - 1 := by
        by_cases hnv0 : 0 ≤ -(y - (T : ℤ))
        · rw [phi_le_h hh hnv0 (by omega)]; exact hnv_le
        · rw [phi_nonpos h (by omega)]; omega
      omega
  · by_cases hy_lo : y < p
    · -- Negative exterior: `y ≤ p - 1`, forced `w = 0`
      have hu_le : u ≤ -(p - 1) := by omega
      have hz_le : z ≤ B - (p - 1) := by omega
      have hscore_neg : 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) < 0 := by
        have h1 : 2 * ((T : ℤ) - 2 * p) * z ≤ 2 * ((T : ℤ) - 2 * p) * (B - (p - 1)) :=
          mul_le_mul_of_nonneg_left hz_le (by omega)
        have h2 : (phi h r - p) * (2 * y - (T : ℤ)) ≤ (phi h r - p) * (-((T : ℤ) - 2 * p + 2)) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : 2 * ((T : ℤ) - 2 * p) * (B - (p - 1)) + (phi h r - p) * (-((T : ℤ) - 2 * p + 2)) =
            -(((T : ℤ) - 2 * p) * (p + phi h r - 2 * B) + 2 * (phi h r - ((T : ℤ) - p))) := by ring
        have h4 : 0 ≤ ((T : ℤ) - 2 * p) * (p + phi h r - 2 * B) :=
          mul_nonneg (by omega) (by omega)
        linarith
      have hw : chooseAlphaLinear T h u z k = 0 := by
        unfold chooseAlphaLinear
        change (if 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0 then 0 else -(T : ℤ)) = 0
        have hle0 : 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0 := by omega
        simp [hle0]
      dsimp only
      rw [hw]
      have ha_eq : u + k + 0 = y := by ring
      rw [ha_eq]
      refine alphaSafe_landing hh hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
      · change z + phi h y ≤ B
        have hphi_y : phi h y ≤ p - 1 := by
          by_cases hy0 : 0 ≤ y
          · rw [phi_le_h hh hy0 (by omega)]; omega
          · rw [phi_nonpos h (by omega)]; omega
        omega
      · change -z + phi h (-y) ≤ B
        have hle : -y ≤ -u - (h : ℤ) := by omega
        have := phi_mono hh hle
        omega
    · -- Interior regime: `p ≤ y ≤ r`
      by_cases hsc : 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0
      · have hw : chooseAlphaLinear T h u z k = 0 := by
          unfold chooseAlphaLinear
          change (if 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0 then 0 else -(T : ℤ)) = 0
          simp [hsc]
        dsimp only
        rw [hw]
        have ha_eq : u + k + 0 = y := by ring
        rw [ha_eq]
        have hch := phi_chord hh (p := p) (x := y) (r := r) (by omega) (by omega)
        rw [hphi_p] at hch
        have hrp : r - p = (T : ℤ) - 2 * p := by rw [hr_eq]; ring
        have hch2 : 2 * ((T : ℤ) - 2 * p) * phi h y ≤
            ((T : ℤ) - 2 * p) * (p + phi h r) + (phi h r - p) * (2 * y - (T : ℤ)) := by
          have hid : 2 * ((r - y) * p + (y - p) * phi h r) =
              ((T : ℤ) - 2 * p) * (p + phi h r) + (phi h r - p) * (2 * y - (T : ℤ)) := by
            rw [hr_eq]; ring
          rw [hrp] at hch
          linarith
        have hprod : ((T : ℤ) - 2 * p) * (2 * (z + phi h y)) ≤
            ((T : ℤ) - 2 * p) * (p + phi h r) := by linarith
        have hbound2 : 2 * (z + phi h y) ≤ p + phi h r :=
          le_of_mul_le_mul_left hprod (by omega)
        refine alphaSafe_landing hh hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
        · change z + phi h y ≤ B; omega
        · change -z + phi h (-y) ≤ B
          have hle : -y ≤ -u - (h : ℤ) := by omega
          have := phi_mono hh hle
          omega
      · have hw : chooseAlphaLinear T h u z k = -(T : ℤ) := by
          unfold chooseAlphaLinear
          change (if 2 * ((T : ℤ) - 2 * p) * z + (phi h r - p) * (2 * y - (T : ℤ)) ≤ 0 then 0 else -(T : ℤ)) = -(T : ℤ)
          simp [hsc]
        dsimp only
        rw [hw]
        have ha_eq : u + k + -(T : ℤ) = y - (T : ℤ) := by ring
        rw [ha_eq]
        have hch := phi_chord hh (p := p) (x := (T : ℤ) - y) (r := r) (by omega) (by omega)
        rw [hphi_p] at hch
        have hrp : r - p = (T : ℤ) - 2 * p := by rw [hr_eq]; ring
        have hch2 : 2 * ((T : ℤ) - 2 * p) * phi h ((T : ℤ) - y) ≤
            ((T : ℤ) - 2 * p) * (p + phi h r) - (phi h r - p) * (2 * y - (T : ℤ)) := by
          have hid : 2 * ((r - ((T : ℤ) - y)) * p + (((T : ℤ) - y) - p) * phi h r) =
              ((T : ℤ) - 2 * p) * (p + phi h r) - (phi h r - p) * (2 * y - (T : ℤ)) := by
            rw [hr_eq]; ring
          rw [hrp] at hch
          linarith
        have hprod : ((T : ℤ) - 2 * p) * (2 * (-z + phi h ((T : ℤ) - y))) ≤
            ((T : ℤ) - 2 * p) * (p + phi h r) := by linarith
        have hbound2 : 2 * (-z + phi h ((T : ℤ) - y)) ≤ p + phi h r :=
          le_of_mul_le_mul_left hprod (by omega)
        refine alphaSafe_landing hh hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
        · change z + phi h (y - (T : ℤ)) ≤ B
          have hle : y - (T : ℤ) ≤ u - (h : ℤ) := by omega
          have := phi_mono hh hle
          omega
        · change -z + phi h (-(y - (T : ℤ))) ≤ B
          have hneg : -(y - (T : ℤ)) = (T : ℤ) - y := by ring
          rw [hneg]; omega

/-- Explicit cleared-denominator integer selector achieves `(alphaOptA T h, alphaOptB T h)`. -/
theorem alpha_linear_optimal_verified : AlphaLinearOptimalProp := by
  intro T h K hh h2h hK_bnd
  refine ⟨alphaLinearPolicy T h, alphaLinearPolicy_causal T h, ?_, ?_⟩
  · intro f n
    have hpair := alphaFirst_second_linear T h f n
    have h1 : alphaFirst (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).1 := congrArg Prod.fst hpair
    have h2 : alphaSecond (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).2 := congrArg Prod.snd hpair
    simp only [alphaLinearPolicy, h1, h2]
  · intro f hf n
    have hsafe : AlphaSafe T h (runAlphaLinear T h f n).1 (runAlphaLinear T h f n).2 := by
      induction n with
      | zero => exact alphaSafe_init hh h2h
      | succ n ih =>
        have hkb := hK_bnd (f n) (hf n)
        exact alphaSafe_step hh h2h ih hkb.1 hkb.2
    have hpair := alphaFirst_second_linear T h f n
    have h1 : alphaFirst (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).1 := congrArg Prod.fst hpair
    have h2 : alphaSecond (alphaLinearPolicy T h) f n = (runAlphaLinear T h f n).2 := congrArg Prod.snd hpair
    rw [h1, h2]
    exact ⟨alphaLinearPolicy_mem T h f n, hsafe.1, hsafe.2.1⟩

/-! ## Section 3: Lower Bound via Causal Braking & Two-Case Parity Proof -/

private lemma alpha_causal_first_second {P : AlphaPolicy} (hc : AlphaCausal P) {f g : AlphaSignal}
    (n : ℕ) (hfg : ∀ j < n, f j = g j) :
    alphaFirst P f n = alphaFirst P g n ∧ alphaSecond P f n = alphaSecond P g n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih (fun j hj => hfg j (by omega)) with ⟨h1, h2⟩
    have hp : P f n = P g n := hc f g n (fun j hj => hfg j (by omega))
    have hfn : f n = g n := hfg n (by omega)
    refine ⟨?_, ?_⟩
    · simp only [alphaFirst, h1, hp, hfn]
    · simp only [alphaSecond, alphaFirst, h1, h2, hp, hfn]

private lemma alpha_prev_second_bound {T : ℕ} {K : ℤ → Prop} {A B : ℤ} {P : AlphaPolicy}
    (hP : ∀ f, AlphaAdmissible K f → ∀ n, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B)
    {f : AlphaSignal} (hf : AlphaAdmissible K f) (n : ℕ) :
    |alphaSecond P f n - alphaFirst P f n| ≤ B := by
  cases n with
  | zero => simpa [alphaFirst, alphaSecond] using (hP f hf 0).2.2
  | succ n =>
    have hrew : alphaSecond P f (n + 1) - alphaFirst P f (n + 1) = alphaSecond P f n := by
      simp [alphaSecond]
    rw [hrew]
    exact (hP f hf n).2.2

private lemma alpha_braking_pos {T h : ℕ} {K : ℤ → Prop} (hh : 0 < h) (_h2h : 2 * h < T)
    (hK_hi : K ((T : ℤ) - (h : ℤ))) {A B : ℤ} {P : AlphaPolicy} (hc : AlphaCausal P)
    (hP : ∀ f, AlphaAdmissible K f → ∀ n, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B)
    {f : AlphaSignal} (hf : AlphaAdmissible K f) (n : ℕ) :
    alphaSecond P f n - alphaFirst P f n + phi h (alphaFirst P f n) ≤ B := by
  set g : AlphaSignal := fun j => if j < n then f j else (T : ℤ) - (h : ℤ)
  have hg : AlphaAdmissible K g := by
    intro j; dsimp [g]; split_ifs
    · exact hf j
    · exact hK_hi
  have hagree := alpha_causal_first_second hc n (f := f) (g := g) (fun j hj => by simp [g, hj])
  rw [hagree.1, hagree.2]
  suffices hgen : ∀ (v : ℤ) (k : ℕ), n ≤ k → v ≤ alphaFirst P g k →
      alphaSecond P g k - alphaFirst P g k + phi h v ≤ B by
    exact hgen (alphaFirst P g n) n (le_refl n) (le_refl _)
  intro v
  induction hn : v.toNat using Nat.strong_induction_on generalizing v with
  | h t ih =>
    intro k hnk hvu
    by_cases hv : 0 < v
    · rw [phi_pos hh hv]
      have hgk : g k = (T : ℤ) - (h : ℤ) := by
        have hnot : ¬(k < n) := by omega
        simp [g, hnot]
      have hwk := (hP g hg k).1
      have hu_next : alphaFirst P g (k + 1) ≥ alphaFirst P g k - (h : ℤ) := by
        simp only [alphaFirst, hgk]
        rcases hwk with hw | hw <;> omega
      have hlt : (v - (h : ℤ)).toNat < t := by omega
      have hrec := ih _ hlt (v - (h : ℤ)) rfl (k + 1) (by omega) (by omega)
      have hprev : alphaSecond P g (k + 1) - alphaFirst P g (k + 1) = alphaSecond P g k := by
        simp [alphaSecond]
      rw [hprev] at hrec
      omega
    · rw [phi_nonpos h (by omega)]
      have := (abs_le.mp (alpha_prev_second_bound hP hg k)).2
      omega

private lemma alpha_braking_neg {T h : ℕ} {K : ℤ → Prop} (hh : 0 < h) (_h2h : 2 * h < T)
    (hK_lo : K (h : ℤ)) {A B : ℤ} {P : AlphaPolicy} (hc : AlphaCausal P)
    (hP : ∀ f, AlphaAdmissible K f → ∀ n, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B)
    {f : AlphaSignal} (hf : AlphaAdmissible K f) (n : ℕ) :
    -(alphaSecond P f n - alphaFirst P f n) + phi h (-alphaFirst P f n) ≤ B := by
  set g : AlphaSignal := fun j => if j < n then f j else (h : ℤ)
  have hg : AlphaAdmissible K g := by
    intro j; dsimp [g]; split_ifs
    · exact hf j
    · exact hK_lo
  have hagree := alpha_causal_first_second hc n (f := f) (g := g) (fun j hj => by simp [g, hj])
  rw [hagree.1, hagree.2]
  suffices hgen : ∀ (v : ℤ) (k : ℕ), n ≤ k → v ≤ -alphaFirst P g k →
      -(alphaSecond P g k - alphaFirst P g k) + phi h v ≤ B by
    exact hgen (-alphaFirst P g n) n (le_refl n) (le_refl _)
  intro v
  induction hn : v.toNat using Nat.strong_induction_on generalizing v with
  | h t ih =>
    intro k hnk hvu
    by_cases hv : 0 < v
    · rw [phi_pos hh hv]
      have hgk : g k = (h : ℤ) := by
        have hnot : ¬(k < n) := by omega
        simp [g, hnot]
      have hwk := (hP g hg k).1
      have hu_next : -alphaFirst P g (k + 1) ≥ -alphaFirst P g k - (h : ℤ) := by
        simp only [alphaFirst, hgk]
        rcases hwk with hw | hw <;> omega
      have hlt : (v - (h : ℤ)).toNat < t := by omega
      have hrec := ih _ hlt (v - (h : ℤ)) rfl (k + 1) (by omega) (by omega)
      have hprev : alphaSecond P g (k + 1) - alphaFirst P g (k + 1) = alphaSecond P g k := by
        simp [alphaSecond]
      rw [hprev] at hrec
      omega
    · rw [phi_nonpos h (by omega)]
      have := (abs_le.mp (alpha_prev_second_bound hP hg k)).1
      omega

private lemma phi_T_ge {T h : ℕ} (hh : 0 < h) (h2h : 2 * h < T) :
    let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    p + phi h (alphaOptA T h) ≤ phi h (T : ℤ) := by
  obtain ⟨hp1, hph, hT2p, hhr, _, _, _, _⟩ := alpha_params hh h2h
  dsimp only
  have hr_pos : 0 < alphaOptA T h := by omega
  have hr_eq : alphaOptA T h = (T : ℤ) - ((h / 2 + 1 : ℕ) : ℤ) := rfl
  rw [phi_pos hh (by omega : (0 : ℤ) < (T : ℤ)), phi_pos hh hr_pos]
  have hmono : phi h (alphaOptA T h - (h : ℤ)) ≤ phi h ((T : ℤ) - (h : ℤ)) :=
    phi_mono hh (by omega)
  omega

/-- Congruence of `alphaFirst` along a list prefix: `u_{l.length} ≡ l.sum [mod T]`. -/
private lemma alphaFirst_mod_T {T : ℕ} {K : ℤ → Prop} {A B : ℤ} {P : AlphaPolicy}
    (hP : ∀ f, AlphaAdmissible K f → ∀ n, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B)
    (l : List ℤ) {f : AlphaSignal} (hf : AlphaAdmissible K f)
    (hprefix : ∀ (j : ℕ) (hj : j < l.length), f j = l[j]) :
    ∃ c : ℤ, alphaFirst P f l.length = l.sum + (T : ℤ) * c := by
  -- Prove for every `n ≤ l.length` via `(l.take n).sum`
  suffices htake : ∀ n ≤ l.length, ∃ c : ℤ, alphaFirst P f n = (l.take n).sum + (T : ℤ) * c by
    obtain ⟨c, hc⟩ := htake l.length (le_refl _)
    rw [List.take_length] at hc
    exact ⟨c, hc⟩
  intro n hn
  induction n with
  | zero => exact ⟨0, by simp [alphaFirst]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have htake_succ : l.take (n + 1) = l.take n ++ [l[n]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake_succ, List.sum_append, List.sum_singleton]
    have hfn : f n = l[n]'(by omega) := hprefix n (by omega)
    have hwn := (hP f hf n).1
    simp only [alphaFirst, hc, hfn]
    rcases hwn with hw | hw
    · exact ⟨c, by rw [hw]; ring⟩
    · exact ⟨c - 1, by rw [hw]; ring⟩

/-- When `T` is even, `alphaFirst` mod 2 is determined purely by the input stream. -/
private lemma alphaFirst_mod_two_even {T : ℕ} (hTeven : T % 2 = 0) {K : ℤ → Prop} {A B : ℤ}
    {P : AlphaPolicy}
    (hP : ∀ f, AlphaAdmissible K f → ∀ n, (P f n = 0 ∨ P f n = -(T : ℤ)) ∧
      |alphaFirst P f n| ≤ A ∧ |alphaSecond P f n| ≤ B)
    {f g : AlphaSignal} (hf : AlphaAdmissible K f) (hg : AlphaAdmissible K g) :
    ∀ n : ℕ, (alphaFirst P f n - alphaFirst P g n) % 2 =
      ((List.range n).foldl (fun acc j => acc + (f j - g j)) 0) % 2 := by
  intro n
  induction n with
  | zero => simp [alphaFirst]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hwf := (hP f hf n).1
    have hwg := (hP g hg n).1
    have hpf2 : P f n % 2 = 0 := by rcases hwf with h | h <;> omega
    have hpg2 : P g n % 2 = 0 := by rcases hwg with h | h <;> omega
    simp only [alphaFirst]
    omega

/-- Existence of an odd generator when `T` is even and `GeneratesMod T K`. -/
private lemma exists_odd_generator {T : ℕ} (hTeven : T % 2 = 0) {K : ℤ → Prop}
    (hgen : GeneratesMod T K) : ∃ k : ℤ, K k ∧ k % 2 = 1 := by
  obtain ⟨l, hlK, hdiv⟩ := hgen 1
  rcases hdiv with ⟨c, hc⟩
  have hodd_sum : l.sum % 2 = 1 := by
    have hT2 : (T : ℤ) % 2 = 0 := by omega
    have hmul2 : ((T : ℤ) * c) % 2 = 0 := by
      rw [Int.mul_emod, hT2]; simp
    omega
  clear hgen c hc
  induction l with
  | nil => simp at hodd_sum
  | cons a tl ih =>
    simp only [List.sum_cons] at hodd_sum
    by_cases ha : a % 2 = 1
    · exact ⟨a, hlK a (List.mem_cons_self), ha⟩
    · exact ih (fun x hx => hlK x (List.mem_cons_of_mem a hx)) (by omega)

/-- Complete simultaneous feasible region for every finite-order alphabet with symmetric extremes. -/
theorem alpha_region_verified : AlphaRegionProp := by
  intro T h K hh h2h hK_bnd hK_lo hK_hi hgen A B
  constructor
  · -- Necessity: `AlphaFeasible T K A B → alphaOptA T h ≤ A ∧ alphaOptB T h ≤ B`
    rintro ⟨P, hc, hP⟩
    obtain ⟨hp1, hph, hT2p, hhr, hphir, hBopt0, hBopt_lo, hBopt_hi⟩ := alpha_params hh h2h
    set p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    set q : ℤ := (h : ℤ) - p
    set r : ℤ := alphaOptA T h
    have hr_eq : r = (T : ℤ) - p := rfl
    have hpq1 : 1 ≤ p - q := by omega
    have hpq2 : p - q ≤ 2 := by omega
    have hq0 : 0 ≤ q := by omega
    by_contra hbad
    have hcase : A < r ∨ 2 * B < p - 1 + phi h r := by
      have hnot : ¬(r ≤ A ∧ alphaOptB T h ≤ B) := hbad
      have hBdef : alphaOptB T h = (p + phi h r) / 2 := rfl
      omega
    have hB0 : 0 ≤ B := by
      have := (hP (fun _ => (h : ℤ)) (fun _ => hK_lo) 0).2.2
      simpa [alphaSecond] using this
    -- Step 1: Every admissible trajectory obeys `|u| < T`
    have hu_lt_T : ∀ f, AlphaAdmissible K f → ∀ n, |alphaFirst P f n| < (T : ℤ) := by
      intro f hf n
      rcases hcase with hA | hB
      · have := (hP f hf n).2.1
        omega
      · have hbrp := alpha_braking_pos hh h2h hK_hi hc hP hf n
        have hbrn := alpha_braking_neg hh h2h hK_lo hc hP hf n
        have hprev := alpha_prev_second_bound hP hf n
        have hprev_lo := (abs_le.mp hprev).1
        have hprev_hi := (abs_le.mp hprev).2
        have hTge : p + phi h r ≤ phi h (T : ℤ) := phi_T_ge hh h2h
        by_contra hge
        have hge' : (T : ℤ) ≤ alphaFirst P f n ∨ (T : ℤ) ≤ -alphaFirst P f n := by
          rcases le_or_gt 0 (alphaFirst P f n) with h0 | h0
          · left; rw [abs_of_nonneg h0] at hge; omega
          · right; rw [abs_of_neg h0] at hge; omega
        rcases hge' with hge1 | hge2
        · have hm1 := phi_mono hh hge1
          omega
        · have hm2 := phi_mono hh hge2
          omega
    -- Step 2: Single-pair transition lemma for any signal repeating `(T - h, h)` after length `L`
    have hpair_step : ∀ (f : AlphaSignal) (hf : AlphaAdmissible K f) (L j : ℕ),
        (∀ i, f (L + 2 * i) = (T : ℤ) - (h : ℤ) ∧ f (L + 2 * i + 1) = (h : ℤ)) →
        (alphaFirst P f (L + 2 * j) = p ∨ alphaFirst P f (L + 2 * j) = p - (T : ℤ)) →
        (alphaFirst P f (L + 2 * (j + 1)) = p ∧
          alphaSecond P f (L + 2 * (j + 1)) = alphaSecond P f (L + 2 * j) + (p - q)) ∨
        (h % 2 = 0 ∧ p - q = 2 ∧ 2 * B = q + phi h r ∧ alphaSecond P f (L + 2 * j) = B ∧
          alphaFirst P f (L + 2 * (j + 1)) = p - (T : ℤ) ∧
          alphaSecond P f (L + 2 * (j + 1)) = alphaSecond P f (L + 2 * j) + (2 - (T : ℤ))) := by
      intro f hf L j htail hj_u
      set n := L + 2 * j
      have hf1 : f n = (T : ℤ) - (h : ℤ) := (htail j).1
      have hf2 : f (n + 1) = (h : ℤ) := (htail j).2
      have hwn := (hP f hf n).1
      -- First half of pair (`T - h`) forces `u_{n+1} = -q`
      have hu1 : alphaFirst P f (n + 1) = -q := by
        rcases hj_u with hup | hupT
        · rcases hwn with hw | hw
          · exfalso
            have hu1_eq : alphaFirst P f (n + 1) = (T : ℤ) - q := by
              change alphaFirst P f n + f n + P f n = (T : ℤ) - q
              rw [hup, hf1, hw]; omega
            rcases hcase with hA | hB
            · have := (abs_le.mp (hP f hf (n + 1)).2.1).2
              omega
            · have hbr := alpha_braking_pos hh h2h hK_hi hc hP hf (n + 1)
              have hprev : alphaSecond P f (n + 1) - alphaFirst P f (n + 1) = alphaSecond P f n := by
                simp [alphaSecond]
              have hzn_lo := (abs_le.mp (alpha_prev_second_bound hP hf n)).1
              have hmono : phi h r ≤ phi h ((T : ℤ) - q) := phi_mono hh (by omega)
              rw [hprev, hu1_eq] at hbr
              omega
          · change alphaFirst P f n + f n + P f n = -q
            rw [hup, hf1, hw]; omega
        · rcases hwn with hw | hw
          · change alphaFirst P f n + f n + P f n = -q
            rw [hupT, hf1, hw]; omega
          · exfalso
            have hu1_eq : alphaFirst P f (n + 1) = -(T : ℤ) - q := by
              change alphaFirst P f n + f n + P f n = -(T : ℤ) - q
              rw [hupT, hf1, hw]; omega
            have hlt := hu_lt_T f hf (n + 1)
            have hlo := (abs_lt.mp hlt).1
            omega
      have hz1 : alphaSecond P f (n + 1) = alphaSecond P f n - q := by
        change alphaSecond P f n + alphaFirst P f (n + 1) = alphaSecond P f n - q
        rw [hu1]; ring
      -- Second half of pair (`h`): `w = 0` gives `(p, z + (p - q))`; `w = -T` only in parity case
      have hwn1 := (hP f hf (n + 1)).1
      have hrew : L + 2 * (j + 1) = n + 2 := by omega
      rw [hrew]
      rcases hwn1 with hw | hw
      · left
        have hu2 : alphaFirst P f (n + 2) = p := by
          change alphaFirst P f (n + 1) + f (n + 1) + P f (n + 1) = p
          rw [hu1, hf2, hw]; omega
        refine ⟨hu2, ?_⟩
        change alphaSecond P f (n + 1) + alphaFirst P f (n + 2) = alphaSecond P f n + (p - q)
        rw [hz1, hu2]; ring
      · have hu2 : alphaFirst P f (n + 2) = -r := by
          change alphaFirst P f (n + 1) + f (n + 1) + P f (n + 1) = -r
          rw [hu1, hf2, hw]; omega
        rcases hcase with hA | hB
        · exfalso
          have := (abs_le.mp (hP f hf (n + 2)).2.1).1
          omega
        · have hbr := alpha_braking_neg hh h2h hK_lo hc hP hf (n + 2)
          have hprev : alphaSecond P f (n + 2) - alphaFirst P f (n + 2) = alphaSecond P f n - q := by
            change (alphaSecond P f (n + 1) + alphaFirst P f (n + 2)) - alphaFirst P f (n + 2) =
              alphaSecond P f n - q
            rw [hz1]; ring
          rw [hprev, hu2, neg_neg] at hbr
          have hzn_hi := (abs_le.mp (hP f hf n).2.2).2
          have hzn_eq : alphaSecond P f n = B := by omega
          have h2B_eq : 2 * B = q + phi h r := by omega
          have heven : h % 2 = 0 := by omega
          have hpq : p - q = 2 := by omega
          right
          refine ⟨heven, hpq, h2B_eq, hzn_eq, by omega, ?_⟩
          change alphaSecond P f (n + 1) + alphaFirst P f (n + 2) =
            alphaSecond P f n + (2 - (T : ℤ))
          rw [hz1, hu2]; omega
    -- Helper: once every step from `j0` onward has `z_{L + 2j} ≠ B` (or cannot take the right branch),
    -- drift gives an immediate contradiction
    have hdrift_contra : ∀ (f : AlphaSignal) (hf : AlphaAdmissible K f) (L j0 : ℕ),
        (∀ i, f (L + 2 * i) = (T : ℤ) - (h : ℤ) ∧ f (L + 2 * i + 1) = (h : ℤ)) →
        (alphaFirst P f (L + 2 * j0) = p ∨ alphaFirst P f (L + 2 * j0) = p - (T : ℤ)) →
        (∀ d : ℕ, alphaSecond P f (L + 2 * (j0 + d)) % 2 ≠ B % 2 ∨ h % 2 ≠ 0) →
        False := by
      intro f hf L j0 htail hu0 hno_esc
      have hrun : ∀ d : ℕ,
          (alphaFirst P f (L + 2 * (j0 + d)) = p ∨ alphaFirst P f (L + 2 * (j0 + d)) = p - (T : ℤ)) ∧
          alphaSecond P f (L + 2 * (j0 + d)) = alphaSecond P f (L + 2 * j0) + (d : ℤ) * (p - q) := by
        intro d
        induction d with
        | zero => exact ⟨hu0, by simp⟩
        | succ d ih =>
          have hst := hpair_step f hf L (j0 + d) htail ih.1
          have hrew : j0 + (d + 1) = (j0 + d) + 1 := by omega
          rw [hrew]
          rcases hst with ⟨hu_n, hz_n⟩ | ⟨heven, _, _, hzB, _, _⟩
          · refine ⟨Or.inl hu_n, ?_⟩
            rw [hz_n, ih.2]; push_cast; ring
          · exfalso
            rcases hno_esc d with hpar | hne
            · exact hpar (by rw [hzB])
            · exact hne heven
      set J : ℕ := (2 * B + 1).toNat
      have hJ : (J : ℤ) = 2 * B + 1 := Int.toNat_of_nonneg (by omega)
      have hz0_lo := (abs_le.mp (hP f hf (L + 2 * j0)).2.2).1
      have hzJ_hi := (abs_le.mp (hP f hf (L + 2 * (j0 + J))).2.2).2
      have hEq := (hrun J).2
      have hmul : (J : ℤ) ≤ (J : ℤ) * (p - q) := by nlinarith
      omega
    -- Helper: build admissible signal from a prefix list `l` followed by repeating `(T - h, h)`
    have mk_sig : ∀ (l : List ℤ), (∀ k ∈ l, K k) →
        ∃ f : AlphaSignal, AlphaAdmissible K f ∧
          (∀ (j : ℕ) (hj : j < l.length), f j = l[j]) ∧
          (∀ i, f (l.length + 2 * i) = (T : ℤ) - (h : ℤ) ∧ f (l.length + 2 * i + 1) = (h : ℤ)) := by
      intro l hlK
      refine ⟨fun j => if hj : j < l.length then l[j]
          else if (j - l.length) % 2 = 0 then (T : ℤ) - (h : ℤ) else (h : ℤ), ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j < l.length
        · simp only [hj, ↓reduceDIte]
          exact hlK _ (List.getElem_mem hj)
        · simp only [hj, ↓reduceDIte]
          split_ifs
          · exact hK_hi
          · exact hK_lo
      · intro j hj; simp [hj]
      · intro i
        have h1 : ¬(l.length + 2 * i < l.length) := by omega
        have h2 : ¬(l.length + 2 * i + 1 < l.length) := by omega
        have h4 : (l.length + 2 * i + 1 - l.length) % 2 ≠ 0 := by omega
        simp [h1, h2, h4]
    -- Helper: congruence `T ∣ (l.sum - p)` implies `u_{l.length} = p ∨ u_{l.length} = p - T`
    have residue_to_init : ∀ (l : List ℤ) (f : AlphaSignal), AlphaAdmissible K f →
        (∀ (j : ℕ) (hj : j < l.length), f j = l[j]) → (T : ℤ) ∣ (l.sum - p) →
        alphaFirst P f l.length = p ∨ alphaFirst P f l.length = p - (T : ℤ) := by
      intro l f hf hpre hdiv
      obtain ⟨c, hc_eq⟩ := alphaFirst_mod_T hP l hf hpre
      rcases hdiv with ⟨d, hd⟩
      have hlt := hu_lt_T f hf l.length
      have hlo := (abs_lt.mp hlt).1
      have hhi := (abs_lt.mp hlt).2
      have hcomb : alphaFirst P f l.length = p + (T : ℤ) * (c + d) := by linarith
      set m0 : ℤ := c + d
      have hm_hi : m0 ≤ 0 := by
        by_contra hgt
        have : (T : ℤ) * 1 ≤ (T : ℤ) * m0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hm_lo : -1 ≤ m0 := by
        by_contra hlt'
        have : (T : ℤ) * m0 ≤ (T : ℤ) * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hcases : m0 = 0 ∨ m0 = -1 := by omega
      rcases hcases with h0 | h1
      · left; rw [hcomb, h0]; ring
      · right; rw [hcomb, h1]; ring
    -- Step 3: Split on `h % 2 ≠ 0` vs `h % 2 = 0` (`T` odd vs `T` even)
    by_cases hheven : h % 2 = 0
    · by_cases hTeven : T % 2 = 0
      · -- Case 2: `h` even and `T` even — swap `(k, h)` vs `(h, k)` for an odd generator `k ∈ K`
        obtain ⟨k, hkK, hkodd⟩ := exists_odd_generator hTeven hgen
        obtain ⟨w, hwK, hwdiv⟩ := hgen (p - k - (h : ℤ))
        set l₁ : List ℤ := k :: (h : ℤ) :: w
        set l₂ : List ℤ := (h : ℤ) :: k :: w
        have hl1K : ∀ x ∈ l₁, K x := by
          intro x hx
          simp only [l₁, List.mem_cons] at hx
          rcases hx with rfl | rfl | hw'
          · exact hkK
          · exact hK_lo
          · exact hwK x hw'
        have hl2K : ∀ x ∈ l₂, K x := by
          intro x hx
          simp only [l₂, List.mem_cons] at hx
          rcases hx with rfl | rfl | hw'
          · exact hK_lo
          · exact hkK
          · exact hwK x hw'
        have hlen : l₁.length = l₂.length := by simp [l₁, l₂]
        have hdiv1 : (T : ℤ) ∣ (l₁.sum - p) := by
          have : l₁.sum - p = w.sum - (p - k - (h : ℤ)) := by simp [l₁]; ring
          rw [this]; exact hwdiv
        have hdiv2 : (T : ℤ) ∣ (l₂.sum - p) := by
          have : l₂.sum - p = w.sum - (p - k - (h : ℤ)) := by simp [l₂]; ring
          rw [this]; exact hwdiv
        obtain ⟨f₁, hf1, hpre1, htail1⟩ := mk_sig l₁ hl1K
        obtain ⟨f₂, hf2, hpre2, htail2⟩ := mk_sig l₂ hl2K
        -- Show `z_{l₁.length}` for `f₁` and `f₂` have opposite parity
        have hdiff_par : ∀ t ≤ l₁.length,
            (alphaFirst P f₁ t - alphaFirst P f₂ t) % 2 = if t = 1 then 1 else 0 := by
          intro t ht
          rw [alphaFirst_mod_two_even hTeven hP hf1 hf2 t]
          have hf10 : f₁ 0 = k := hpre1 0 (by simp [l₁])
          have hf20 : f₂ 0 = (h : ℤ) := hpre2 0 (by simp [l₂])
          have hf11 : f₁ 1 = (h : ℤ) := hpre1 1 (by simp [l₁])
          have hf21 : f₂ 1 = k := hpre2 1 (by simp [l₂])
          cases t with
          | zero => simp
          | succ t =>
            cases t with
            | zero =>
              simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
                List.foldl_nil, zero_add, hf10, hf20, ↓reduceIte]
              omega
            | succ t =>
              -- For `t + 2 ≥ 2`, the foldl over `0..t+1` is `0` because indices 0,1 cancel and `≥2` agree
              have hsum0 : (List.range (t + 2)).foldl (fun acc j => acc + (f₁ j - f₂ j)) 0 = 0 := by
                induction t with
                | zero =>
                  have hr2 : List.range 2 = [0, 1] := rfl
                  rw [hr2]
                  simp only [List.foldl_cons, List.foldl_nil, hf10, hf20, hf11, hf21]
                  ring
                | succ t iht =>
                  rw [List.range_succ, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  rw [iht (by omega)]
                  have hlt1 : t + 2 < l₁.length := by omega
                  have hlt2 : t + 2 < l₂.length := by omega
                  have heq : f₁ (t + 2) = f₂ (t + 2) := by
                    rw [hpre1 (t + 2) hlt1, hpre2 (t + 2) hlt2]
                    simp [l₁, l₂]
                  rw [heq]; ring
              rw [hsum0]
              simp
        have hz_opp : (alphaSecond P f₁ l₁.length - alphaSecond P f₂ l₁.length) % 2 = 1 := by
          suffices haux : ∀ t ≤ l₁.length,
              (alphaSecond P f₁ t - alphaSecond P f₂ t) % 2 = if 1 ≤ t then 1 else 0 by
            have h1le : 1 ≤ l₁.length := by simp [l₁]
            simpa [h1le] using haux l₁.length (le_refl _)
          intro t ht
          induction t with
          | zero => simp [alphaSecond]
          | succ t ih =>
            have hprev := ih (by omega)
            have hu := hdiff_par (t + 1) ht
            simp only [alphaSecond]
            by_cases ht0 : t = 0
            · subst ht0
              simp at hprev hu ⊢
              omega
            · have h1le : 1 ≤ t := by omega
              have h1le' : 1 ≤ t + 1 := by omega
              simp [h1le, h1le'] at hprev hu ⊢
              omega
        -- Helper: for even `T`, `h` even, if `z_L % 2 ≠ B % 2` then `z_{L + 2d} % 2 ≠ B % 2` forever
        have heven_lock : ∀ (f : AlphaSignal) (hf : AlphaAdmissible K f) (L : ℕ),
            (∀ i, f (L + 2 * i) = (T : ℤ) - (h : ℤ) ∧ f (L + 2 * i + 1) = (h : ℤ)) →
            (alphaFirst P f L = p ∨ alphaFirst P f L = p - (T : ℤ)) →
            alphaSecond P f L % 2 ≠ B % 2 → False := by
          intro f hf L htail huL hzpar
          have hinv : ∀ d : ℕ,
              (alphaFirst P f (L + 2 * d) = p ∨ alphaFirst P f (L + 2 * d) = p - (T : ℤ)) ∧
              alphaSecond P f (L + 2 * d) % 2 ≠ B % 2 := by
            intro d
            induction d with
            | zero => exact ⟨huL, hzpar⟩
            | succ d ih =>
              rcases hpair_step f hf L d htail ih.1 with ⟨hu_n, hz_n⟩ | ⟨_, _, _, hzB, _, _⟩
              · refine ⟨Or.inl hu_n, ?_⟩
                rw [hz_n]
                have hpq2' : p - q = 2 := by omega
                rw [hpq2']; omega
              · exfalso; exact ih.2 (by rw [hzB])
          exact hdrift_contra f hf L 0 htail huL (fun d => Or.inl (by simpa using (hinv d).2))
        by_cases hpar1 : alphaSecond P f₁ l₁.length % 2 ≠ B % 2
        · exact heven_lock f₁ hf1 l₁.length htail1 (residue_to_init l₁ f₁ hf1 hpre1 hdiv1) hpar1
        · have hpar2 : alphaSecond P f₂ l₂.length % 2 ≠ B % 2 := by
            rw [← hlen]; omega
          exact heven_lock f₂ hf2 l₂.length htail2 (residue_to_init l₂ f₂ hf2 hpre2 hdiv2) hpar2
      · -- Case 1: `h` even and `T` odd — at most one escape `(2 - T)` flips parity forever!
        obtain ⟨l, hlK, hldiv⟩ := hgen p
        obtain ⟨f, hf, hpre, htail⟩ := mk_sig l hlK
        have huL := residue_to_init l f hf hpre hldiv
        -- Either no escape ever occurs, or a first escape occurs at some `j0`
        by_cases hesc : ∃ j : ℕ,
            (alphaFirst P f (l.length + 2 * j) = p ∨
              alphaFirst P f (l.length + 2 * j) = p - (T : ℤ)) ∧
            alphaSecond P f (l.length + 2 * (j + 1)) =
              alphaSecond P f (l.length + 2 * j) + (2 - (T : ℤ)) ∧
            alphaSecond P f (l.length + 2 * j) = B ∧
            alphaFirst P f (l.length + 2 * (j + 1)) = p - (T : ℤ)
        · rcases hesc with ⟨j0, _, hz_esc, hzB, hu_esc⟩
          -- From `j0 + 1` onward, parity is locked opposite to `B % 2`!
          have hpar_start : alphaSecond P f (l.length + 2 * (j0 + 1)) % 2 ≠ B % 2 := by
            rw [hz_esc, hzB]; omega
          have hinv : ∀ d : ℕ,
              (alphaFirst P f (l.length + 2 * ((j0 + 1) + d)) = p ∨
                alphaFirst P f (l.length + 2 * ((j0 + 1) + d)) = p - (T : ℤ)) ∧
              alphaSecond P f (l.length + 2 * ((j0 + 1) + d)) % 2 ≠ B % 2 := by
            intro d
            induction d with
            | zero => exact ⟨Or.inr hu_esc, hpar_start⟩
            | succ d ih =>
              have hrew : (j0 + 1) + (d + 1) = ((j0 + 1) + d) + 1 := by omega
              rw [hrew]
              rcases hpair_step f hf l.length ((j0 + 1) + d) htail ih.1 with
                ⟨hu_n, hz_n⟩ | ⟨_, _, _, hzB', _, _⟩
              · refine ⟨Or.inl hu_n, ?_⟩
                rw [hz_n]
                have hpq2' : p - q = 2 := by omega
                rw [hpq2']; omega
              · exfalso; exact ih.2 (by rw [hzB'])
          exact hdrift_contra f hf l.length (j0 + 1) htail (Or.inr hu_esc)
            (fun d => Or.inl (hinv d).2)
        · -- No escape ever occurs: pure `+2` drift from `j = 0`!
          have hrun : ∀ j : ℕ,
              (alphaFirst P f (l.length + 2 * j) = p ∨
                alphaFirst P f (l.length + 2 * j) = p - (T : ℤ)) ∧
              alphaSecond P f (l.length + 2 * j) = alphaSecond P f l.length + (j : ℤ) * (p - q) := by
            intro j
            induction j with
            | zero => exact ⟨huL, by simp⟩
            | succ j ih =>
              rcases hpair_step f hf l.length j htail ih.1 with
                ⟨hu_n, hz_n⟩ | ⟨_, _, _, hzB, hu_e, hz_e⟩
              · refine ⟨Or.inl hu_n, ?_⟩
                rw [hz_n, ih.2]; push_cast; ring
              · exfalso; exact hesc ⟨j, ih.1, hz_e, hzB, hu_e⟩
          set J : ℕ := (2 * B + 1).toNat
          have hJ : (J : ℤ) = 2 * B + 1 := Int.toNat_of_nonneg (by omega)
          have hz0_lo := (abs_le.mp (hP f hf l.length).2.2).1
          have hzJ_hi := (abs_le.mp (hP f hf (l.length + 2 * J)).2.2).2
          have hEq := (hrun J).2
          have hmul : (J : ℤ) ≤ (J : ℤ) * (p - q) := by nlinarith
          omega
    · -- `h` odd: no parity escape possible at all!
      obtain ⟨l, hlK, hldiv⟩ := hgen p
      obtain ⟨f, hf, hpre, htail⟩ := mk_sig l hlK
      have huL := residue_to_init l f hf hpre hldiv
      exact hdrift_contra f hf l.length 0 htail huL (fun _ => Or.inr hheven)
  · -- Sufficiency: `alphaOptA T h ≤ A ∧ alphaOptB T h ≤ B → AlphaFeasible T K A B`
    rintro ⟨hA, hB⟩
    obtain ⟨P, hc, _, hP⟩ := alpha_linear_optimal_verified T h K hh h2h hK_bnd
    refine ⟨P, hc, fun f hf n => ?_⟩
    obtain ⟨hw, hu, hz⟩ := hP f hf n
    exact ⟨hw, le_trans hu hA, le_trans hz hB⟩

end ShannonInvestigations.AlphabetRounding
