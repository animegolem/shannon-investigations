import ShannonInvestigations.Statements.GridRoundingStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof: Exact Finite-Grid Causal Second-Order Sign Rounding

Machine-checked proof in pure integer arithmetic (`ℤ`) of both public propositions in
`ShannonInvestigations.Statements.GridRoundingStatement`:
- `grid_linear_optimal_verified : GridLinearOptimalProp`
- `grid_region_verified : GridRegionProp`

Covers every scaled integer grid `1 ≤ m < N` (`h = N - m`, `p = ⌊h/2⌋ + 1`, `r = 2N - p`,
`B = ⌊(p + Φ_h(r))/2⌋`), including the integer chord convexity bound, exterior-regime strictness,
causal braking inequalities, even-length preparation, and the even-`h` parity escape elimination.
-/

namespace ShannonInvestigations.GridRounding

/-! ## Section 1: Pure-Integer Properties of the Braking Sum `phi` -/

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

/-- Discrete integer convexity (chord inequality) for `phi h` on `[p, r]`. -/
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

/-! ## Section 2: Upper Bound via the Single-Comparison Linear Selector -/

private def runLinear (N m : ℕ) (f : GridSignal) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let st := runLinear N m f n
    let w := chooseGridLinear N m st.1 st.2 (f n)
    let u' := st.1 + w - f n
    (u', st.2 + u')

private def linearPolicy (N m : ℕ) : GridPolicy :=
  fun f n =>
    let st := runLinear N m f n
    chooseGridLinear N m st.1 st.2 (f n)

private lemma runLinear_causal (N m : ℕ) (f g : GridSignal) (n : ℕ)
    (hfg : ∀ j < n, f j = g j) : runLinear N m f n = runLinear N m g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runLinear]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (by omega)]

private lemma linearPolicy_causal (N m : ℕ) : GridCausal (linearPolicy N m) := by
  intro f g n hfg
  simp only [linearPolicy]
  rw [runLinear_causal N m f g n (fun j hj => hfg j (by omega)), hfg n (le_refl n)]

private lemma gridFirst_second_linearPolicy (N m : ℕ) (f : GridSignal) (n : ℕ) :
    (gridFirst (linearPolicy N m) f n, gridSecond (linearPolicy N m) f n) =
      runLinear N m f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : gridFirst (linearPolicy N m) f n = (runLinear N m f n).1 := congrArg Prod.fst ih
    have h2 : gridSecond (linearPolicy N m) f n = (runLinear N m f n).2 := congrArg Prod.snd ih
    simp only [gridFirst, gridSecond, runLinear, linearPolicy, h1, h2]

private lemma linearPolicy_mem_pm (N m : ℕ) (f : GridSignal) (n : ℕ) :
    linearPolicy N m f n = (N : ℤ) ∨ linearPolicy N m f n = -(N : ℤ) := by
  simp only [linearPolicy, chooseGridLinear]
  split_ifs
  · left; rfl
  · right; rfl

/-- Five-inequality safe invariant region for the scaled finite grid `(N, m)`. -/
private def Safe (N m : ℕ) (u z : ℤ) : Prop :=
  let h := N - m
  let r := gridOptA N m
  let B := gridOptB N m
  |u| ≤ r ∧ |z| ≤ B ∧ |z - u| ≤ B ∧
    z + phi h (u - (h : ℤ)) ≤ B ∧ -z + phi h (-u - (h : ℤ)) ≤ B

private lemma grid_params {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N) :
    let h := N - m
    let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    let r : ℤ := gridOptA N m
    let B : ℤ := gridOptB N m
    0 < h ∧ 1 ≤ p ∧ p ≤ (h : ℤ) ∧ (h : ℤ) < (N : ℤ) ∧ 1 ≤ (N : ℤ) - p ∧
      (h : ℤ) < r ∧ r < phi h r ∧ 0 ≤ B ∧ 2 * B ≤ p + phi h r ∧ p + phi h r ≤ 2 * B + 1 := by
  intro h p r B
  have hh : 0 < h := by omega
  have hp1 : 1 ≤ p := by omega
  have hph : p ≤ (h : ℤ) := by omega
  have hhN : (h : ℤ) < (N : ℤ) := by omega
  have hNp : 1 ≤ (N : ℤ) - p := by omega
  have hr : r = 2 * (N : ℤ) - p := rfl
  have hhr : (h : ℤ) < r := by omega
  have hphir : r < phi h r := by
    rw [phi_pos hh (by omega)]
    have hrem : 0 < r - (h : ℤ) := by omega
    rw [phi_pos hh hrem]
    have hnn := phi_nonneg h (r - (h : ℤ) - (h : ℤ))
    omega
  have hB : B = (p + phi h r) / 2 := rfl
  refine ⟨hh, hp1, hph, hhN, hNp, hhr, hphir, ?_, ?_, ?_⟩ <;> omega

private lemma safe_init {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N) : Safe N m 0 0 := by
  obtain ⟨hh, hp1, hph, hhN, hNp, hhr, hphir, hB0, _, _⟩ := grid_params hm hmn
  unfold Safe
  simp only [abs_zero, sub_zero, neg_zero, zero_sub, zero_add]
  rw [phi_nonpos (N - m) (by omega)]
  refine ⟨by omega, hB0, hB0, hB0, hB0⟩

private lemma safe_landing {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N)
    {z a : ℤ} (hz : |z| ≤ gridOptB N m)
    (ha : |a| ≤ gridOptA N m)
    (hpos : z + phi (N - m) a ≤ gridOptB N m)
    (hneg : -z + phi (N - m) (-a) ≤ gridOptB N m) :
    Safe N m a (z + a) := by
  obtain ⟨hh, _, _, _, _, _, _, _, _, _⟩ := grid_params hm hmn
  have hup := phi_unfold hh a
  have hun := phi_unfold hh (-a)
  have hnn1 := phi_nonneg (N - m) (a - ((N - m : ℕ) : ℤ))
  have hnn2 := phi_nonneg (N - m) (-a - ((N - m : ℕ) : ℤ))
  have hmax1 : a ≤ max a 0 := le_max_left a 0
  have hmax2 : -a ≤ max (-a) 0 := le_max_left (-a) 0
  have hzlo : -gridOptB N m ≤ z := (abs_le.mp hz).1
  have hzhi : z ≤ gridOptB N m := (abs_le.mp hz).2
  unfold Safe
  refine ⟨ha, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hrew : z + a - a = z := by ring
    rw [hrew]; exact hz
  · linarith
  · linarith

private lemma safe_step {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N)
    {u z x : ℤ} (hs : Safe N m u z) (hx : |x| ≤ (m : ℤ)) :
    let w := chooseGridLinear N m u z x
    let u' := u + w - x
    Safe N m u' (z + u') := by
  obtain ⟨hh, hp1, hph, hhN, hNp, hhr, hphir, hB0, hB_lo, hB_hi⟩ := grid_params hm hmn
  set h := N - m
  set p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  set r : ℤ := gridOptA N m
  set B : ℤ := gridOptB N m
  have hr_eq : r = 2 * (N : ℤ) - p := rfl
  have hh_eq : (h : ℤ) = (N : ℤ) - (m : ℤ) := by omega
  rcases hs with ⟨hu_abs, hz_abs, hzu_abs, hbr_pos_raw, hbr_neg_raw⟩
  have hbr_pos : z + phi h (u - (h : ℤ)) ≤ B := hbr_pos_raw
  have hbr_neg : -z + phi h (-u - (h : ℤ)) ≤ B := hbr_neg_raw
  have hu_lo : -r ≤ u := (abs_le.mp hu_abs).1
  have hu_hi : u ≤ r := (abs_le.mp hu_abs).2
  have hzu_lo : -B ≤ z - u := (abs_le.mp hzu_abs).1
  have hzu_hi : z - u ≤ B := (abs_le.mp hzu_abs).2
  have hx_lo : -(m : ℤ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ (m : ℤ) := (abs_le.mp hx).2
  set v : ℤ := u - x
  have hphi_p : phi h p = p := phi_le_h hh (by omega) hph
  -- Three regimes for `v = u - x`
  by_cases hv_hi : (N : ℤ) - p < v
  · -- Positive exterior: `v ≥ N - p + 1`, forced `w = -N`
    have hu_ge : p - 1 ≤ u := by omega
    have hz_ge : -B + (p - 1) ≤ z := by omega
    have hscore_pos : 0 < 2 * ((N : ℤ) - p) * z + (phi h r - p) * v := by
      have h1 : 2 * ((N : ℤ) - p) * (-B + (p - 1)) ≤ 2 * ((N : ℤ) - p) * z :=
        mul_le_mul_of_nonneg_left hz_ge (by omega)
      have h2 : (phi h r - p) * ((N : ℤ) - p + 1) ≤ (phi h r - p) * v :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3 : 2 * ((N : ℤ) - p) * (-B + (p - 1)) + (phi h r - p) * ((N : ℤ) - p + 1) =
          ((N : ℤ) - p) * (p + phi h r - 2 * B) + (phi h r - (2 * (N : ℤ) - p)) := by ring
      have h4 : 0 ≤ ((N : ℤ) - p) * (p + phi h r - 2 * B) :=
        mul_nonneg (by omega) (by omega)
      linarith
    have hw : chooseGridLinear N m u z x = -(N : ℤ) := by
      unfold chooseGridLinear
      change (if 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0 then (N : ℤ) else -(N : ℤ)) = -(N : ℤ)
      have hnot : ¬(2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0) := by omega
      simp [hnot]
    dsimp only
    rw [hw]
    have ha_eq : u + -(N : ℤ) - x = v - (N : ℤ) := by ring
    rw [ha_eq]
    refine safe_landing hm hmn hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
    · change z + phi h (v - (N : ℤ)) ≤ B
      have hle : v - (N : ℤ) ≤ u - (h : ℤ) := by omega
      have := phi_mono hh hle
      omega
    · change -z + phi h (-(v - (N : ℤ))) ≤ B
      have hnv_le : -(v - (N : ℤ)) ≤ p - 1 := by omega
      have hphi_nv : phi h (-(v - (N : ℤ))) ≤ p - 1 := by
        by_cases hnv0 : 0 ≤ -(v - (N : ℤ))
        · rw [phi_le_h hh hnv0 (by omega)]; exact hnv_le
        · rw [phi_nonpos h (by omega)]; omega
      omega
  · by_cases hv_lo : v < -((N : ℤ) - p)
    · -- Negative exterior: `v ≤ -(N - p + 1)`, forced `w = +N`
      have hu_le : u ≤ -(p - 1) := by omega
      have hz_le : z ≤ B - (p - 1) := by omega
      have hscore_neg : 2 * ((N : ℤ) - p) * z + (phi h r - p) * v < 0 := by
        have h1 : 2 * ((N : ℤ) - p) * z ≤ 2 * ((N : ℤ) - p) * (B - (p - 1)) :=
          mul_le_mul_of_nonneg_left hz_le (by omega)
        have h2 : (phi h r - p) * v ≤ (phi h r - p) * (-((N : ℤ) - p + 1)) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : 2 * ((N : ℤ) - p) * (B - (p - 1)) + (phi h r - p) * (-((N : ℤ) - p + 1)) =
            -(((N : ℤ) - p) * (p + phi h r - 2 * B) + (phi h r - (2 * (N : ℤ) - p))) := by ring
        have h4 : 0 ≤ ((N : ℤ) - p) * (p + phi h r - 2 * B) :=
          mul_nonneg (by omega) (by omega)
        linarith
      have hw : chooseGridLinear N m u z x = (N : ℤ) := by
        unfold chooseGridLinear
        change (if 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0 then (N : ℤ) else -(N : ℤ)) = (N : ℤ)
        have hle0 : 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0 := by omega
        simp [hle0]
      dsimp only
      rw [hw]
      have ha_eq : u + (N : ℤ) - x = v + (N : ℤ) := by ring
      rw [ha_eq]
      refine safe_landing hm hmn hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
      · change z + phi h (v + (N : ℤ)) ≤ B
        have hnv_le : v + (N : ℤ) ≤ p - 1 := by omega
        have hphi_nv : phi h (v + (N : ℤ)) ≤ p - 1 := by
          by_cases hnv0 : 0 ≤ v + (N : ℤ)
          · rw [phi_le_h hh hnv0 (by omega)]; exact hnv_le
          · rw [phi_nonpos h (by omega)]; omega
        omega
      · change -z + phi h (-(v + (N : ℤ))) ≤ B
        have hle : -(v + (N : ℤ)) ≤ -u - (h : ℤ) := by omega
        have := phi_mono hh hle
        omega
    · -- Interior regime: `|v| ≤ N - p`
      by_cases hsc : 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0
      · have hw : chooseGridLinear N m u z x = (N : ℤ) := by
          unfold chooseGridLinear
          change (if 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0 then (N : ℤ) else -(N : ℤ)) = (N : ℤ)
          simp [hsc]
        dsimp only
        rw [hw]
        have ha_eq : u + (N : ℤ) - x = (N : ℤ) + v := by ring
        rw [ha_eq]
        have hch := phi_chord hh (p := p) (x := (N : ℤ) + v) (r := r) (by omega) (by omega)
        rw [hphi_p] at hch
        have hch_id : (r - ((N : ℤ) + v)) * p + (((N : ℤ) + v) - p) * phi h r =
            ((N : ℤ) - p) * (p + phi h r) + (phi h r - p) * v := by rw [hr_eq]; ring
        have hrp_id : r - p = 2 * ((N : ℤ) - p) := by rw [hr_eq]; ring
        rw [hrp_id, hch_id] at hch
        have hprod : ((N : ℤ) - p) * (2 * (z + phi h ((N : ℤ) + v))) ≤
            ((N : ℤ) - p) * (p + phi h r) := by linarith
        have hbound2 : 2 * (z + phi h ((N : ℤ) + v)) ≤ p + phi h r :=
          le_of_mul_le_mul_left hprod (by omega)
        refine safe_landing hm hmn hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
        · change z + phi h ((N : ℤ) + v) ≤ B
          omega
        · change -z + phi h (-((N : ℤ) + v)) ≤ B
          have hle : -((N : ℤ) + v) ≤ -u - (h : ℤ) := by omega
          have := phi_mono hh hle
          omega
      · have hw : chooseGridLinear N m u z x = -(N : ℤ) := by
          unfold chooseGridLinear
          change (if 2 * ((N : ℤ) - p) * z + (phi h r - p) * v ≤ 0 then (N : ℤ) else -(N : ℤ)) = -(N : ℤ)
          simp [hsc]
        dsimp only
        rw [hw]
        have ha_eq : u + -(N : ℤ) - x = v - (N : ℤ) := by ring
        rw [ha_eq]
        have hch := phi_chord hh (p := p) (x := (N : ℤ) - v) (r := r) (by omega) (by omega)
        rw [hphi_p] at hch
        have hch_id : (r - ((N : ℤ) - v)) * p + (((N : ℤ) - v) - p) * phi h r =
            ((N : ℤ) - p) * (p + phi h r) - (phi h r - p) * v := by rw [hr_eq]; ring
        have hrp_id : r - p = 2 * ((N : ℤ) - p) := by rw [hr_eq]; ring
        rw [hrp_id, hch_id] at hch
        have hneg_eq : -(v - (N : ℤ)) = (N : ℤ) - v := by ring
        have hprod : ((N : ℤ) - p) * (2 * (-z + phi h ((N : ℤ) - v))) ≤
            ((N : ℤ) - p) * (p + phi h r) := by linarith
        have hbound2 : 2 * (-z + phi h ((N : ℤ) - v)) ≤ p + phi h r :=
          le_of_mul_le_mul_left hprod (by omega)
        refine safe_landing hm hmn hz_abs (abs_le.mpr ⟨by omega, by omega⟩) ?_ ?_
        · change z + phi h (v - (N : ℤ)) ≤ B
          have hle : v - (N : ℤ) ≤ u - (h : ℤ) := by omega
          have := phi_mono hh hle
          omega
        · change -z + phi h (-(v - (N : ℤ))) ≤ B
          rw [hneg_eq]; omega

/-- Explicit linear selector attains the exact optimal pair `(gridOptA, gridOptB)`. -/
theorem grid_linear_optimal_verified : GridLinearOptimalProp := by
  intro N m hm hmn
  refine ⟨linearPolicy N m, linearPolicy_causal N m, ?_, ?_⟩
  · intro f n
    have hpair := gridFirst_second_linearPolicy N m f n
    have h1 : gridFirst (linearPolicy N m) f n = (runLinear N m f n).1 := congrArg Prod.fst hpair
    have h2 : gridSecond (linearPolicy N m) f n = (runLinear N m f n).2 := congrArg Prod.snd hpair
    simp only [linearPolicy, h1, h2]
  · intro f hf n
    have hsafe : Safe N m (runLinear N m f n).1 (runLinear N m f n).2 := by
      induction n with
      | zero => exact safe_init hm hmn
      | succ n ih => exact safe_step hm hmn ih (hf n)
    have hpair := gridFirst_second_linearPolicy N m f n
    have h1 : gridFirst (linearPolicy N m) f n = (runLinear N m f n).1 := congrArg Prod.fst hpair
    have h2 : gridSecond (linearPolicy N m) f n = (runLinear N m f n).2 := congrArg Prod.snd hpair
    rw [h1, h2]
    exact ⟨linearPolicy_mem_pm N m f n, hsafe.1, hsafe.2.1⟩

/-! ## Section 3: Lower Bound via Causal Braking, Preparation, & Even-`h` Parity Step -/

private lemma causal_first_second {P : GridPolicy} (hc : GridCausal P) {f g : GridSignal}
    (n : ℕ) (hfg : ∀ j < n, f j = g j) :
    gridFirst P f n = gridFirst P g n ∧ gridSecond P f n = gridSecond P g n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih (fun j hj => hfg j (by omega)) with ⟨h1, h2⟩
    have hp : P f n = P g n := hc f g n (fun j hj => hfg j (by omega))
    have hfn : f n = g n := hfg n (by omega)
    refine ⟨?_, ?_⟩
    · simp only [gridFirst, h1, hp, hfn]
    · simp only [gridSecond, gridFirst, h1, h2, hp, hfn]

private lemma prev_second_bound {N m : ℕ} {A B : ℤ} {P : GridPolicy}
    (hP : ∀ f, GridAdmissible m f → ∀ n, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B)
    {f : GridSignal} (hf : GridAdmissible m f) (n : ℕ) :
    |gridSecond P f n - gridFirst P f n| ≤ B := by
  cases n with
  | zero =>
    simpa [gridFirst, gridSecond] using (hP f hf 0).2.2
  | succ n =>
    have hrew : gridSecond P f (n + 1) - gridFirst P f (n + 1) = gridSecond P f n := by
      simp [gridSecond]
    rw [hrew]
    exact (hP f hf n).2.2

private lemma braking_pos {N m : ℕ} (hmn : m < N) {A B : ℤ} {P : GridPolicy}
    (hc : GridCausal P)
    (hP : ∀ f, GridAdmissible m f → ∀ n, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B)
    {f : GridSignal} (hf : GridAdmissible m f) (n : ℕ) :
    gridSecond P f n - gridFirst P f n + phi (N - m) (gridFirst P f n) ≤ B := by
  set h := N - m
  have hh : 0 < h := by omega
  have hh_eq : (h : ℤ) = (N : ℤ) - (m : ℤ) := by omega
  -- Define braking continuation `g` agreeing with `f` before `n` and `-m` from `n` onward
  set g : GridSignal := fun k => if k < n then f k else -(m : ℤ)
  have hg : GridAdmissible m g := by
    intro k
    dsimp [g]
    split_ifs
    · exact hf k
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)]
  have hagree := causal_first_second hc n (f := f) (g := g) (fun j hj => by simp [g, hj])
  rw [hagree.1, hagree.2]
  -- Prove by strong induction on `v.toNat` that for every `k ≥ n` with `v ≤ u_k`,
  -- `z_k - u_k + phi h v ≤ B`
  suffices hgen : ∀ (v : ℤ) (k : ℕ), n ≤ k → v ≤ gridFirst P g k →
      gridSecond P g k - gridFirst P g k + phi h v ≤ B by
    exact hgen (gridFirst P g n) n (le_refl n) (le_refl _)
  intro v
  induction hn : v.toNat using Nat.strong_induction_on generalizing v with
  | h t ih =>
    intro k hnk hvu
    by_cases hv : 0 < v
    · rw [phi_pos hh hv]
      have hgk : g k = -(m : ℤ) := by
        have hnot : ¬(k < n) := by omega
        simp [g, hnot]
      have hwk := (hP g hg k).1
      have hu_next : gridFirst P g (k + 1) ≥ gridFirst P g k - (h : ℤ) := by
        simp only [gridFirst, hgk]
        rcases hwk with hw | hw <;> omega
      have hlt : (v - (h : ℤ)).toNat < t := by omega
      have hrec := ih _ hlt (v - (h : ℤ)) rfl (k + 1) (by omega) (by omega)
      have hprev : gridSecond P g (k + 1) - gridFirst P g (k + 1) = gridSecond P g k := by
        simp [gridSecond]
      rw [hprev] at hrec
      omega
    · rw [phi_nonpos h (by omega)]
      have hprev := prev_second_bound hP hg k
      have := (abs_le.mp hprev).2
      omega

private lemma braking_neg {N m : ℕ} (hmn : m < N) {A B : ℤ} {P : GridPolicy}
    (hc : GridCausal P)
    (hP : ∀ f, GridAdmissible m f → ∀ n, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B)
    {f : GridSignal} (hf : GridAdmissible m f) (n : ℕ) :
    -(gridSecond P f n - gridFirst P f n) + phi (N - m) (-gridFirst P f n) ≤ B := by
  set h := N - m
  have hh : 0 < h := by omega
  have hh_eq : (h : ℤ) = (N : ℤ) - (m : ℤ) := by omega
  set g : GridSignal := fun k => if k < n then f k else (m : ℤ)
  have hg : GridAdmissible m g := by
    intro k
    dsimp [g]
    split_ifs
    · exact hf k
    · rw [abs_of_nonneg (Int.natCast_nonneg m)]
  have hagree := causal_first_second hc n (f := f) (g := g) (fun j hj => by simp [g, hj])
  rw [hagree.1, hagree.2]
  suffices hgen : ∀ (v : ℤ) (k : ℕ), n ≤ k → v ≤ -gridFirst P g k →
      -(gridSecond P g k - gridFirst P g k) + phi h v ≤ B by
    exact hgen (-gridFirst P g n) n (le_refl n) (le_refl _)
  intro v
  induction hn : v.toNat using Nat.strong_induction_on generalizing v with
  | h t ih =>
    intro k hnk hvu
    by_cases hv : 0 < v
    · rw [phi_pos hh hv]
      have hgk : g k = (m : ℤ) := by
        have hnot : ¬(k < n) := by omega
        simp [g, hnot]
      have hwk := (hP g hg k).1
      have hu_next : -gridFirst P g (k + 1) ≥ -gridFirst P g k - (h : ℤ) := by
        simp only [gridFirst, hgk]
        rcases hwk with hw | hw <;> omega
      have hlt : (v - (h : ℤ)).toNat < t := by omega
      have hrec := ih _ hlt (v - (h : ℤ)) rfl (k + 1) (by omega) (by omega)
      have hprev : gridSecond P g (k + 1) - gridFirst P g (k + 1) = gridSecond P g k := by
        simp [gridSecond]
      rw [hprev] at hrec
      omega
    · rw [phi_nonpos h (by omega)]
      have hprev := prev_second_bound hP hg k
      have := (abs_le.mp hprev).1
      omega

private lemma phi_two_N_ge {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N) :
    let h := N - m
    let p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    p + phi h (gridOptA N m) ≤ phi h (2 * (N : ℤ)) := by
  obtain ⟨hh, hp1, hph, hhN, hNp, hhr, _, _, _, _⟩ := grid_params hm hmn
  dsimp only
  have hr_pos : 0 < gridOptA N m := by omega
  have hr_eq : gridOptA N m = 2 * (N : ℤ) - (((N - m) / 2 + 1 : ℕ) : ℤ) := rfl
  rw [phi_pos hh (by omega : (0 : ℤ) < 2 * (N : ℤ)), phi_pos hh hr_pos]
  have hmono : phi (N - m) (gridOptA N m - ((N - m : ℕ) : ℤ)) ≤
      phi (N - m) (2 * (N : ℤ) - ((N - m : ℕ) : ℤ)) :=
    phi_mono hh (by omega)
  omega

/-- Preparation prefix mod `2N`: after `2k` steps, `u_{2k} ≡ -∑_{j < 2k} f_j [mod 2N]`. -/
private lemma even_step_mod_two_N {N m : ℕ} {A B : ℤ} {P : GridPolicy}
    (hP : ∀ f, GridAdmissible m f → ∀ n, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B)
    {f : GridSignal} (hf : GridAdmissible m f) (k : ℕ) :
    ∃ c : ℤ, gridFirst P f (2 * k) = 2 * (N : ℤ) * c -
      (List.range (2 * k)).foldl (fun acc j => acc + f j) 0 := by
  -- Prove simpler explicit sum helper
  suffices hsum : ∀ j : ℕ, ∃ c : ℤ,
      gridFirst P f (2 * j) + (List.range (2 * j)).foldl (fun acc i => acc + f i) 0 =
        2 * (N : ℤ) * c by
    obtain ⟨c, hc⟩ := hsum k
    exact ⟨c, by omega⟩
  intro j
  have hfold : ∀ (s : ℤ) (l : List ℕ),
      l.foldl (fun acc i => acc + f i) s = s + l.foldl (fun acc i => acc + f i) 0 := by
    intro s l
    induction l generalizing s with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (s + f a), ih (f a)]
      ring
  induction j with
  | zero =>
    exact ⟨0, by simp [gridFirst]⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    have hw1 := (hP f hf (2 * j)).1
    have hw2 := (hP f hf (2 * j + 1)).1
    have hrange : List.range (2 * (j + 1)) = List.range (2 * j) ++ [2 * j, 2 * j + 1] := by
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h1, List.range_succ, List.range_succ, List.append_assoc]
      rfl
    rw [hrange, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h2 : gridFirst P f (2 * (j + 1)) =
        gridFirst P f (2 * j) + P f (2 * j) - f (2 * j) + P f (2 * j + 1) - f (2 * j + 1) := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, gridFirst, gridFirst]
    rw [h2]
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2' | h2'
    · refine ⟨c + 1, ?_⟩; linarith
    · refine ⟨c, ?_⟩; linarith
    · refine ⟨c, ?_⟩; linarith
    · refine ⟨c - 1, ?_⟩; linarith

/-- Even-`h` parity elimination: when `h = 2s`, `q = s - 1`, `p = s + 1`, and `2B = q + Φ(r)`,
the corner state `(p, B)` cannot be attained by any feasible causal policy. -/
private lemma no_even_corner {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N) {A B : ℤ} {P : GridPolicy}
    (hc : GridCausal P)
    (hP : ∀ f, GridAdmissible m f → ∀ n, (P f n = (N : ℤ) ∨ P f n = -(N : ℤ)) ∧
      |gridFirst P f n| ≤ A ∧ |gridSecond P f n| ≤ B)
    (heven : (N - m) % 2 = 0)
    (hB_tight : 2 * B = ((N - m : ℕ) : ℤ) - (((N - m) / 2 + 1 : ℕ) : ℤ) + phi (N - m) (gridOptA N m))
    {f : GridSignal} (hf : GridAdmissible m f) (n : ℕ)
    (hu : gridFirst P f n = (((N - m) / 2 + 1 : ℕ) : ℤ))
    (hz : gridSecond P f n = B) : False := by
  set h := N - m
  set s : ℤ := ((h / 2 : ℕ) : ℤ)
  set p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
  set r : ℤ := gridOptA N m
  have hh_eq : (h : ℤ) = (N : ℤ) - (m : ℤ) := by omega
  have hs_eq : (h : ℤ) = 2 * s := by omega
  have hp_eq : p = s + 1 := by omega
  have hr_eq : r = 2 * (N : ℤ) - p := rfl
  -- Extend `f` at steps `n` and `n + 1` by `-m + 1` and `m - 1`
  set g : GridSignal := fun k =>
    if k < n then f k
    else if k = n then -(m : ℤ) + 1
    else (m : ℤ) - 1
  have hg : GridAdmissible m g := by
    intro k
    dsimp [g]
    split_ifs
    · exact hf k
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · exact abs_le.mpr ⟨by omega, by omega⟩
  have hagree := causal_first_second hc n (f := f) (g := g) (fun j hj => by simp [g, hj])
  have hun : gridFirst P g n = p := by rw [← hagree.1, hu]
  have hzn : gridSecond P g n = B := by rw [← hagree.2, hz]
  have hgn : g n = -(m : ℤ) + 1 := by simp [g]
  have hgn1 : g (n + 1) = (m : ℤ) - 1 := by
    have h1 : ¬(n + 1 < n) := by omega
    simp [g, h1]
  -- Step `n`: `w_n` must be `-N`, landing at `(-s, B - s)`
  have hwn := (hP g hg n).1
  have hzn1_bnd := (abs_le.mp (hP g hg (n + 1)).2.2).2
  have hu1 : gridFirst P g (n + 1) = -s := by
    rcases hwn with hw | hw
    · exfalso
      have hz1 : gridSecond P g (n + 1) = B + (2 * (N : ℤ) - s) := by
        simp only [gridSecond, gridFirst, hun, hzn, hw, hgn]
        omega
      omega
    · simp only [gridFirst, hun, hw, hgn]
      omega
  have hz1 : gridSecond P g (n + 1) = B - s := by
    simp only [gridSecond, hzn, hu1]
    omega
  -- Step `n + 1`: `w_{n+1} = +N` lands at `z = B + 1 > B`, while `w_{n+1} = -N` violates braking
  have hwn1 := (hP g hg (n + 1)).1
  have hzn2_bnd := (abs_le.mp (hP g hg (n + 2)).2.2).2
  rcases hwn1 with hw | hw
  · have hz2 : gridSecond P g (n + 2) = B + 1 := by
      change gridSecond P g (n + 1) + (gridFirst P g (n + 1) + P g (n + 1) - g (n + 1)) = B + 1
      rw [hz1, hu1, hw, hgn1]
      omega
    omega
  · have hu2 : gridFirst P g (n + 2) = -r := by
      change gridFirst P g (n + 1) + P g (n + 1) - g (n + 1) = -r
      rw [hu1, hw, hgn1]
      omega
    have hbr : -(gridSecond P g (n + 2) - gridFirst P g (n + 2)) +
        phi h (-gridFirst P g (n + 2)) ≤ B := braking_neg hmn hc hP hg (n + 2)
    have hprev : gridSecond P g (n + 2) - gridFirst P g (n + 2) = B - s := by
      change (gridSecond P g (n + 1) + gridFirst P g (n + 2)) - gridFirst P g (n + 2) = B - s
      rw [hz1]
      ring
    rw [hprev, hu2, neg_neg] at hbr
    omega

/-- Exact simultaneous feasible region for every scaled finite grid `1 ≤ m < N`. -/
theorem grid_region_verified : GridRegionProp := by
  intro N m hm hmn A B
  constructor
  · -- Necessity: `GridFeasible N m A B → gridOptA N m ≤ A ∧ gridOptB N m ≤ B`
    rintro ⟨P, hc, hP⟩
    obtain ⟨hh, hp1, hph, hhN, hNp, hhr, hphir, hBopt0, hBopt_lo, hBopt_hi⟩ := grid_params hm hmn
    set h := N - m
    set p : ℤ := ((h / 2 + 1 : ℕ) : ℤ)
    set q : ℤ := (h : ℤ) - p
    set r : ℤ := gridOptA N m
    have hh_eq : (h : ℤ) = (N : ℤ) - (m : ℤ) := by omega
    have hr_eq : r = 2 * (N : ℤ) - p := rfl
    have hpq1 : 1 ≤ p - q := by omega
    have hpq2 : p - q ≤ 2 := by omega
    have hq0 : 0 ≤ q := by omega
    -- Proof by contradiction
    by_contra hbad
    have hcase : A < r ∨ 2 * B < p - 1 + phi h r := by
      have hnot : ¬(r ≤ A ∧ gridOptB N m ≤ B) := hbad
      have hBdef : gridOptB N m = (p + phi h r) / 2 := rfl
      omega
    -- Step 1: Every admissible trajectory obeys `|u| < 2N`
    have hu_lt_2N : ∀ f, GridAdmissible m f → ∀ n, |gridFirst P f n| < 2 * (N : ℤ) := by
      intro f hf n
      rcases hcase with hA | hB
      · have := (hP f hf n).2.1
        omega
      · have hbrp : gridSecond P f n - gridFirst P f n + phi h (gridFirst P f n) ≤ B :=
          braking_pos hmn hc hP hf n
        have hbrn : -(gridSecond P f n - gridFirst P f n) + phi h (-gridFirst P f n) ≤ B :=
          braking_neg hmn hc hP hf n
        have hprev := prev_second_bound hP hf n
        have hprev_lo := (abs_le.mp hprev).1
        have hprev_hi := (abs_le.mp hprev).2
        have h2N : p + phi h r ≤ phi h (2 * (N : ℤ)) := phi_two_N_ge hm hmn
        by_contra hge
        have hge' : 2 * (N : ℤ) ≤ gridFirst P f n ∨ 2 * (N : ℤ) ≤ -gridFirst P f n := by
          rcases le_or_gt 0 (gridFirst P f n) with h0 | h0
          · left; rw [abs_of_nonneg h0] at hge; omega
          · right; rw [abs_of_neg h0] at hge; omega
        rcases hge' with hge1 | hge2
        · have hm1 := phi_mono hh hge1
          omega
        · have hm2 := phi_mono hh hge2
          omega
    -- Step 2: Construct the even-length preparation + alternating `-m, +m` adversarial signal
    set pNat : ℕ := h / 2 + 1
    set K : ℕ := (pNat + 1) / 2
    have h2K_ge : pNat ≤ 2 * K := by omega
    set adv : GridSignal := fun j =>
      if j < 2 * K then (if j < pNat then -1 else 0)
      else if (j - 2 * K) % 2 = 0 then -(m : ℤ) else (m : ℤ)
    have hadv : GridAdmissible m adv := by
      intro j
      dsimp [adv]
      split_ifs
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · exact abs_le.mpr ⟨by omega, by omega⟩
    -- Compute the preparation sum over `List.range (2 * K)`
    have hprep_sum : (List.range (2 * K)).foldl (fun acc j => acc + adv j) 0 = -p := by
      have haux : ∀ t ≤ 2 * K, (List.range t).foldl (fun acc j => acc + adv j) 0 =
          -((min t pNat : ℕ) : ℤ) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [ih (by omega)]
          have htlt : t < 2 * K := by omega
          by_cases htp : t < pNat
          · have hadvt : adv t = -1 := by simp [adv, htlt, htp]
            rw [hadvt]
            have hm1 : min t pNat = t := by omega
            have hm2 : min (t + 1) pNat = t + 1 := by omega
            rw [hm1, hm2]; push_cast; ring
          · have hadvt : adv t = 0 := by simp [adv, htlt, htp]
            rw [hadvt]
            have hm1 : min t pNat = pNat := by omega
            have hm2 : min (t + 1) pNat = pNat := by omega
            rw [hm1, hm2]; ring
      rw [haux (2 * K) (le_refl _)]
      have hmin : min (2 * K) pNat = pNat := by omega
      rw [hmin]
    -- Therefore `u_{2K} = p ∨ u_{2K} = p - 2N`
    have hu_init : gridFirst P adv (2 * K) = p ∨ gridFirst P adv (2 * K) = p - 2 * (N : ℤ) := by
      obtain ⟨c, hc_eq⟩ := even_step_mod_two_N hP hadv K
      rw [hprep_sum] at hc_eq
      have hlt := hu_lt_2N adv hadv (2 * K)
      have hlo := (abs_lt.mp hlt).1
      have hhi := (abs_lt.mp hlt).2
      have hc_hi : c ≤ 0 := by
        by_contra hgt
        have h1 : 2 * (N : ℤ) * 1 ≤ 2 * (N : ℤ) * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hc_lo : -1 ≤ c := by
        by_contra hlt
        have h2 : 2 * (N : ℤ) * c ≤ 2 * (N : ℤ) * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hc_cases : c = 0 ∨ c = -1 := by omega
      rcases hc_cases with rfl | rfl
      · left; omega
      · right; omega
    -- Helper: one two-step cycle from `u_{2K + 2j} ∈ {p, p - 2N}` forces `u_{2K+2j+2} = p`
    -- and increases `z` by `p - q ≥ 1`
    have hcycle : ∀ j : ℕ,
        (gridFirst P adv (2 * K + 2 * j) = p ∨
          gridFirst P adv (2 * K + 2 * j) = p - 2 * (N : ℤ)) →
        gridFirst P adv (2 * K + 2 * (j + 1)) = p ∧
          gridSecond P adv (2 * K + 2 * (j + 1)) =
            gridSecond P adv (2 * K + 2 * j) + (p - q) := by
      intro j hj_u
      set n := 2 * K + 2 * j
      have hadv1 : adv n = -(m : ℤ) := by
        have h1 : ¬(n < 2 * K) := by omega
        have h2 : (n - 2 * K) % 2 = 0 := by omega
        simp [adv, h1, h2]
      have hadv2 : adv (n + 1) = (m : ℤ) := by
        have h1 : ¬(n + 1 < 2 * K) := by omega
        have h2 : (n + 1 - 2 * K) % 2 ≠ 0 := by omega
        simp [adv, h1, h2]
      -- Step `n` (`adv n = -m`): must land at `u_{n+1} = -q`
      have hwn := (hP adv hadv n).1
      have hu1 : gridFirst P adv (n + 1) = -q := by
        rcases hj_u with hup | hup2N
        · rcases hwn with hw | hw
          · exfalso
            have hu1_eq : gridFirst P adv (n + 1) = 2 * (N : ℤ) - q := by
              simp only [gridFirst, hup, hw, hadv1]; omega
            rcases hcase with hA | hB
            · have := (abs_le.mp (hP adv hadv (n + 1)).2.1).2
              omega
            · have hbr : gridSecond P adv (n + 1) - gridFirst P adv (n + 1) +
                  phi h (gridFirst P adv (n + 1)) ≤ B := braking_pos hmn hc hP hadv (n + 1)
              have hprev : gridSecond P adv (n + 1) - gridFirst P adv (n + 1) =
                  gridSecond P adv n := by simp [gridSecond]
              have hzn_lo := (abs_le.mp (prev_second_bound hP hadv n)).1
              have hmono : phi h r ≤ phi h (2 * (N : ℤ) - q) := phi_mono hh (by omega)
              rw [hprev, hu1_eq] at hbr
              omega
          · simp only [gridFirst, hup, hw, hadv1]; omega
        · rcases hwn with hw | hw
          · simp only [gridFirst, hup2N, hw, hadv1]; omega
          · exfalso
            have hu1_eq : gridFirst P adv (n + 1) = -2 * (N : ℤ) - q := by
              simp only [gridFirst, hup2N, hw, hadv1]; omega
            have hlt := hu_lt_2N adv hadv (n + 1)
            have hlo := (abs_lt.mp hlt).1
            omega
      have hz1 : gridSecond P adv (n + 1) = gridSecond P adv n - q := by
        simp only [gridSecond, hu1]; ring
      -- Step `n + 1` (`adv (n + 1) = +m`): must land at `u_{n+2} = p`
      have hwn1 := (hP adv hadv (n + 1)).1
      have hu2 : gridFirst P adv (n + 2) = p := by
        rcases hwn1 with hw | hw
        · change gridFirst P adv (n + 1) + P adv (n + 1) - adv (n + 1) = p
          rw [hu1, hw, hadv2]; omega
        · exfalso
          have hu2_eq : gridFirst P adv (n + 2) = -r := by
            change gridFirst P adv (n + 1) + P adv (n + 1) - adv (n + 1) = -r
            rw [hu1, hw, hadv2]; omega
          rcases hcase with hA | hB
          · have := (abs_le.mp (hP adv hadv (n + 2)).2.1).1
            omega
          · have hbr : -(gridSecond P adv (n + 2) - gridFirst P adv (n + 2)) +
                phi h (-gridFirst P adv (n + 2)) ≤ B := braking_neg hmn hc hP hadv (n + 2)
            have hprev : gridSecond P adv (n + 2) - gridFirst P adv (n + 2) =
                gridSecond P adv n - q := by
              change (gridSecond P adv (n + 1) + gridFirst P adv (n + 2)) -
                gridFirst P adv (n + 2) = gridSecond P adv n - q
              rw [hz1]; ring
            rw [hprev, hu2_eq, neg_neg] at hbr
            have hzn_hi := (abs_le.mp (hP adv hadv n).2.2).2
            -- Only possible escape is `h` even (`q = p - 2`), `2B = q + phi h r`, and `z_n = B`
            by_cases hzn_lt : gridSecond P adv n < B
            · omega
            · have hzn_eq : gridSecond P adv n = B := by omega
              have h2B_eq : 2 * B = q + phi h r := by omega
              have heven : h % 2 = 0 := by omega
              rcases hj_u with hup | hup2N
              · exact no_even_corner hm hmn hc hP heven h2B_eq hadv n hup hzn_eq
              · have hprev_n := (abs_le.mp (prev_second_bound hP hadv n)).2
                omega
      have hrew : 2 * K + 2 * (j + 1) = n + 2 := by omega
      rw [hrew]
      refine ⟨hu2, ?_⟩
      change gridSecond P adv (n + 1) + gridFirst P adv (n + 2) = gridSecond P adv n + (p - q)
      rw [hz1, hu2]
      ring
    -- Induct on `j` to show `z_{2K + 2j} = z_{2K} + j * (p - q)`
    have hdrift : ∀ j : ℕ,
        (gridFirst P adv (2 * K + 2 * j) = p ∨
          gridFirst P adv (2 * K + 2 * j) = p - 2 * (N : ℤ)) ∧
        gridSecond P adv (2 * K + 2 * j) = gridSecond P adv (2 * K) + (j : ℤ) * (p - q) := by
      intro j
      induction j with
      | zero => exact ⟨hu_init, by simp⟩
      | succ j ih =>
        obtain ⟨hu_next, hz_next⟩ := hcycle j ih.1
        refine ⟨Or.inl hu_next, ?_⟩
        rw [hz_next, ih.2]
        push_cast; ring
    have hB0 : 0 ≤ B := by
      have := (hP adv hadv 0).2.2
      simpa [gridSecond] using this
    set J : ℕ := (2 * B + 1).toNat
    have hJ : (J : ℤ) = 2 * B + 1 := Int.toNat_of_nonneg (by omega)
    have hdriftJ := (hdrift J).2
    have hz_init_lo := (abs_le.mp (hP adv hadv (2 * K)).2.2).1
    have hz_J_hi := (abs_le.mp (hP adv hadv (2 * K + 2 * J)).2.2).2
    have hmul : (J : ℤ) ≤ (J : ℤ) * (p - q) := by nlinarith
    omega
  · -- Sufficiency: `gridOptA N m ≤ A ∧ gridOptB N m ≤ B → GridFeasible N m A B`
    rintro ⟨hA, hB⟩
    obtain ⟨P, hc, _, hP⟩ := grid_linear_optimal_verified N m hm hmn
    refine ⟨P, hc, fun f hf n => ?_⟩
    obtain ⟨hw, hu, hz⟩ := hP f hf n
    exact ⟨hw, le_trans hu hA, le_trans hz hB⟩

end ShannonInvestigations.GridRounding
