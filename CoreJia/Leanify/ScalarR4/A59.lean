module
public import Leanify.ScalarR4.Words59
public import Leanify.ScalarR4.Packing
public import Leanify.ScalarR4.Anchor23
public import Leanify.ScalarR4.PhysSem
public import Leanify.ScalarR4.WordCheck
public import Leanify.ScalarR4.Pays
public import Leanify.ScalarR4.PhysCheck
public import Leanify.ScalarR4.CJFamGScalarFast
public import Leanify.ScalarR4.Data.A59UPT2
public import Leanify.ScalarR4.A59_Mg0
public import Leanify.ScalarR4.Data.A59LR

public import Leanify.ScalarR4.Data.A59UPT0Proof

public import Leanify.ScalarR4.Data.A59WSProof

@[expose] public section




section
-- from `Leanify.ScalarR4.BirthPacking`
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set intervalIntegral

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.lines (hpk : PackingIntegral) {d : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d) :
    ∃ K : ℝ, 0 ≤ K ∧ K * (1 + a - τ) ≤ a ∧
      a * (intervalMass M d + intervalMass (Jset M) d) ≤ K * (d + a) ^ 2 ∧
      ∀ y0 : ℝ, 0 ≤ y0 → y0 ≤ d + a - τ →
        a * (intervalMass M d + intervalMass (Jset M) d) ≤
          K * (d + a) ^ 2 / 2 + y0 ^ 2 / 2 + (a - K * (1 + a - τ)) * (d + a - τ - y0) +
            K * ((d + a - τ) ^ 2 - y0 ^ 2) / 2 := by
  set C := 1 + a with hCdef
  set x := d + a with hxdef
  have hd0 : 0 < d := lt_trans W.C.τpos hτd
  have ha0 := W.apos
  have hx0 : 0 < x := by linarith
  have hC : 0 < C := by linarith
  set P := strip M a
  set Q := strip (Jset M) a
  have Pc := W.P_cont
  have Qc := W.Q_cont
  set A := ∫ s in (0 : ℝ)..x, P s with hAdef
  set B := ∫ s in (0 : ℝ)..x, Q s with hBdef
  have hsP := W.sample M (Or.inl rfl) hd0.le
  have hsQ := W.sample (Jset M) (Or.inr rfl) hd0.le
  have hPn : ∀ s, 0 ≤ P s := fun s => strip_nonneg s
  have hQn : ∀ s, 0 ≤ Q s := fun s => strip_nonneg s
  have hQP : ∀ s, Q s ≤ P s := fun s =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
  have hQ0 : ∀ z, z ≤ τ → Q z ≤ 0 := fun z hz => by
    have := W.strip_J_le_T z; rw [W.T_small hz] at this; exact this
  have hBA : B ≤ A := intervalIntegral.integral_mono_on hx0.le (Qc.intervalIntegrable _ _)
    (Pc.intervalIntegrable _ _) (fun s _ => hQP s)
  have hQz : ∀ z, τ ≤ z → z ≤ x → Q z * x ^ 2 ≤ a * x ^ 2 - 2 * A * (C - z) := by
    intro z hz1 hz2
    have hCz : 0 < C - z := by linarith
    have hp := hpk P (a - Q z) (C - z) Pc (fun s _ => hPn s) hCz (fun l hl hls => by
      have := W.C.Q_word_budget W.amem W.apos hz1 (by linarith) l hl
      rw [max_eq_left (by linarith)] at this; linarith) x hx0.le (by linarith)
    rw [le_div_iff₀ (by positivity)] at hp
    linarith only [hp]
  have hxx : 0 < x ^ 2 := by positivity
  set K := 2 * A / x ^ 2 with hKdef
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hx0.le (fun s _ => hPn s)
  have hK0 : 0 ≤ K := by positivity
  have hKA : K * x ^ 2 = 2 * A := by rw [hKdef]; field_simp
  have hKτ : K * (C - τ) ≤ a := by
    have h := hQz τ le_rfl (by linarith)
    have h2 : 2 * A * (C - τ) ≤ a * x ^ 2 :=
      le_of_sub_nonneg ((mul_nonneg (hQn τ) hxx.le).trans h)
    rw [hKdef, div_mul_eq_mul_div, div_le_iff₀ hxx]; linarith
  have hline : ∀ z, τ ≤ z → z ≤ x → Q z ≤ (a - K * (C - τ)) + K * (z - τ) := by
    intro z hz1 hz2
    have h := hQz z hz1 hz2
    have e : (a - K * (C - τ)) + K * (z - τ) = (a * x ^ 2 - 2 * A * (C - z)) / x ^ 2 := by
      rw [hKdef]; field_simp; ring
    rw [e, le_div_iff₀ hxx]; exact h
  have hlip : ∀ z, τ ≤ z → Q z ≤ z - τ := by
    intro z hz
    have := W.C.Q_lip W.amem W.apos hz
    linarith [hQ0 τ le_rfl]
  have hV : a * (intervalMass M d + intervalMass (Jset M) d) ≤ A + B := by linarith
  refine ⟨K, hK0, hKτ, by linarith, fun y0 hy0 hy0r => ?_⟩
  set b := a - K * (C - τ) with hb
  have hτ0 : 0 < τ := W.C.τpos
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := τ) (c := x)
    (Qc.intervalIntegrable (μ := volume) _ _) (Qc.intervalIntegrable (μ := volume) _ _)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := τ) (b := τ + y0) (c := x)
    (Qc.intervalIntegrable (μ := volume) _ _) (Qc.intervalIntegrable (μ := volume) _ _)
  have hlow : ∫ s in (0 : ℝ)..τ, Q s ≤ 0 := by
    have := intervalIntegral.integral_mono_on hτ0.le (Qc.intervalIntegrable (μ := volume) 0 τ)
      (intervalIntegrable_const (c := (0 : ℝ))) (fun z hz => hQ0 z hz.2)
    simpa using this
  have hmid : ∫ s in τ..(τ + y0), Q s ≤ ∫ s in τ..(τ + y0), (s - τ) :=
    intervalIntegral.integral_mono_on (by linarith) (Qc.intervalIntegrable _ _)
      ((continuous_id.sub continuous_const).intervalIntegrable _ _) (fun z hz => hlip z hz.1)
  have hhigh : ∫ s in (τ + y0)..x, Q s ≤ ∫ s in (τ + y0)..x, (b + K * (s - τ)) :=
    intervalIntegral.integral_mono_on (by linarith) (Qc.intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
      (fun z hz => hline z (by linarith [hz.1]) hz.2)
  have hlin : ∀ (c k u v : ℝ), ∫ s in u..v, (c + k * (s - τ)) =
      (c * v + k * (v - τ) ^ 2 / 2) - (c * u + k * (u - τ) ^ 2 / 2) := by
    intro c k u v
    have hc : Continuous fun s : ℝ => c + k * (s - τ) := by fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => c * s + k * (s - τ) ^ 2 / 2)
      (fun s _ => ?_) (hc.intervalIntegrable _ _)
    have h := ((hasDerivAt_id s).const_mul c).add
      (((((hasDerivAt_id s).sub_const τ).pow 2).const_mul k).div_const 2)
    convert h using 1
    · funext x; simp
    · simp; ring
  have i1 : ∫ s in τ..(τ + y0), (s - τ) = y0 ^ 2 / 2 := by
    have := hlin 0 1 τ (τ + y0)
    simp only [zero_add, one_mul, zero_mul] at this
    rw [this]; ring
  have i2 : ∫ s in (τ + y0)..x, (b + K * (s - τ)) =
      b * (x - τ - y0) + K * ((x - τ) ^ 2 - y0 ^ 2) / 2 := by
    rw [hlin]; ring
  rw [i1] at hmid
  rw [i2] at hhigh
  have hAK : A = K * x ^ 2 / 2 := by linarith
  have : B ≤ y0 ^ 2 / 2 + b * (x - τ - y0) + K * ((x - τ) ^ 2 - y0 ^ 2) / 2 := by linarith
  linarith

/-- **(BA) as a rational test**: the crossing value and the endpoint value are both `≤ β`
(`BIRTH_AWARE_GENERATOR_PACKING.md` §3). -/
theorem WCtx.ba_bound (hpk : PackingIntegral) {d β : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d)
    (hc1 : (d + a) ^ 2 * (d + a - τ) ≤ β * ((1 + a) * (d + a - τ) + τ ^ 2 / 2))
    (hc2 : (d + a) ^ 2 - (d + a) * τ + τ ^ 2 / 2 ≤ β * (1 + a - τ)) :
    intervalMass M d + intervalMass (Jset M) d ≤ β := by
  obtain ⟨K, hK0, hKτ, h1, h2⟩ := W.lines hpk hτd hd ha
  have h3 := h2 0 le_rfl (by linarith [W.apos])
  have ha0 := W.apos
  have hCt : 0 < 1 + a - τ := by linarith [W.C.τlt]
  set V := intervalMass M d + intervalMass (Jset M) d
  set x := d + a with hx
  set r := d + a - τ with hr
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith [W.C.τpos]
  set H := x ^ 2 - τ ^ 2 / 2 - (1 + a) * r with hH
  have h3' : a * V ≤ a * r + K * H := by
    have e : K * x ^ 2 / 2 + 0 ^ 2 / 2 + (a - K * (1 + a - τ)) * (r - 0) +
      K * (r ^ 2 - 0 ^ 2) / 2 = a * r + K * H := by rw [hH, hr, hx]; ring
    linarith
  -- At nonnegative slope use the endpoint. Otherwise eliminate K by
  -- multiplying the two upper bounds by -H and x² respectively.
  apply le_of_mul_le_mul_left _ ha0
  rcases le_total 0 H with hH0 | hH0
  · apply le_of_mul_le_mul_right _ hCt
    have e : r * (1 + a - τ) + H = x ^ 2 - x * τ + τ ^ 2 / 2 := by rw [hH, hr, hx]; ring
    refine (mul_le_mul_of_nonneg_right h3' hCt.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hKτ hH0, mul_le_mul_of_nonneg_left hc2 ha0.le,
      congrArg (fun t : ℝ => a * t) e]
  · have he : x ^ 2 - H = (1 + a) * r + τ ^ 2 / 2 := by rw [hH, hr, hx]; ring
    have hp : 0 < x ^ 2 - H := sub_pos.mpr (lt_of_le_of_lt hH0 (sq_pos_of_pos hx0))
    apply le_of_mul_le_mul_right _ hp
    have hcross : a * V * (x ^ 2 - H) ≤ a * (x ^ 2 * r) := by
      linarith only [mul_le_mul_of_nonneg_right h3' (sq_nonneg x),
        mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr hH0)]
    refine hcross.trans ?_
    rw [he, mul_assoc a β]
    exact mul_le_mul_of_nonneg_left hc1 ha0.le

/-- **(LB) as a rational test**, square-root free: `R = √(x² + (1-d)²)` is bounded below by the
Cauchy–Schwarz tangent `(x x₀ + (1-d) K₀)/R₀` for any `R₀ ≥ √(x₀² + K₀²)`. -/
theorem WCtx.lb_bound (hpk : PackingIntegral) {d β x0 K0 R0 : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d) (hR0 : 0 < R0) (hR : x0 ^ 2 + K0 ^ 2 ≤ R0 ^ 2)
    (hv : 0 ≤ x0 * (d + a) + K0 * (1 - d))
    (hmain : (d + a) ^ 2 - (d + a) + (1 + a) - (1 + a) * τ + τ ^ 2 / 2 - β * a ≤
      (1 - τ) * (x0 * (d + a) + K0 * (1 - d)) / R0) :
    intervalMass M d + intervalMass (Jset M) d ≤ β := by
  obtain ⟨K, hK0, hKτ, -, h2⟩ := W.lines hpk hτd hd ha
  have ha0 := W.apos
  have hτ1 := W.C.τlt
  set V := intervalMass M d + intervalMass (Jset M) d
  set x := d + a with hx
  set r := d + a - τ with hr
  set c := 1 - τ with hc
  have hK1 : K < 1 := by
    by_contra h; push Not at h
    have : 1 * (1 + a - τ) ≤ K * (1 + a - τ) := mul_le_mul_of_nonneg_right h (by linarith)
    linarith
  set w := 1 - K with hw
  have hw0 : 0 < w := by linarith
  set b := a - K * (1 + a - τ) with hb
  have hb0 : 0 ≤ b := by linarith
  have hy0r : b / w ≤ r := by
    rw [div_le_iff₀ hw0]
    have : K * a ≤ K * (1 + a - τ) := mul_le_mul_of_nonneg_left (by linarith) hK0
    exact (show b ≤ a * w by rw [hb, hw]; linarith only [this]).trans
      (mul_le_mul_of_nonneg_right (by rw [hr]; linarith only [hτd]) hw0.le)
  have h3 := h2 (b / w) (div_nonneg hb0 hw0.le) hy0r
  set R2 := x ^ 2 + (1 - d) ^ 2 with hR2
  set S := (R2 * w + c ^ 2 / w) / 2 with hS
  set E := x ^ 2 - x + (1 + a) - (1 + a) * τ + τ ^ 2 / 2 with hE
  have hid : K * x ^ 2 / 2 + (b / w) ^ 2 / 2 + b * (r - b / w) + K * (r ^ 2 - (b / w) ^ 2) / 2 =
      E - S := by
    rw [hS, hE, hR2, hb, hr, hx, hc, hw]; field_simp [show (1 : ℝ) - K ≠ 0 by linarith]; ring
  rw [hid] at h3
  set v := x0 * x + K0 * (1 - d) with hvdef
  -- Complete two squares in the supporting direction (x0,K0).
  -- This also works for a signed projection v.
  have hsupport : c * v / R0 ≤ S := by
    rw [hS, hR2, hvdef]
    apply le_of_mul_le_mul_right _ (show 0 < 2 * w * R0 ^ 2 by positivity)
    rw [show c * (x0 * x + K0 * (1 - d)) / R0 * (2 * w * R0 ^ 2) =
          2 * c * (x0 * x + K0 * (1 - d)) * w * R0 by field_simp,
        show ((x ^ 2 + (1 - d) ^ 2) * w + c ^ 2 / w) / 2 * (2 * w * R0 ^ 2) =
          ((x ^ 2 + (1 - d) ^ 2) * w ^ 2 + c ^ 2) * R0 ^ 2 by field_simp]
    linarith only [sq_nonneg (x * w * R0 - c * x0),
      sq_nonneg ((1 - d) * w * R0 - c * K0),
      mul_le_mul_of_nonneg_left hR (sq_nonneg c)]
  have hm : E - β * a ≤ c * v / R0 := by rw [hE, hc, hvdef]; exact hmain
  have : a * V ≤ a * β := by linarith only [h3, hm, hsupport]
  exact le_of_mul_le_mul_left this ha0

end

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.A59High`
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.F_le (s : ℝ) : intervalMass M s ≤ max 0 (s - a) := by
  rcases le_total s a with h | h
  · rw [W.F_small h]; exact le_max_left _ _
  · have := intervalMass_lip M h
    rw [W.F_small le_rfl] at this
    exact this.trans (by linarith [le_max_right 0 (s - a)])

theorem WCtx.T_le (s : ℝ) : intervalMass (Jset M) s ≤ max 0 (s - τ) := by
  rcases le_total s τ with h | h
  · rw [W.T_small h]; exact le_max_left _ _
  · have := intervalMass_lip (Jset M) h
    rw [W.T_small le_rfl] at this
    exact this.trans (by linarith [le_max_right 0 (s - τ)])

theorem WCtx.QP (s : ℝ) : strip (Jset M) a s ≤ strip M a s :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))

/-- Two-word clock bound (2) of `HIGH_TAU.md`. -/
theorem WCtx.hi_two {d : ℝ} (hτd : τ < d) (h2a : 2 * a ≤ d) (hc1 : 3 * d - 2 * a ≤ 1 + a)
    (hc2 : 2 * d - 2 * a ≤ 1 - τ + a) (hd2 : d - 2 * a ≤ τ) :
    intervalMass M d + intervalMass (Jset M) d ≤
      3 / 2 * a + max 0 (d - 4 * a) + max 0 (d - a - τ) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_split (d - a)
  have hF3 := W.F_split (d - a - a)
  have hF4 := W.F_le (d - a - a - a)
  have hT1 := W.T_split d
  have hT2 := W.T_le (d - a)
  have hw1 := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d - a - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  have hw2 := W.C.P_word_budget W.amem W.apos [d - a, d - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw1 hw2
  rw [max_eq_left (by linarith)] at hw1 hw2
  have hF4' : intervalMass M (d - a - a - a) ≤ max 0 (d - 4 * a) := by
    rw [show d - a - a - a - a = d - 4 * a by ring] at hF4; exact hF4
  linarith

/-- One relative word (3) of `HIGH_TAU.md`. -/
theorem WCtx.hi_one {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hda : d - a ≤ τ)
    (hc : 3 * d - a ≤ 1 + a) :
    intervalMass M d + intervalMass (Jset M) d ≤ a + max 0 (d - 3 * a) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_split (d - a)
  have hF3 := W.F_le (d - a - a)
  have hT1 := W.T_split d
  have hT2 := W.T_small hda
  have hw := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
  rw [max_eq_left (by linarith)] at hw
  rw [show d - a - a - a = d - 3 * a by ring] at hF3
  linarith

/-- Q-overrun at the fixed safe clock (4) of `HIGH_TAU.md`. -/
theorem WCtx.hi_over {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hda : d - a ≤ τ) :
    intervalMass M d + intervalMass (Jset M) d ≤
      2 / 3 * (a + max 0 (3 * d - 1 - a)) + max 0 (d - 2 * a) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_le (d - a)
  have hT1 := W.T_split d
  have hT2 := W.T_small hda
  have hτ1 := W.C.τlt
  have hw := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d]
    (by intro s hs; simp at hs; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
  have hQP := W.QP d
  rw [show d - a - a = d - 2 * a by ring] at hF2
  have e : d + (d + d) - (1 + a) = 3 * d - 1 - a := by ring
  rw [e] at hw
  linarith

/-- Conductor reflection (5) of `HIGH_TAU.md`. -/
theorem WCtx.hi_cond {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hca : 1 - τ - d ≤ a) :
    intervalMass M d + intervalMass (Jset M) d ≤ 2 * d - 1 / 2 - τ / 2 := by
  have ha := W.apos
  have hT := W.T_le d
  rw [max_eq_right (by linarith)] at hT
  have hF : intervalMass M d ≤ d - (1 - τ) / 2 := by
    rcases le_total a ((1 - τ) / 2) with h | h
    · have hrefl := W.refl_le false (u := a) (v := 1 - τ - a) (by linarith)
      simp only [Xk, Bool.false_eq_true, ↓reduceIte] at hrefl
      rw [show 1 - τ - (1 - τ - a) = a by ring] at hrefl
      have hs1 := ivm_split W.Mm (u := 0) (v := a) (w := d) ha.le had
      have hs2 := ivm_split W.Mm (u := a) (v := 1 - τ - a) (w := d) (by linarith) (by linarith)
      have h0 : ivm M 0 a = 0 := W.F_small le_rfl
      have hl := ivm_le_len M (u := 1 - τ - a) (v := d) (by linarith)
      have : intervalMass M d = ivm M 0 d := rfl
      linarith
    · have := W.F_le d
      rw [max_eq_right (by linarith)] at this
      linarith
  linarith

end

/-- Branch statement for the 59/140 anchor. -/
def A59Branch (P : ℝ → ℝ → Prop) : Prop :=
  ∀ (M : Set ℝ) (τ a : ℝ), WCtx M τ a → a ≤ τ → τ < 59 / 140 → P a τ →
    0 < Tset M (59 / 140) → intervalMass M (59 / 140) + Tset M (59 / 140) ≤ 1 / 5

/-- **High safe roots** `τ ≥ 61/200` (`HIGH_TAU.md`), from the packing lemma. -/
theorem a59_high (hpk : PackingIntegral) : A59Branch fun _ τ => 61 / 200 ≤ τ := by
  intro M τ a W haτ hτd hτ hT
  unfold Tset
  have ha := W.apos
  rcases le_total (20 / 49) τ with hb | hb
  · have := canon_birth W.C (by linarith) hτd (by norm_num) hT
    unfold Tset at this; linarith
  rcases le_total (3 / 10) a with h5 | h5
  · have := W.hi_cond hτd (by linarith) (by linarith); linarith
  rcases le_total (1 / 5) a with h4 | h4
  · have := W.hi_over hτd (by linarith) (by linarith)
    refine this.trans ?_
    simp only [max_def]; split_ifs <;> linarith
  rcases le_total (2 / 15) a with h3 | h3
  · have := W.hi_one hτd (by linarith) (by linarith) (by linarith)
    refine this.trans ?_
    simp only [max_def]; split_ifs <;> linarith
  have h0 : (0 : ℝ) ≤ a := ha.le
  rcases le_total τ (1 / 3) with ht | ht
  · rcases le_total a (1 / 12) with h1 | h1
    · refine W.ba_bound hpk hτd (by norm_num) (by linarith) ?_ ?_
      · linarith only [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
          mul_nonneg h0 (sub_nonneg.2 hτ), mul_nonneg h0 (sub_nonneg.2 ht),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hτ), sq_nonneg (τ - (61 / 200))]
      · linarith only [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
          mul_nonneg h0 (sub_nonneg.2 hτ), mul_nonneg h0 (sub_nonneg.2 ht),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]
    rcases le_total a (473 / 4900) with h2 | h2
    · refine W.lb_bound hpk (x0 := 7517 / 14700) (K0 := 81 / 140) (R0 := 772163 / 1000000) hτd
        (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith only [h0]) ?_
      rw [le_div_iff₀ (by norm_num)]
      linarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ht)]
    · have := W.hi_two hτd (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.trans ?_
      simp only [max_def]; split_ifs <;> linarith
  · rcases le_total a (31 / 350) with h1 | h1
    · refine W.ba_bound hpk hτd (by norm_num) (by linarith) ?_ ?_
      · linarith only [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hb),
          mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg h0 (sub_nonneg.2 hb),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 ht), sq_nonneg (τ - (1 / 3))]
      · linarith only [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hb),
          mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg h0 (sub_nonneg.2 hb),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]
    · have := W.hi_two hτd (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.trans ?_
      simp only [max_def]; split_ifs <;> linarith

end Leanify.ScalarR4
end
end




section
-- from `Leanify.ScalarR4.Data.A59RSCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59rs_words : List WCert := a59rsw0_all ++ a59rsw1_all ++ a59rsw2_all
theorem a59rs_words_ok : ∀ c ∈ a59rs_words, c.ok = true := (all_ok_append (all_ok_append a59rsw0_all_ok a59rsw1_all_ok) a59rsw2_all_ok)
theorem a59rs_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59rs_words = true := by decide +kernel
def a59rs_t0 : List PCert := ([] : List PCert)
theorem a59rs_t0_ok : ∀ c ∈ a59rs_t0, c.ok = true := (fun _ h => by simp [a59rs_t0] at h)
theorem a59rs_t0_db : a59rs_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59rs_t1 : List PCert := ([] : List PCert)
theorem a59rs_t1_ok : ∀ c ∈ a59rs_t1, c.ok = true := (fun _ h => by simp [a59rs_t1] at h)
theorem a59rs_t1_db : a59rs_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59rs_ext : List (List Aff) := []
def a59rs_region : List Aff := [⟨(-33/1000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(2/25 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-33/1000 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 75, 'splits': 74} -/
def a59rs_cover : CTree :=
 (.split ⟨(-59/1120 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/980 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/840 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 61 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 60 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (9, (1 : ℚ))]]))
 (.leaf 62 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-13/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 66 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (5 : ℚ))], [(1, (4 : ℚ)), (2, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.split ⟨(-1/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 67 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (5 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (7 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 65 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (7 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-1/16 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 63 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (5 : ℚ))], [(1, (4 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 64 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (1, (5 : ℚ))], [(11, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (7 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 58 [[(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (5 : ℚ))], [(3, (1 : ℚ)), (5, (4 : ℚ))], [(0, (1 : ℚ)), (1, (6 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 59 [[(5, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (5, (5 : ℚ))], [(11, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (7 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-3/40 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 71 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ)), (7, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(1, (1 : ℚ)), (7, (4 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 70 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (7, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (7, (3 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ)), (9, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 73 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (7, (4 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (7, (5 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.split ⟨(31/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 72 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (6 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 74 [[(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (4 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (6 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 71 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 70 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 68 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 69 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(9, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (6 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 53 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 52 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (3 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ)), (4, (4 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 51 [[(0, (1/2 : ℚ)), (9, (1/2 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(0, (1/2 : ℚ)), (9, (1/2 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ)), (9, (1 : ℚ))]])))
 (.leaf 54 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(0, (1 : ℚ)), (3, (4 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-11/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 56 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(1, (5 : ℚ)), (2, (1 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.split ⟨(23/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 55 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(10, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (8 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 57 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (10, (1 : ℚ))], [(0, (6 : ℚ)), (1, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (8 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 49 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (6 : ℚ))], [(2, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (1, (7 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 50 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (4, (6 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (8 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-59/1400 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/1260 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 44 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (5, (5 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 43 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (5, (4 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (2 : ℚ)), (9, (1 : ℚ))]]))
 (.leaf 45 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(1/20 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-6 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 40 [[(4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(0, (1 : ℚ)), (4, (6 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 46 [[(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(3, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]]))
 (.leaf 41 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (7 : ℚ))], [(10, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (9 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 46 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (6 : ℚ))], [(2, (5 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (6, (7 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 47 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (6, (7 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 48 [[(1, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (7 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (9 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 33 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (4 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 32 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (2 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 34 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 35 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(0, (1 : ℚ)), (3, (5 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(9/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-7 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 30 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(0, (1 : ℚ)), (5, (7 : ℚ))], [(1, (1 : ℚ)), (2, (9 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 36 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(3, (1 : ℚ)), (5, (6 : ℚ))], [(0, (1 : ℚ)), (2, (8 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]]))
 (.split ⟨(61/1400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 29 [[(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (5, (8 : ℚ))], [(11, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (10 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 37 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (8 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (10 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 36 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (7 : ℚ))], [(2, (6 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (8 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 38 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (8 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 39 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (8 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (10 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-59/1680 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/1540 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 22 [[(4, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (6, (4 : ℚ))], [(11, (1 : ℚ))], [(1, (1 : ℚ)), (6, (5 : ℚ))], [(4, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 21 [[(0, (1/3 : ℚ)), (11, (1/3 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (3 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ)), (6, (4 : ℚ))], [(0, (1/3 : ℚ)), (11, (1/3 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (2 : ℚ)), (11, (1 : ℚ))]]))
 (.leaf 23 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (5 : ℚ))], [(0, (1 : ℚ)), (3, (4 : ℚ))], [(1, (1 : ℚ)), (5, (6 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 24 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (6 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(0, (1 : ℚ)), (5, (7 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 25 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (5, (7 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(2, (1 : ℚ)), (5, (8 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 26 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (8 : ℚ))], [(2, (1 : ℚ)), (3, (7 : ℚ))], [(0, (1 : ℚ)), (5, (9 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 27 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (9 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(1/25 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 20 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (3, (9 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (11 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 28 [[(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (9 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (11 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 13 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (5, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 12 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (11, (1 : ℚ))]]))
 (.leaf 14 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(1, (1 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 15 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 16 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(2, (1 : ℚ)), (4, (7 : ℚ))], [(0, (1 : ℚ)), (3, (9 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 17 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (9 : ℚ))], [(0, (1 : ℚ)), (4, (8 : ℚ))], [(1, (1 : ℚ)), (3, (10 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (10 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 18 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (10 : ℚ))], [(1, (1 : ℚ)), (4, (9 : ℚ))], [(11, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.split ⟨(1357/36960 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 10 [[(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ)), (5, (10 : ℚ))], [(12, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (12 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 19 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (12, (1 : ℚ))], [(0, (10 : ℚ)), (1, (1 : ℚ))], [(12, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (12 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ))]]))))))
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(7, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (7, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(7, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 1 [[(7, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(7, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 3 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(0, (1 : ℚ)), (6, (5 : ℚ))], [(1, (1 : ℚ)), (3, (7 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (7 : ℚ))], [(1, (1 : ℚ)), (6, (6 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 5 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (3, (8 : ℚ))], [(0, (1 : ℚ)), (6, (7 : ℚ))], [(2, (1 : ℚ)), (3, (9 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (10 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 6 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (9 : ℚ))], [(2, (1 : ℚ)), (6, (8 : ℚ))], [(0, (1 : ℚ)), (3, (10 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 7 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (10 : ℚ))], [(0, (1 : ℚ)), (6, (9 : ℚ))], [(1, (1 : ℚ)), (3, (11 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (11 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 8 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (11 : ℚ))], [(1, (1 : ℚ)), (6, (10 : ℚ))], [(10, (1 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 9 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (6, (11 : ℚ))], [(10, (1 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (12 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))]])))))))
theorem a59rs_cover_ok : a59rs_cover.ok (mixDoms a59rs_words a59rs_t0 a59rs_t1 a59rs_ext) a59rs_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end


section
-- from `Leanify.ScalarR4.Data.A59RECover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59re_words : List WCert := a59rew0_all
theorem a59re_words_ok : ∀ c ∈ a59re_words, c.ok = true := a59rew0_all_ok
theorem a59re_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59re_words = true := by decide +kernel
def a59re_t0 : List PCert := ([] : List PCert)
theorem a59re_t0_ok : ∀ c ∈ a59re_t0, c.ok = true := (fun _ h => by simp [a59re_t0] at h)
theorem a59re_t0_db : a59re_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59re_t1 : List PCert := ([] : List PCert)
theorem a59re_t1_ok : ∀ c ∈ a59re_t1, c.ok = true := (fun _ h => by simp [a59re_t1] at h)
theorem a59re_t1_db : a59re_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59re_ext : List (List Aff) := []
def a59re_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-2/25 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-2 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 11, 'splits': 10} -/
def a59re_cover : CTree :=
 (.split ⟨(-59/700 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/420 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 6 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1 : ℚ)), (10, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (4 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 1 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(10, (1 : ℚ))]]))
 (.leaf 0 [[(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (2 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (3 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(9, (1 : ℚ))]]))
 (.split ⟨(59/140 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (4 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(9, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.split ⟨(-9/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 9 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (9, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))], [(0, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (5 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(9, (1 : ℚ))]])
 (.leaf 8 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ)), (3, (2 : ℚ))], [(3, (1 : ℚ)), (9, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (5 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(9, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.leaf 3 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))]]))
 (.leaf 5 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(2, (1 : ℚ)), (7, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (6 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ))]])))
theorem a59re_cover_ok : a59re_cover.ok (mixDoms a59re_words a59re_t0 a59re_t1 a59re_ext) a59re_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end


section
-- from `Leanify.ScalarR4.Data.A59MICover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59mi_words : List WCert := a59miw0_all
theorem a59mi_words_ok : ∀ c ∈ a59mi_words, c.ok = true := a59miw0_all_ok
theorem a59mi_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59mi_words = true := by decide +kernel
def a59mi_t0 : List PCert := ([] : List PCert)
theorem a59mi_t0_ok : ∀ c ∈ a59mi_t0, c.ok = true := (fun _ h => by simp [a59mi_t0] at h)
theorem a59mi_t0_db : a59mi_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59mi_t1 : List PCert := ([] : List PCert)
theorem a59mi_t1_ok : ∀ c ∈ a59mi_t1, c.ok = true := (fun _ h => by simp [a59mi_t1] at h)
theorem a59mi_t1_db : a59mi_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59mi_ext : List (List Aff) := []
def a59mi_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(9/80 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/6 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(7/40 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 7, 'splits': 6} -/
def a59mi_cover : CTree :=
 (.split ⟨(-147/1600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(83/800 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.split ⟨(351/3200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (6, (1 : ℚ))], [(1, (2 : ℚ)), (7, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))]])
 (.leaf 5 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (3 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))], [(2, (2 : ℚ)), (7, (1 : ℚ))]]))
 (.leaf 2 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(4, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (5, (1 : ℚ))], [(4, (2 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (6, (1 : ℚ))]])))
 (.split ⟨(-59/700 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 3 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (6, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.leaf 6 [[(1, (1 : ℚ))], [(0, (1/3 : ℚ)), (5, (1/3 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(0, (1/3 : ℚ)), (5, (4/3 : ℚ))], [(1, (1 : ℚ))], [(0, (1/3 : ℚ)), (5, (1/3 : ℚ))], [(1, (4 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))]]))
 (.leaf 7 [[(4, (1/2 : ℚ)), (7, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (7, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (7, (2 : ℚ))], [(0, (5 : ℚ)), (7, (1 : ℚ))], [(7, (1 : ℚ))]])))
theorem a59mi_cover_ok : a59mi_cover.ok (mixDoms a59mi_words a59mi_t0 a59mi_t1 a59mi_ext) a59mi_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end


section
-- from `Leanify.ScalarR4.Data.A59UPCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59up_words : List WCert := a59upw0_all
theorem a59up_words_ok : ∀ c ∈ a59up_words, c.ok = true := a59upw0_all_ok
theorem a59up_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59up_words = true := by decide +kernel
def a59up_t0 : List PCert := a59upt0_all ++ a59upt1_all ++ a59upt2_all ++ a59upt3_all
theorem a59up_t0_ok : ∀ c ∈ a59up_t0, c.ok = true := (pall_ok_append (pall_ok_append (pall_ok_append a59upt0_all_ok a59upt1_all_ok) a59upt2_all_ok) a59upt3_all_ok)
theorem a59up_t0_db : a59up_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59up_t1 : List PCert := ([] : List PCert)
theorem a59up_t1_ok : ∀ c ∈ a59up_t1, c.ok = true := (fun _ h => by simp [a59up_t1] at h)
theorem a59up_t1_db : a59up_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59up_half : List Aff := [⟨(-59/280 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/40 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
def a59up_ext : List (List Aff) := [a59up_half]
def a59up_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/40 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 44, 'splits': 43} -/
def a59up_cover : CTree :=
 (.split ⟨(-11/50 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-13/50 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/280 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 24 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))]])
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(1/5 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 16 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(9, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 21 [[(4, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1 : ℚ))]]))
 (.leaf 15 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (2 : ℚ)), (8, (1 : ℚ))]]))
 (.split ⟨(-2/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (2 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(1, (3 : ℚ)), (10, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 2 [[(3, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(3, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (10, (1 : ℚ))], [(0, (3 : ℚ)), (10, (1 : ℚ))], [(10, (1 : ℚ))]]))))
 (.split ⟨(6/25 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 19 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]]))
 (.leaf 3 [[(4, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(10, (1 : ℚ))]])))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 20 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(2, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (2 : ℚ)), (2, (1 : ℚ))], [(1, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]])))))
 (.split ⟨(-19/100 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-1/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 22 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]]))
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 3 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (4, (1 : ℚ))], [(13, (1 : ℚ))]])
 (.leaf 4 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(1, (3 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(13, (1 : ℚ))]]))
 (.leaf 0 [[(4, (1/2 : ℚ)), (12, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (12, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (5/2 : ℚ)), (12, (3/2 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(12, (1 : ℚ))]]))))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 23 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (6, (1 : ℚ))]]))
 (.leaf 3 [[(2, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(11, (1 : ℚ))]]))))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 18 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 6 [[(0, (1 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(3, (1 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))]]))
 (.split ⟨(-631/5600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 9 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.leaf 14 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1/2 : ℚ)), (6, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(1, (3 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))]]))
 (.split ⟨(1221/11200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 12 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (3 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(3, (2 : ℚ)), (5, (1 : ℚ))]])
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 13 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))]])
 (.leaf 9 [[(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]])))))
 (.split ⟨(-1/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 5 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 11 [[(4, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (5/2 : ℚ)), (11, (3/2 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])))))
 (.split ⟨(-2/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 17 [[(6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 6 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(1, (2 : ℚ)), (2, (1 : ℚ))]]))
 (.split ⟨(-1221/11200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ)), (8, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 8 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (8, (1/2 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1/2 : ℚ)), (8, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (8, (1/2 : ℚ))], [(1, (3 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))]]))
 (.split ⟨(-631/5600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 14 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(9, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.leaf 9 [[(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (2 : ℚ))]]))
 (.leaf 13 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (3 : ℚ)), (8, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))]])))
 (.split ⟨(-1/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/560 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 5 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ)), (8, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 12 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (3 : ℚ)), (8, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))]]))
 (.split ⟨(-9/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 11 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (8, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 10 [[(8, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (2 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(8, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(8, (5/2 : ℚ)), (11, (3/2 : ℚ))], [(0, (4 : ℚ)), (11, (1 : ℚ))], [(11, (1 : ℚ))]])))))))
theorem a59up_cover_ok : a59up_cover.ok (mixDoms a59up_words a59up_t0 a59up_t1 a59up_ext) a59up_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.A59`
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- A one-parameter certificate applied at `y = τ`, with its source premises supplied. -/
theorem tcert_apply {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (haτ : a ≤ τ) (c : PCert)
    (hok : c.ok = true) (hl : c.last = false) (hden : c.density = 0)
    (hwin : c.win = false) (hth : c.third = 0)
    (hD : domHolds c.dom a τ τ)
    (hzp : ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0)
    (hzi : ∀ q ∈ c.zints, ivm M (q.1.ev a τ τ) (q.2.ev a τ τ) = 0)
    (hpr : ∀ p, c.pres = some p → ∃ x ∈ M, p.1.ev a τ τ ≤ x ∧ x ≤ p.2.ev a τ τ) :
    intervalMass M c.d + intervalMass (Jset M) c.d ≤ c.bound :=
  PCert.sound c hok
    { W := W, ymem := W.C.τmem, ay := haτ
      ylast := fun h => by rw [hl] at h; cases h
      sparse := fun h => by rw [hden] at h; cases h
      dense := fun h => by rw [hden] at h; cases h
      zpF := hzp, zintF := hzi, presF := hpr
      denseS := fun h => by rw [hden] at h; cases h
      winF := fun h => by rw [h] at hwin; cases hwin
      thirdF := fun h => by omega } hD

theorem WCtx.ivm0_small {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) {s : ℝ} (hs : s ≤ a) :
    ivm M 0 s = 0 := W.F_small hs

theorem ivm_empty {X : Set ℝ} {u v : ℝ} (h : ¬ ∃ x ∈ X, u ≤ x ∧ x ≤ v) : ivm X u v = 0 := by
  have : X ∩ Icc u v = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨hx, h1, h2⟩; exact h ⟨x, hx, h1, h2⟩
  unfold ivm; rw [this, measure_empty]; rfl

/-- `τ`-interval domains. -/
theorem domHolds_tau {l h : ℚ} {a t y : ℝ} (h1 : 0 ≤ (l : ℝ) + t) (h2 : 0 ≤ (h : ℝ) - t) :
    domHolds [⟨l, 0, 1, 0⟩, ⟨h, 0, -1, 0⟩] a t y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [Aff.ev] <;> linarith

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

/-- The analytic box `a ≥ d/2` of the upper range (`THEOREM.md` (7.1)): `V(d) ≤ 27/140`. -/
theorem WCtx.a59_half (haτ : a ≤ τ) (hτd : τ < 59 / 140) (ha : 59 / 280 ≤ a)
    (hτ : 7 / 40 ≤ τ) :
    intervalMass M (59 / 140) + intervalMass (Jset M) (59 / 140) ≤ 27 / 140 := by
  have ha0 := W.apos
  have hF1 := W.F_split (59 / 140 : ℝ)
  have hF0 : intervalMass M ((59 / 140 : ℝ) - a) = 0 := W.F_small (by linarith)
  have hT1 := W.T_split (59 / 140 : ℝ)
  have hT0 : intervalMass (Jset M) ((59 / 140 : ℝ) - a) = 0 := W.T_small (by linarith)
  have hTF := W.T_le_F (59 / 140 : ℝ)
  have key : 2 * intervalMass M (59 / 140 : ℝ) + intervalMass (Jset M) (59 / 140 : ℝ) ≤ 81 / 280 := by
    rcases le_total a (81 / 280) with h | h
    · have hw := W.C.Q_word_budget W.amem W.apos (z := (59 / 140 : ℝ)) hτd.le (by linarith) [(59 / 140 : ℝ), (59 / 140 : ℝ)]
        (by intro s hs; simp at hs; linarith)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
      have : max 0 ((59 / 140 : ℝ) + ((59 / 140 : ℝ) + (59 / 140 : ℝ)) - (1 + a)) ≤ max 0 (37 / 140 - a) :=
        max_le_max le_rfl (by linarith)
      have hm : a + max 0 (37 / 140 - a) ≤ 81 / 280 := by
        simp only [max_def]; split_ifs <;> linarith
      linarith
    · have hr := W.orefl_le true true false (by decide) (σ := 0) W.C.zero (pi := τ) (pj := (59 / 140 : ℝ))
        (L := 1 - (59 / 140 : ℝ)) (R := 2 * (59 / 140 : ℝ)) (by norm_num) (ℓ := 1) le_rfl (by simp) (by simp; linarith)
      have hdl := W.dil_le false (u := a) (v := (59 / 140 : ℝ)) (ℓ := 2) (by norm_num)
      simp only [Xk, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, one_mul, Nat.cast_ofNat] at hr hdl
      have hmono := ivm_mono_int M (u := 2 * a) (v := 2 * (59 / 140 : ℝ)) (u' := 1 - (59 / 140 : ℝ)) (v' := 2 * (59 / 140 : ℝ))
        (by linarith) le_rfl
      have hs1 := ivm_split W.Mm (u := 0) (v := a) (w := (59 / 140 : ℝ)) ha0.le (by linarith)
      have hs2 := ivm_split W.Jm (u := 0) (v := τ) (w := (59 / 140 : ℝ)) W.C.τpos.le hτd.le
      have h0 : ivm M 0 a = 0 := W.F_small le_rfl
      have h0' : ivm (Jset M) 0 τ = 0 := W.birth_null le_rfl
      have e1 : intervalMass M (59 / 140 : ℝ) = ivm M 0 (59 / 140 : ℝ) := rfl
      have e2 : intervalMass (Jset M) (59 / 140 : ℝ) = ivm (Jset M) 0 (59 / 140 : ℝ) := rfl
      norm_num at hr hmono ⊢
      linarith
  linarith

end

/-- The analytic box pays. -/
theorem a59up_half_pays : Pays (59 / 140) (1 / 5) Data.a59up_half := by
  intro M τ a W haτ hτd hD
  have g0 := hD ⟨(-59/280 : ℚ), 1, 0, 0⟩ (by simp [Data.a59up_half])
  have g2 := hD ⟨(-7/40 : ℚ), 0, 1, 0⟩ (by simp [Data.a59up_half])
  simp [Aff.ev] at g0 g2
  have hτd' : τ < 59 / 140 := by have := hτd; push_cast at this; linarith
  have := W.a59_half haτ hτd' (by linarith) (by linarith)
  push_cast; linarith

/-- Lower right range `4/25 ≤ τ ≤ 1/6`: zero right interval, or an actual right point. -/
theorem a59_lower_right : A59Branch fun a τ => 4 / 25 ≤ τ ∧ τ ≤ 1 / 6 ∧ τ ≤ 2 * a := by
  intro M τ a W haτ hτd ⟨h1, h2, h3⟩ hT
  unfold Tset
  have hzp : ∀ c : PCert, c.zp = some ⟨0, 0, 1 / 2, 0⟩ →
      ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0 := by
    intro c hc v hv
    rw [hc, Option.some.injEq] at hv; subst hv
    simp only [Aff.ev]; push_cast
    exact W.ivm0_small (by linarith)
  by_cases hx : ∃ x ∈ M, 1 / 2 - τ / 2 ≤ x ∧ x ≤ 59 / 140
  · have := tcert_apply W haτ Data.a59lr_001 Data.a59lr_001_ok rfl rfl rfl rfl
      (by rw [show Data.a59lr_001.dom = [⟨-4/25, 0, 1, 0⟩, ⟨1/6, 0, -1, 0⟩] from rfl]
          exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith))
      (hzp _ rfl) (by rw [show Data.a59lr_001.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59lr_001.pres = some (⟨1/2, 0, -1/2, 0⟩, ⟨59/140, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hx
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59lr_001.d = 59 / 140 from rfl,
      show Data.a59lr_001.bound = 757817 / 3803520 from rfl] at this
    push_cast at this; linarith
  · have := tcert_apply W haτ Data.a59lr_000 Data.a59lr_000_ok rfl rfl rfl rfl
      (by rw [show Data.a59lr_000.dom = [⟨-4/25, 0, 1, 0⟩, ⟨1/6, 0, -1, 0⟩] from rfl]
          exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith))
      (hzp _ rfl)
      (by
        rw [show Data.a59lr_000.zints = [(⟨1/2, 0, -1/2, 0⟩, ⟨59/140, 0, 0, 0⟩)] from rfl]
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        apply ivm_empty; simp only [Aff.ev]; push_cast
        intro ⟨x, hxM, hx1, hx2⟩; exact hx ⟨x, hxM, by linarith, by linarith⟩)
      (by rw [show Data.a59lr_000.pres = none from rfl]; simp)
    rw [show Data.a59lr_000.d = 59 / 140 from rfl, show Data.a59lr_000.bound = 1 / 5 from rfl] at this
    push_cast at this; linarith

/-- Middle range `1/6 ≤ τ ≤ 7/40`, `a ≥ 9/80`: actual point in the old-anchor tail, or a null
tail and the W* right-point dichotomy at `167/400`. -/
theorem a59_middle : A59Branch fun a τ => 1 / 6 ≤ τ ∧ τ ≤ 7 / 40 ∧ 9 / 80 ≤ a := by
  intro M τ a W haτ hτd ⟨h1, h2, h3⟩ hT
  unfold Tset
  have hzp : ∀ (c : PCert) (z : ℚ), (z : ℝ) ≤ a → c.zp = some ⟨z, 0, 0, 0⟩ →
      ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0 := by
    intro c z hz hc v hv
    rw [hc, Option.some.injEq] at hv; subst hv
    simp only [Aff.ev]; push_cast
    exact W.ivm0_small (by linarith)
  have hdom : ∀ c : PCert, c.dom = [⟨-1/6, 0, 1, 0⟩, ⟨7/40, 0, -1, 0⟩] → domHolds c.dom a τ τ := by
    intro c hc; rw [hc]; exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith)
  by_cases hx : ∃ x ∈ M, 167 / 400 ≤ x ∧ x ≤ 59 / 140
  · have := tcert_apply W haτ Data.a59mp_000 Data.a59mp_000_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (9 / 80) (by push_cast; linarith) rfl)
      (by rw [show Data.a59mp_000.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59mp_000.pres = some (⟨167/400, 0, 0, 0⟩, ⟨59/140, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hx
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59mp_000.d = 59 / 140 from rfl,
      show Data.a59mp_000.bound = 29177 / 147140 from rfl] at this
    push_cast at this; linarith
  -- null tail: `V(59/140) = V(167/400)`
  have hnull : ivm M (167 / 400) (59 / 140) = 0 := ivm_empty hx
  have hs1 := ivm_split W.Mm (u := 0) (v := 167 / 400) (w := 59 / 140) (by norm_num) (by norm_num)
  have hs2 := ivm_split W.Jm (u := 0) (v := 167 / 400) (w := 59 / 140) (by norm_num) (by norm_num)
  have hJ := ivm_mono_set (Jset_subset W.C.toMon) (167 / 400 : ℝ) (59 / 140)
  have hJ0 := ivm_nonneg (Jset M) (167 / 400 : ℝ) (59 / 140)
  have e1 : intervalMass M (59 / 140) = ivm M 0 (59 / 140) := rfl
  have e2 : intervalMass (Jset M) (59 / 140) = ivm (Jset M) 0 (59 / 140) := rfl
  have e3 : intervalMass M (167 / 400) = ivm M 0 (167 / 400) := rfl
  have e4 : intervalMass (Jset M) (167 / 400) = ivm (Jset M) 0 (167 / 400) := rfl
  suffices hW : intervalMass M (167 / 400) + intervalMass (Jset M) (167 / 400) ≤ 1 / 5 by
    linarith
  by_cases hy : ∃ x ∈ M, 1 / 2 - τ / 2 ≤ x ∧ x ≤ 167 / 400
  · have := tcert_apply W haτ Data.a59ws_001 Data.a59ws_001_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (1 / 20) (by push_cast; linarith) rfl)
      (by rw [show Data.a59ws_001.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59ws_001.pres = some (⟨1/2, 0, -1/2, 0⟩, ⟨167/400, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hy
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59ws_001.d = 167 / 400 from rfl,
      show Data.a59ws_001.bound = 86871 / 444400 from rfl] at this
    push_cast at this; linarith
  · have := tcert_apply W haτ Data.a59ws_000 Data.a59ws_000_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (1 / 20) (by push_cast; linarith) rfl)
      (by
        rw [show Data.a59ws_000.zints = [(⟨1/2, 0, -1/2, 0⟩, ⟨167/400, 0, 0, 0⟩)] from rfl]
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        apply ivm_empty; simp only [Aff.ev]; push_cast
        intro ⟨x, hxM, hx1, hx2⟩; exact hy ⟨x, hxM, by linarith, by linarith⟩)
      (by rw [show Data.a59ws_000.pres = none from rfl]; simp)
    rw [show Data.a59ws_000.d = 167 / 400 from rfl, show Data.a59ws_000.bound = 1 / 5 from rfl] at this
    push_cast at this; linarith

/-- Region membership for generated covers. -/
macro "region_tac" r:ident : tactic => `(tactic| (
  simp only [domHolds, $r:ident, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Aff.ev]
  repeat' apply And.intro
  all_goals (push_cast; linarith)))

theorem a59_mix_apply {B : ℚ} {region : List Aff} (hp : Pays (59 / 140) B region)
    {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (haτ : a ≤ τ) (hτd : τ < 59 / 140)
    (hreg : domHolds region a τ 0) (hB : (B : ℝ) ≤ 1 / 5) :
    intervalMass M (59 / 140) + Tset M (59 / 140) ≤ 1 / 5 := by
  have := hp M τ a W haτ (by push_cast; linarith) hreg
  unfold Tset; push_cast at this; linarith

/-- **The 59/140 anchor**, from the packing lemma. -/
theorem anchor59_140 (hpk : PackingIntegral) : Anchor59_140 := by
  intro M0 hM0 hT0
  have hM := mon_of_rel hM0
  have hT : 0 < Tset (M0 ()) (59 / 140) := hT0
  obtain ⟨τ, hC, hτd, hF, hTe⟩ := normalize hM (d := 59 / 140) (by norm_num) (by norm_num) hT
  set M := sat (M0 ()) (1 - τ)
  show intervalMass (M0 ()) (59 / 140) + Tset (M0 ()) (59 / 140) ≤ 1 / 5
  rw [← hF, ← hTe]
  have hT' : 0 < Tset M (59 / 140) := by rw [hTe]; exact hT
  obtain ⟨a, W, haτ⟩ := exists_wctx hC
  have ha := W.apos
  rcases le_total (61 / 200) τ with hh | hh
  · exact a59_high hpk M τ a W haτ hτd hh hT'
  rcases le_total a (33 / 1000) with hp | hp
  · have hag := W.ag hpk hτd (by norm_num) (by linarith)
    unfold Tset
    refine hag.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith only [ha, hp, hh, mul_nonneg ha.le (sub_nonneg.2 hp)]
  rcases le_total a (2 / 25) with hs | hs
  · exact a59_mix_apply (mix_pays Data.a59rs_words_ok Data.a59rs_words_db Data.a59rs_t0_ok
      Data.a59rs_t0_db Data.a59rs_t1_ok Data.a59rs_t1_db (by simp [Data.a59rs_ext])
      Data.a59rs_cover_ok) W haτ hτd (by region_tac Data.a59rs_region) (by norm_num)
  rcases le_total (2 * a) τ with he | he
  · exact a59_mix_apply (mix_pays Data.a59re_words_ok Data.a59re_words_db Data.a59re_t0_ok
      Data.a59re_t0_db Data.a59re_t1_ok Data.a59re_t1_db (by simp [Data.a59re_ext])
      Data.a59re_cover_ok) W haτ hτd (by region_tac Data.a59re_region) (by norm_num)
  rcases le_total τ (4 / 25) with hl | hl
  · exact a59_mix_apply (mix_pays Data.a59lo_words_ok Data.a59lo_words_db Data.a59lo_t0_ok
      Data.a59lo_t0_db Data.a59lo_t1_ok Data.a59lo_t1_db (by simp [Data.a59lo_ext])
      Data.a59lo_cover_ok) W haτ hτd (by region_tac Data.a59lo_region) (by norm_num)
  rcases le_total τ (1 / 6) with hr | hr
  · exact a59_lower_right M τ a W haτ hτd ⟨hl, hr, he⟩ hT'
  rcases le_total τ (7 / 40) with hm | hm
  · rcases le_total a (9 / 80) with hs' | hs'
    · exact a59_mix_apply (mix_pays Data.a59mi_words_ok Data.a59mi_words_db Data.a59mi_t0_ok
        Data.a59mi_t0_db Data.a59mi_t1_ok Data.a59mi_t1_db (by simp [Data.a59mi_ext])
        Data.a59mi_cover_ok) W haτ hτd (by region_tac Data.a59mi_region) (by norm_num)
    · exact a59_middle M τ a W haτ hτd ⟨hr, hm, hs'⟩ hT'
  · exact a59_mix_apply (mix_pays Data.a59up_words_ok Data.a59up_words_db Data.a59up_t0_ok
      Data.a59up_t0_db Data.a59up_t1_ok Data.a59up_t1_db
      (by simp only [Data.a59up_ext, List.mem_singleton]; rintro D rfl; exact a59up_half_pays)
      Data.a59up_cover_ok) W haτ hτd (by region_tac Data.a59up_region) (by norm_num)


end Leanify.ScalarR4
end
end
