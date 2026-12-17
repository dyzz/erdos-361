module
public import Erdos361.Paper.ScalarComplete
public import Erdos361.Paper.Center
public import Erdos361.W0.QuadraticGrowth
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-!
# The trivial group, large least safe time (E361_Unified §6, the case `3τ > L + a`)

`Src.small_min` treats `a ≤ 1/9` by the integral argument, `Src.large_min` treats `a > 1/9` by
reflection at a missing point `c = 1 - b`, `b ∈ J`, and the rescaled zero-target bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations

namespace Erdos361.Paper.Scalar

/-- Cancellation of the sliding integrals. -/
theorem strip_integral {G : ℝ → ℝ} (hg : Continuous G) (h0 : ∀ t ≤ 0, G t = 0) {a : ℝ}
    (ha : 0 ≤ a) (d : ℝ) : (∫ t in 0..d, (G t - G (t - a))) = ∫ t in d - a..d, G t := by
  have hn : (∫ t in -a..0, G t) = 0 := by
    have he : (∫ t in -a..0, G t) = ∫ _t in -a..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : -a ≤ 0)] at ht
      exact h0 t ht.2
    simpa using he
  have hs : IntervalIntegrable (fun t => G (t - a)) volume 0 d :=
    (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 d
  have hi (x y : ℝ) : IntervalIntegrable G volume x y := hg.intervalIntegrable x y
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hi (-a) 0) (hi 0 (d - a))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hi 0 (d - a)) (hi (d - a) d)
  rw [intervalIntegral.integral_sub (hi 0 d) hs, intervalIntegral.integral_comp_sub_right]
  simp only [zero_sub] at *
  linarith

/-! ### Lower bounds for the staircase -/

theorem env_lip {d e : ℝ} (hd : 0 ≤ d) (h : d ≤ e) : envelope e ≤ envelope d + (e - d) := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have h1 := intervalMass_lipschitz (gamma k) h
  have h2 : intervalMass (gamma k) d ≤ envelope d := le_csSup (envelope_bddAbove d hd) ⟨k, rfl⟩
  linarith

theorem env_two_fifths : 1 / 10 ≤ envelope (2 / 5) := by
  have := W0EnvelopeLower.intervals_le_envelope (n := 2) 4 (d := 2 / 5) (by norm_num)
    ![1 / 6, 1 / 3] ![1 / 5, 2 / 5] (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by
      intro i x hx
      refine mem_iUnion.2 ⟨i, ?_⟩
      fin_cases i <;> norm_num at hx ⊢ <;> exact hx)
    (by
      intro i j hij
      refine disjoint_left.2 ?_
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals intro x hx hy; norm_num at hx hy; linarith [hx.1, hx.2, hy.1, hy.2])
  norm_num [Fin.sum_univ_two] at this ⊢
  exact this

theorem env_three_sevenths : 3 / 28 ≤ envelope (3 / 7) := by
  have := W0EnvelopeLower.intervals_le_envelope (n := 3) 6 (d := 3 / 7) (by norm_num)
    ![1 / 8, 1 / 4, 3 / 8] ![1 / 7, 2 / 7, 3 / 7] (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by
      intro i x hx
      refine mem_iUnion.2 ⟨i, ?_⟩
      fin_cases i <;> norm_num at hx ⊢ <;> exact hx)
    (by
      intro i j hij
      refine disjoint_left.2 ?_
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals intro x hx hy; norm_num at hx hy; linarith [hx.1, hx.2, hy.1, hy.2])
  norm_num [Fin.sum_univ_three] at this ⊢
  exact this

theorem env_half : 1 / 6 ≤ envelope (1 / 2) := by
  have := W0SmallCutoff.first_band_lower 1 (d := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

theorem env_third {d : ℝ} (h : 1 / 3 ≤ d) : 1 / 12 ≤ envelope d := by
  have := W0SmallCutoff.first_band_lower 2 (d := d) (by linarith) (by norm_num; linarith)
  norm_num at this ⊢
  exact this

theorem env_line {d : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) : d - 1 / 3 ≤ envelope d := by
  linarith [env_lip (by linarith) h2, env_half]

/-- The chord through the upper anchors `23/60`, `37/84`. -/
theorem env_chord {d : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 37 / 84) : (60 * d - 11) / 144 ≤ envelope d := by
  rcases le_total d (2 / 5) with h | h
  · rcases le_total d (23 / 60) with h' | h'
    · linarith [env_third h1]
    · linarith [env_lip (by linarith) h, env_two_fifths]
  rcases le_total d (3 / 7) with h3 | h3
  · rcases le_total d (59 / 140) with h' | h'
    · linarith [envelope_mono h, env_two_fifths]
    · linarith [env_lip (by linarith) h3, env_three_sevenths]
  · linarith [envelope_mono h3, env_three_sevenths]

/-! ### The final inequality for `a ≤ 1/9` -/

theorem final_ineq {a d τ : ℝ} (ha : 0 < a) (ha9 : a ≤ 1 / 9) (hd : d ≤ 1 / 2) (hτ : τ < d)
    (h3 : 1 + 2 * a < 3 * τ) :
    ((d + 2 * a / 3) ^ 2 + (d + 2 * a / 3 - τ) ^ 2) / (2 * (1 + a - τ)) + a / 9 ≤
      2 * envelope d := by
  have hd3 : 1 / 3 < d := by linarith
  have hy : 0 < 1 + a - τ := by linarith
  have hy' : 0 < 1 + a - d := by linarith
  have hY : 0 < 10 / 9 - d := by linarith
  have s1 : ((d + 2 * a / 3) ^ 2 + (d + 2 * a / 3 - τ) ^ 2) / (2 * (1 + a - τ)) ≤
      ((d + 2 * a / 3) ^ 2 + (2 * a / 3) ^ 2) / (2 * (1 + a - d)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hk : (2 * (2 * a / 3) + (d - τ)) * (1 + a - d) ≤ (d + 2 * a / 3) ^ 2 + (2 * a / 3) ^ 2 := by
      have e1 : 2 * (2 * a / 3) + (d - τ) ≤ d + 2 * a / 3 - 1 / 3 := by linarith
      have e2 := mul_le_mul_of_nonneg_right e1 hy'.le
      nlinarith [sq_nonneg (2 * a / 3), sq_nonneg (d - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ d - τ)]
  have s2 : ((d + 2 * a / 3) ^ 2 + (2 * a / 3) ^ 2) / (2 * (1 + a - d)) ≤
      ((d + 2 / 27) ^ 2 + (2 / 27) ^ 2) / (2 * (10 / 9 - d)) := by
    have step {u : ℝ} (hu : 0 ≤ u) (huy : u ≤ 4 / 3 * (1 + a - d)) :
        u ^ 2 * (10 / 9 - d) ≤ (u + 2 * (1 / 9 - a) / 3) ^ 2 * (1 + a - d) := by
      have hδ : 0 ≤ 1 / 9 - a := by linarith
      have := mul_le_mul_of_nonneg_left huy (mul_nonneg hu hδ)
      nlinarith [mul_nonneg (sq_nonneg (1 / 9 - a)) hy'.le]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 := step (u := d + 2 * a / 3) (by linarith) (by linarith)
    have h2 := step (u := 2 * a / 3) (by linarith) (by linarith)
    have e1 : d + 2 * a / 3 + 2 * (1 / 9 - a) / 3 = d + 2 / 27 := by ring
    have e2 : 2 * a / 3 + 2 * (1 / 9 - a) / 3 = 2 / 27 := by ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have s3 {B : ℝ} (hB : (d + 2 / 27) ^ 2 + (2 / 27) ^ 2 ≤ (2 * B - 1 / 81) * (2 * (10 / 9 - d))) :
      ((d + 2 / 27) ^ 2 + (2 / 27) ^ 2) / (2 * (10 / 9 - d)) + 1 / 81 ≤ 2 * B := by
    have := (div_le_iff₀ (by linarith : 0 < 2 * (10 / 9 - d))).2 hB
    linarith
  have s4 : ((d + 2 / 27) ^ 2 + (2 / 27) ^ 2) / (2 * (10 / 9 - d)) + 1 / 81 ≤ 2 * envelope d := by
    rcases le_total d (37 / 84) with h | h
    · refine (s3 (B := (60 * d - 11) / 144) ?_).trans (by linarith [env_chord hd3.le h])
      nlinarith [mul_nonneg (by linarith : 0 ≤ d - 1 / 3) (by linarith : 0 ≤ 37 / 84 - d)]
    · refine (s3 (B := d - 1 / 3) ?_).trans (by linarith [env_line hd3.le hd])
      nlinarith [mul_nonneg (by linarith : 0 ≤ d - 37 / 84) (by linarith : 0 ≤ 1 / 2 - d)]
  linarith

/-! ### An integral majorant -/

/-- `U(t)`: the least increment of `h` over `[s, s+t]`, `τ ≤ s`, `s + t ≤ τ + y`. -/
def incr (h : ℝ → ℝ) (τ y t : ℝ) : ℝ :=
  sInf ((fun l : ℝ => h (τ + l * (y - t) + t) - h (τ + l * (y - t))) '' Icc 0 1)

section incr
variable {h : ℝ → ℝ} {τ y : ℝ} (hc : Continuous h)
include hc

theorem incr_continuous : Continuous (incr h τ y) := by
  refine isCompact_Icc.continuous_sInf
    (f := fun t l : ℝ => h (τ + l * (y - t) + t) - h (τ + l * (y - t))) ?_
  fun_prop

theorem incr_le {s t : ℝ} (hs : τ ≤ s) (ht : s + t ≤ τ + y) : incr h τ y t ≤ h (s + t) - h s := by
  have hb : BddBelow ((fun l : ℝ => h (τ + l * (y - t) + t) - h (τ + l * (y - t))) '' Icc 0 1) :=
    (isCompact_Icc.image (by fun_prop)).bddBelow
  refine csInf_le hb ?_
  rcases eq_or_lt_of_le (show 0 ≤ y - t by linarith) with h0 | h0
  · have : s = τ := by linarith
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [this]⟩
  · refine ⟨(s - τ) / (y - t), ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩, ?_⟩
    simp only [div_mul_cancel₀ _ h0.ne', add_sub_cancel]

omit hc in
theorem le_incr {t c : ℝ} (ht : t ≤ y) (H : ∀ s, τ ≤ s → s + t ≤ τ + y → c ≤ h (s + t) - h s) :
    c ≤ incr h τ y t := by
  refine le_csInf ((nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨l, ⟨h0, h1⟩, rfl⟩
  have e0 := mul_nonneg h0 (sub_nonneg.2 ht)
  have e1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 ht)
  exact H _ (by linarith) (by linarith)

theorem incr_super {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ y) :
    incr h τ y t + incr h τ y u ≤ incr h τ y (t + u) := by
  refine le_incr htu fun s hs hst => ?_
  have h1 := incr_le hc (τ := τ) (y := y) (s := s) (t := t) hs (by linarith)
  have h2 := incr_le hc (τ := τ) (y := y) (s := s + t) (t := u) (by linarith) (by linarith)
  rw [add_assoc] at h2
  linarith

/-- `I(x) ≤ (x/y)² I(y)` and `2 I(y) ≤ y U(y)`. -/
theorem incr_integral (hy : 0 < y) :
    (∀ x, 0 < x → x ≤ y → (∫ t in 0..x, incr h τ y t) ≤ x ^ 2 * ((∫ t in 0..y, incr h τ y t) / y ^ 2)) ∧
      2 * (∫ t in 0..y, incr h τ y t) ≤ y * incr h τ y y := by
  have hg : Continuous fun t => incr h τ y (y * t) :=
    (incr_continuous hc).comp (continuous_const.mul continuous_id)
  have hs : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t + u ≤ 1 →
      incr h τ y (y * t) + incr h τ y (y * u) ≤ incr h τ y (y * (t + u)) := by
    intro t u ht hu htu
    rw [mul_add]
    refine incr_super hc (by positivity) (by positivity) ?_
    nlinarith
  have hi (r : ℝ) : (∫ t in 0..r, incr h τ y (y * t)) = y⁻¹ * ∫ t in 0..y * r, incr h τ y t := by
    rw [intervalIntegral.integral_comp_mul_left _ hy.ne', mul_zero, smul_eq_mul]
  constructor
  · intro x hx hxy
    have := W0QuadraticGrowth.integral_le_quadratic hg hs (d := x / y) (by positivity)
      ((div_le_one hy).2 hxy)
    rw [hi, hi, mul_div_cancel₀ _ hy.ne', mul_one] at this
    have := mul_le_mul_of_nonneg_left this hy.le
    rw [← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul] at this
    refine this.trans_eq ?_
    field_simp
  · have := W0QuadraticGrowth.twice_integral_le hg hs zero_le_one le_rfl
    rw [hi, mul_one, one_mul] at this
    have := mul_le_mul_of_nonneg_left this hy.le
    have e : y * (2 * (y⁻¹ * ∫ t in 0..y, incr h τ y t)) = 2 * ∫ t in 0..y, incr h τ y t := by
      field_simp
    rwa [e] at this

end incr

theorem intervalMass_continuous (S : Set ℝ) : Continuous (intervalMass S) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x), abs_le]
    constructor <;> linarith [intervalMass_lipschitz S h, intervalMass_mono S h]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_le]
    constructor <;> linarith [intervalMass_lipschitz S h, intervalMass_mono S h]

/-- A monotone 2-Lipschitz function: `a P(d) - a²/9 ≤ ∫ P` over `[d - a/3, d + 2a/3]`. -/
theorem strip_lower {P : ℝ → ℝ} (hc : Continuous P) (hm : Monotone P)
    (hl : ∀ x y, x ≤ y → P y ≤ P x + 2 * (y - x)) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    a * P d - a ^ 2 / 9 ≤ ∫ t in d - a / 3..d + 2 * a / 3, P t := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (show d - a / 3 ≤ d by linarith)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (show ∀ t ∈ Icc (d - a / 3) d, (P d - 2 * d) + 2 * t ≤ P t from by
      intro t ht
      linarith [hl t d ht.2])
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (show d ≤ d + 2 * a / 3 by linarith)
    (intervalIntegrable_const (c := P d)) (hc.intervalIntegrable _ _) (fun t ht => hm ht.1)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (d - a / 3) d) (hc.intervalIntegrable d (d + 2 * a / 3))
  change (∫ t in d - a / 3..d, (P d - 2 * d) + 2 * t) ≤ _ at h1
  rw [intervalIntegral.integral_add (f := fun _ => P d - 2 * d) (g := fun t : ℝ => 2 * t)
    (intervalIntegrable_const (c := P d - 2 * d))
    ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id] at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  rw [← hs]
  nlinarith

namespace Src
variable {M J : Set ℝ} {a τ : ℝ} (h : Src M J a τ)
include h

theorem massJ_le {t : ℝ} (ht : τ ≤ t) : intervalMass J t ≤ t - τ := by
  have hsub : J ∩ Icc 0 t ⊆ Icc τ t := fun r hr => ⟨h.τ_le r hr.1, hr.2.2⟩
  have := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) hsub)
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this

theorem massJ_zero {t : ℝ} (ht : t ≤ τ) : intervalMass J t = 0 := by
  have h1 := h.massJ_le (le_refl τ)
  have h2 := intervalMass_mono J ht
  linarith [intervalMass_nonneg J t]

/-- §6, the case `3τ > 1 + 2a`, `a ≤ 1/9`. -/
theorem small_min {d : ℝ} (hd2 : d ≤ 1 / 2) (hτd : τ < d) (h3 : 1 + 2 * a < 3 * τ)
    (ha9 : a ≤ 1 / 9) : intervalMass M d + intervalMass J d ≤ 2 * envelope d := by
  have ha := h.a_pos
  have hP := h.wpair
  set f := wnd M a with hf
  set g := wnd J a with hg
  have hfc : Continuous f := wnd_continuous M a
  have hgc : Continuous g := wnd_continuous J a
  set y := 1 + a - τ with hy
  have hy0 : 0 < y := by linarith
  set x := d + 2 * a / 3 with hx
  have hxτ : τ < x := by linarith
  have hxy : x ≤ y := by linarith
  have hLx : 1 + a - x ≤ y := by linarith
  set U := incr g τ y with hU
  have hUc : Continuous U := incr_continuous hgc
  have ei : τ + y = 1 + a := by ring
  have hfU (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ y) : f t ≤ U t := by
    refine le_incr ht fun s hs hst => ?_
    linarith [hP.window ha h.a_mem h.τ_near hs h0 (by linarith)]
  have hga (t : ℝ) : g t ≤ a := wnd_le J ha.le t
  have hg0 (t : ℝ) : 0 ≤ g t := wnd_nonneg J ha.le t
  have hgU (s : ℝ) (h0 : τ ≤ s) : g s ≤ a - U (1 + a - s) := by
    have := incr_le hgc (τ := τ) (y := y) (s := s) (t := 1 + a - s) h0 (by linarith)
    rw [add_sub_cancel] at this
    linarith [hga (1 + a)]
  have hUy : U y ≤ a := by
    have := incr_le hgc (τ := τ) (y := y) (s := τ) (t := y) le_rfl le_rfl
    linarith [hga (τ + y), hg0 τ]
  obtain ⟨hI, hI2⟩ := incr_integral hgc (τ := τ) hy0
  rw [← hU] at hI hI2
  set Iy := ∫ t in 0..y, U t with hIy
  have hIx := hI x (by linarith) hxy
  have hIz := hI (1 + a - x) (by linarith) hLx
  -- the strip
  set P : ℝ → ℝ := fun t => intervalMass M t + intervalMass J t with hPdef
  have hPc : Continuous P := (intervalMass_continuous M).add (intervalMass_continuous J)
  have hlow := strip_lower hPc
    (fun _ _ hh => add_le_add (intervalMass_mono M hh) (intervalMass_mono J hh))
    (fun u v hh => by
      simp only [hPdef]
      linarith [intervalMass_lipschitz M hh, intervalMass_lipschitz J hh]) ha.le d
  have hstrip := strip_integral hPc
    (fun t ht => by simp [hPdef, intervalMass_nonpos _ ht]) ha.le x
  have e1 : x - a = d - a / 3 := by rw [hx]; ring
  rw [e1] at hstrip
  rw [← hstrip] at hlow
  have hfg : (∫ t in 0..x, (P t - P (t - a))) = (∫ t in 0..x, f t) + ∫ t in 0..x, g t := by
    rw [← intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    congr 1
    ext t
    simp only [hPdef, hf, hg, wnd]
    ring
  rw [hfg] at hlow
  have b1 : (∫ t in 0..x, f t) ≤ ∫ t in 0..x, U t :=
    intervalIntegral.integral_mono_on (by linarith) (hfc.intervalIntegrable _ _)
      (hUc.intervalIntegrable _ _) fun t ht => hfU t ht.1 (ht.2.trans hxy)
  have b2 : (∫ t in 0..τ, g t) = 0 := by
    have : (∫ t in 0..τ, g t) = ∫ _t in 0..τ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      simp only [hg, wnd]
      rw [h.massJ_zero ht.2, h.massJ_zero (by linarith [ht.2]), sub_zero]
    simpa using this
  have hUr : Continuous fun s => U (1 + a - s) := hUc.comp (continuous_const.sub continuous_id)
  have b3 : (∫ t in τ..x, g t) ≤ ∫ t in τ..x, (a - U (1 + a - t)) :=
    intervalIntegral.integral_mono_on hxτ.le (hgc.intervalIntegrable _ _)
      ((continuous_const.sub hUr).intervalIntegrable _ _) fun t ht => hgU t ht.1
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := a)) (hUr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun t => U t), intervalIntegral.integral_const,
    smul_eq_mul] at b3
  have b4 := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) 0 τ) (hgc.intervalIntegrable τ x)
  have b5 := intervalIntegral.integral_add_adjacent_intervals
    (hUc.intervalIntegrable (μ := volume) 0 (1 + a - x)) (hUc.intervalIntegrable (1 + a - x) y)
  rw [← hIy] at b5
  rw [← hy] at b3
  set z := Iy / y ^ 2 with hz
  have hzy : Iy = y ^ 2 * z := by rw [hz]; field_simp
  have hz2 : z ≤ a / (2 * y) := by
    rw [le_div_iff₀ (by linarith)]
    have : 2 * (y ^ 2 * z) ≤ y * a := by
      rw [← hzy]
      exact hI2.trans (mul_le_mul_of_nonneg_left hUy hy0.le)
    have h' : y * (z * (2 * y)) ≤ y * a := by linarith
    exact le_of_mul_le_mul_left h' hy0
  have hK : 0 ≤ x ^ 2 + (1 + a - x) ^ 2 - y ^ 2 := by
    have : 3 * y ≤ 2 * (1 + a) := by linarith
    nlinarith [sq_nonneg (2 * x - (1 + a))]
  have hmain : a * P d - a ^ 2 / 9 ≤
      a * (x - τ) + a / (2 * y) * (x ^ 2 + (1 + a - x) ^ 2 - y ^ 2) := by
    have := mul_le_mul_of_nonneg_right hz2 hK
    linarith
  have hH := final_ineq ha ha9 hd2 hτd h3
  rw [← hx, ← hy] at hH
  refine le_trans ?_ hH
  have hid : a * ((x ^ 2 + (x - τ) ^ 2) / (2 * y) + a / 9) =
      a * (x - τ) + a / (2 * y) * (x ^ 2 + (1 + a - x) ^ 2 - y ^ 2) + a ^ 2 / 9 := by
    have hL : 1 + a = τ + y := by linarith
    rw [hL]
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ ha
  rw [hid]
  simp only [hPdef] at hmain
  linarith

end Src

/-! ### Rescaling -/

theorem unit_mass (S : Set ℝ) (t : ℝ) : prefixMass (fun _ : Unit => S) t = intervalMass S t := by
  simp [prefixMass]

theorem scaled_admissible {M : Set ℝ} (hcl : IsClosed M) (h0 : ∀ t ∈ M, 0 ≤ t) (hz : (0 : ℝ) ∈ M)
    (ha : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) {c : ℝ} (hc : 0 < c) (hcM : c ∉ M) :
    Admissible (fun _ : Unit => (fun t => c * t) ⁻¹' M) where
  nonnegative _ t ht := nonneg_of_mul_nonneg_right (h0 _ ht) hc
  closed _ := hcl.preimage (continuous_const.mul continuous_id)
  origin := by simpa using hz
  additive _ _ s t hs ht := by
    have := ha _ hs _ ht
    rwa [← mul_add] at this
  avoids := by simpa using hcM

/-- The zero-target bound for a source missing `c`. -/
theorem scaled_bound {M : Set ℝ} (hcl : IsClosed M) (h0 : ∀ t ∈ M, 0 ≤ t) (hz : (0 : ℝ) ∈ M)
    (ha : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) {c : ℝ} (hc : 0 < c) (hcM : c ∉ M) {u : ℝ} (hu : 0 < u)
    (hu2 : u ≤ 1 / 2) : intervalMass M (c * u) ≤ c * envelope u := by
  have hw := Window.w0 _ (scaled_admissible hcl h0 hz ha hc hcM) u hu hu2
  rw [unit_mass] at hw
  have he : (fun t => c * t) ⁻¹' M ∩ Icc 0 u = (fun t => c * t) ⁻¹' (M ∩ Icc 0 (c * u)) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Icc, mul_le_mul_iff_right₀ hc,
      mul_nonneg_iff_of_pos_left hc]
  unfold intervalMass at hw ⊢
  rw [he, Real.volume_preimage_mul_left hc.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hc)] at hw
  exact (inv_mul_le_iff₀ hc).1 hw

/-- `S(v) ≤ v/5` for `0 < v ≤ 5/16`: the divisor bound with `4v ≤ 1` up to `1/4`, then the
staircase formula. -/
theorem envelope_le_fifth {v : ℝ} (hv : 0 < v) (hv5 : v ≤ 5 / 16) : envelope v ≤ v / 5 := by
  rcases le_total v (1 / 4) with h4 | h4
  · refine (CoreJia.Ordinary.envelope_le_ordinarySup (0 : Unit) hv.le).trans ?_
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
    · positivity
    · obtain ⟨k, hk, hb⟩ := divisor_bound_top (Shortcut.W8UP.rel_of_adm hΩ) hv zero_le_one
        hΩ.avoids (Subsingleton.elim _ _)
      have := divisor_line_le hv (n := 4) hk (by push_cast; linarith)
      norm_num at this
      exact hb.trans this
  have C := Window.corners_envelope
  rcases le_total v (79 / 280) with h1 | h1
  · linarith [envelope_mono h1, C.c1]
  rcases le_total v (921 / 3080) with h2 | h2
  · linarith [envelope_mono h2, C.c2]
  rcases le_total v (67 / 220) with h3 | h3
  · linarith [envelope_mono h3, C.c3]
  · linarith [env_lip (by norm_num) h3, C.c3]

namespace Src
variable {M J : Set ℝ} {a τ : ℝ} (h : Src M J a τ)
include h

/-- §6, the case `3τ > 1 + 2a`, `a > 1/9`. -/
theorem large_min {d : ℝ} (hd2 : d ≤ 1 / 2) (hτd : τ < d) (h3 : 1 + 2 * a < 3 * τ)
    (ha9 : 1 / 9 < a) : intervalMass M d + intervalMass J d ≤ 2 * envelope d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, hbε⟩ := h.τ_near (min ε (d - τ)) (lt_min hε (by linarith))
  have hb1 := min_le_left ε (d - τ)
  have hb2 := min_le_right ε (d - τ)
  have hbτ := h.τ_le b hb
  set c := 1 - b with hc
  have hcM : c ∉ M := ((h.safe b).1 hb).2
  have hc0 : 0 < c := by linarith
  have hcd : d < c := by linarith
  have hc16 : c < 16 / 27 := by linarith
  -- reflection on `[c - d, d]`
  have hrefl : intervalMass M d - intervalMass M (c - d) ≤ (2 * d - c) / 2 := by
    have hm : ∀ q : Unit, MeasurableSet ((fun _ : Unit => M) q) := fun _ => h.closed.measurableSet
    have hp := W0MeasuredFibers.pair_integral_bound hm (a := c - d) (b := d) (by linarith) 0 (by
      intro t _ _ ht hc'
      have := h.add _ ht _ hc'
      rw [show t + (c - d + d - t) = c by ring] at this
      exact hcM this)
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (W0MeasuredFibers.density_integrable hm 0 (c - d))
      (W0MeasuredFibers.density_integrable hm (c - d) d)
    rw [W0MeasuredFibers.integral_eq_prefix hm (by linarith),
      W0MeasuredFibers.integral_eq_prefix hm (by linarith), unit_mass, unit_mass] at hs
    linarith
  set u := (c - d) / c with hu
  have hcu : c * u = c - d := by rw [hu]; field_simp
  have hu0 : 0 < u := div_pos (by linarith) hc0
  have hu5 : u ≤ 5 / 16 := by rw [hu, div_le_iff₀ hc0]; linarith
  have hscale := scaled_bound h.closed h.nonneg h.zero h.add hc0 hcM hu0 (by linarith)
  rw [hcu] at hscale
  have hJ := h.massJ_le hτd.le
  have h1 := mul_le_mul_of_nonneg_left (envelope_le_fifth hu0 hu5) hc0.le
  have h2 : c * (u / 5) = (c - d) / 5 := by rw [← hcu]; ring
  -- `F + T ≤ 9d/5 - 79/135 + ε`
  rcases le_total d (37 / 84) with hd | hd
  · linarith [env_chord (by linarith [h.a_pos]) hd]
  · linarith [env_line (by linarith) hd2]

end Src

end Erdos361.Paper.Scalar
end
