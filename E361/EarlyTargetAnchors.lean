module
public import EarlyTargetProfile
public import OrdinaryPrice
public import AnchorPropagation
public import QualifiedMinimumEnvelope
public import C9Long.AnyRoot
public import W0Lean.SmallCutoff
public import W0Lean.TerminalMass
public import W0Lean.CertifiedCorners.C14
public import W0Lean.CertifiedCorners.C15
public import W0Lean.CertifiedCorners.C16
public import W0Lean.CertifiedCorners.C17
public import W0Lean.CertifiedCorners.C18
public import W0Lean.CertifiedCorners.C19
public import W0Lean.CertifiedCorners.C20
public import W0Lean.CertifiedCorners.C21

@[expose] public section


set_option autoImplicit false

noncomputable section
open Set MeasureTheory

namespace Erdos361.Final.EarlyTargetAnchors
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0CertificateProfile
open ReturnCompletion ReturnWindows

private theorem window_integral_strip {G : ℝ → ℝ} {a : ℝ}
    (h : Profile a G) (hc : Continuous G) (d : ℝ) :
    a * (∫ t in 0..d, (G t - G (t-a))/a) = ∫ t in d-a..d, G t := by
  have hneg : (∫ t in -a..0, G t) = 0 := by
    calc
      _ = ∫ _ in -a..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith only [h.a_pos] : -a ≤ 0)] at ht
        exact h.nonpos t ht.2
      _ = _ := by simp
  have hshift : IntervalIntegrable (fun t => G (t-a)) volume 0 d :=
    (hc.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 d
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (-a) 0)
    (hc.intervalIntegrable (μ := volume) 0 (d-a))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 (d-a))
    (hc.intervalIntegrable (μ := volume) (d-a) d)
  rw [intervalIntegral.integral_div, mul_div_cancel₀ _ h.a_pos.ne',
    intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) 0 d) hshift,
    intervalIntegral.integral_comp_sub_right, zero_sub]
  linarith only [hleft, hright, hneg]

theorem small_minimum_estimate {G : ℝ → ℝ} {a d : ℝ}
    (h : Profile a G) (hc : Continuous G) (hd : 0 < d) (hd' : d ≤ 1) (k : ℕ)
    (hk : 0 < k) (hkd : (k : ℝ)*d ≤ 1) :
    G d ≤ (1-a)*d^2/2 + ((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
  let W (t : ℝ) := G t - G (t-a)
  let U (t : ℝ) := W t / a
  have hadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) :
      W x + W y ≤ W (x+y) := by
    dsimp only [W]
    have hs := h.window_sum 1 (by decide) x y hx hy hxy
    norm_num only [Nat.cast_one, one_mul] at hs
    linarith only [hs]
  have hcap (t : ℝ) : W t ≤ a := by
    dsimp only [W]
    linarith only [h.lip (t-a) t (by linarith only [h.a_pos])]
  have hU : Continuous U := (hc.sub (hc.comp (continuous_id.sub continuous_const))).div_const _
  have hsuper (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) : U x + U y ≤ U (x+y) := by
    dsimp only [U]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hadd x y hx hy hxy) h.a_pos.le
  have hline (t : ℝ) (ht : t ∈ Icc (1-a) 1) : G t = t - 1/2 := by
    have hz : G (1-t) = 0 := le_antisymm
      (by linarith only [h.mono (1-t) a (by linarith only [ht.1]), h.minimum]) (h.nonneg _)
    linarith only [h.reflection t (by linarith only [h.a_half, ht.1]) ht.2, hz]
  have hi : (∫ t in 0..(1 : ℝ), U t) = (1-a)/2 := by
    have he : (∫ t in 1-a..(1 : ℝ), G t) = ∫ t in 1-a..(1 : ℝ), t-(1/2:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith only [h.a_pos] : 1-a ≤ 1)] at ht
      exact hline t ht
    have hw := window_integral_strip h hc 1
    change a*(∫ t in 0..(1 : ℝ),U t)=_ at hw
    rw [he, intervalIntegral.integral_sub (f := fun t : ℝ => t)
      (continuous_id.intervalIntegrable _ _) (intervalIntegrable_const (c := (1/2:ℝ))),
      integral_id, intervalIntegral.integral_const] at hw
    simp only [one_pow, smul_eq_mul] at hw
    exact (mul_right_inj' h.a_pos.ne').mp (by nlinarith only [hw])
  have hI := Erdos361.W0QuadraticGrowth.integral_le_quadratic hU hsuper hd hd'
  rw [hi] at hI
  have hterm := Erdos361.W0TerminalMass.terminal_integral_lower hc
    (fun x y hxy => sub_nonpos.mp (h.mono x y hxy))
    (fun x y hxy => by linarith only [h.lip x y hxy]) h.a_pos.le d
  rw [← window_integral_strip h hc d] at hterm
  have hud : a * U d = G d - G (d-a) := by dsimp [U, W]; rw [mul_div_cancel₀ _ h.a_pos.ne']
  have hT : G d - (∫ t in 0..d, U t) ≤ a * (U d - (U d)^2/2) := by
    apply (mul_le_mul_iff_right₀ h.a_pos).mp
    change a * G (d-a) + (G d-G (d-a))^2/2 ≤ a*(∫ t in 0..d, U t) at hterm
    rw [← hud] at hterm
    nlinarith only [hterm, mul_le_mul_of_nonneg_left hud.le h.a_pos.le,
      mul_le_mul_of_nonneg_left hud.ge h.a_pos.le]
  have hrepeat (n : ℕ) (hn : (n : ℝ)*d ≤ 1) : (n : ℝ)*W d ≤ W (n*d) := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, W, h.nonpos 0 le_rfl,
        h.nonpos (0-a) (by linarith only [h.a_pos]), sub_self, le_rfl]
    | succ n ih =>
      have hb : 0 ≤ (n : ℝ)*d := by positivity
      simp only [Nat.cast_succ, add_mul, one_mul] at hn ⊢
      have hprev := ih (by linarith only [hn, hd])
      linarith only [hprev, hadd ((n : ℝ)*d) d hb hd.le hn]
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hUbound : U d ≤ 1/(k : ℝ) := by
    dsimp only [U]
    rw [div_le_div_iff₀ h.a_pos hk₀]
    linarith only [(hrepeat k hkd).trans (hcap (k*d))]
  have hP : U d - (U d)^2/2 ≤ 1/(k : ℝ) - (1/(k : ℝ))^2/2 := by
    have h₁ : (1 : ℝ)/(k : ℝ) ≤ 1 := (div_le_one hk₀).mpr hk₁
    nlinarith only [mul_nonneg (sub_nonneg.mpr hUbound)
      (show 0 ≤ 2 - 1/(k : ℝ) - U d by linarith only [h₁, hUbound])]
  have he : a * (1/(k : ℝ) - (1/(k : ℝ))^2/2) =
      ((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by field_simp
  have hp := mul_le_mul_of_nonneg_left hP h.a_pos.le
  rw [he] at hp
  linarith only [hT, hI, hp]

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q}

private theorem single_band_bound (hΩ : TargetAdmissible Ω ν)
    {a b D : ℝ} (ha : LeastRoot.IsLeastPositive Ω a) (hroot : a ∈ Ω σ)
    (hb : b ∈ Ω ν) (hD : D ≤ 1/2) (hband : D ≤ 2*a)
    (r : ℕ) (hr : 2 ≤ r) (hcut : 1/(r : ℝ) ≤ D)
    (hbcut : a ≤ 1/((r : ℝ)+1) → b ≤ min D ((1+a)/(r : ℝ))) :
    prefixMass Ω D ≤ max (1/((r : ℝ)*(r+1))) (D-1/(r : ℝ)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ 1/(r : ℝ)).trans hcut
  by_cases had : a ≤ D
  · by_cases hac : a ≤ 1/((r : ℝ)+1)
    · let t := min D ((1+a)/(r : ℝ))
      have hct : 1/(r : ℝ) ≤ t := le_min hcut (div_le_div_of_nonneg_right (by linarith only [ha.1]) hr₀.le)
      have ht₀ : 0 ≤ t := (by positivity : 0 ≤ 1/(r : ℝ)).trans hct
      have htD : t ≤ D := min_le_left _ _
      have hbt : b ≤ t := hbcut hac
      have hrt : (r : ℝ)*t ≤ 1+a := by
        have ht : t ≤ (1+a)/(r : ℝ) := min_le_right _ _
        linarith only [(le_div_iff₀ hr₀).mp ht, mul_comm (r : ℝ) t]
      let G := prefixMass (completed Ω ν)
      let W (s : ℝ) := G s - G (s-a)
      have hrep (n : ℕ) (hn : 0 < n) (hbudget : (n : ℝ) * t ≤ 1+a) : (n : ℝ)*W t ≤ W (n*t) := by
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hz : n = 0
          · subst n; simp
          have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          simp only [Nat.cast_succ, add_mul, one_mul] at hbudget ⊢
          have hfirst := mul_le_mul_of_nonneg_right hn' ht₀
          have hs := EarlyTargetWindow.window_sum_with_target_input_closed hΩ.toZeroFibre ha.1 hroot
            hb (show b ≤ (n : ℝ)*t by linarith only [hbt, hfirst]) ht₀ hbudget
          change W ((n : ℝ)*t) + W t ≤ W ((n : ℝ)*t+t) at hs
          linarith only [ih (by omega) (by linarith only [ht₀, hbudget]), hs]
      have hR := hrep r (by omega) hrt
      have hcap : W ((r : ℝ)*t) ≤ a := by
        dsimp only [W]
        linarith only [prefixMass_lipschitz (completed Ω ν)
          (show (r : ℝ)*t-a ≤ r*t by linarith only [ha.1])]
      have hta : t-a ≤ a := by linarith only [hband, htD]
      have hta' : t-a ≤ 1/2 := by linarith only [htD, hD, ha.1]
      have hW : W t = prefixMass Ω t := by
        dsimp only [W, G]
        rw [completed_mass hΩ.toZeroFibre (htD.trans hD), completed_mass hΩ.toZeroFibre hta',
          LeastRoot.mass_zero_below hΩ ha hta, sub_zero]
      rw [hW] at hR
      have hf : prefixMass Ω t ≤ a/(r : ℝ) :=
        (le_div_iff₀ hr₀).mpr (by linarith only [hR.trans hcap, mul_comm (prefixMass Ω t) (r : ℝ)])
      have hlip := prefixMass_lipschitz Ω htD
      rcases min_cases D ((1+a)/(r : ℝ)) with ⟨he, _⟩ | ⟨he, _⟩
      · apply le_max_of_le_left
        have hc := div_le_div_of_nonneg_right hac hr₀.le
        rw [div_div, mul_comm ((r : ℝ)+1)] at hc
        change t = D at he
        rw [he] at hf
        exact hf.trans hc
      · apply le_max_of_le_right
        change t = (1+a)/(r : ℝ) at he
        simp only [he, add_div] at hlip hf
        linarith only [hlip, hf]
    · have he := centered_interval_prefix_sub_le hΩ r hr ha.1.le had
      rw [LeastRoot.mass_zero_below hΩ ha le_rfl, sub_zero] at he
      refine he.trans (max_le_max ?_ le_rfl)
      have hc : 1/(r : ℝ) - 1/((r : ℝ)+1) = 1/((r : ℝ)*(r+1)) := by field_simp; ring
      linarith only [hc, le_of_not_ge hac]
  · rw [LeastRoot.mass_zero_below hΩ ha (le_of_not_ge had)]
    exact le_max_of_le_left (by positivity)

theorem anchor_of_return_with_cut (hΩ : TargetAdmissible Ω ν)
    {a b D B c : ℝ} (ha : LeastRoot.IsLeastPositive Ω a) (hroot : a ∈ Ω σ) (hb : b ∈ Ω ν)
    (hp : Profile a (prefixMass (completed Ω ν))) (hD : 0 < D) (hD' : D ≤ 1/2)
    (k r : ℕ) (hk : 0 < k) (hkd : (k : ℝ)*D ≤ 1)
    (hr : 2 ≤ r) (hrd : 1/(r : ℝ) ≤ D)
    (hbr : a ≤ 1/((r : ℝ)+1) → b ≤ min D ((1+a)/(r : ℝ)))
    (hsmall : ∀ u : ℝ, u ≤ c → (1-u)*D^2/2 + ((2*(k:ℝ)-1)*u)/(2*(k:ℝ)^2) ≤ B)
    (hmid : c < a → a < D/2 → prefixMass (completed Ω ν) D ≤ B)
    (hbig : max (1/((r : ℝ)*(r+1))) (D-1/(r : ℝ)) ≤ B) :
    prefixMass Ω D ≤ B := by
  by_cases h₁ : a ≤ c
  · have hc : Continuous (prefixMass (completed Ω ν)) := by
      rw [show prefixMass (completed Ω ν) =
        (fun t => ∫ x in 0..t, ReturnReflection.density Ω ν x) from
        funext (mass_integral_all hΩ.toZeroFibre)]
      exact intervalIntegral.continuous_primitive (ReturnReflection.density_integrable hΩ.toZeroFibre) 0
    rw [← completed_mass hΩ.toZeroFibre hD']
    exact (small_minimum_estimate hp hc hD (by linarith only [hD']) k hk hkd).trans (hsmall _ h₁)
  by_cases h₂ : a < D/2
  · rw [← completed_mass hΩ.toZeroFibre hD']
    exact hmid (lt_of_not_ge h₁) h₂
  · exact (single_band_bound hΩ ha hroot hb hD' (by linarith only [le_of_not_gt h₂])
      r hr hrd hbr).trans hbig

private theorem anchor_of_return (hΩ : TargetAdmissible Ω ν)
    {a b D B c : ℝ} (ha : LeastRoot.IsLeastPositive Ω a) (hroot : a ∈ Ω σ) (hb : b ∈ Ω ν)
    (hp : Profile a (prefixMass (completed Ω ν))) (hD : 0 < D) (hD' : D ≤ 1/2)
    (k r : ℕ) (hk : 0 < k) (hkd : (k : ℝ)*D ≤ 1)
    (hr : 2 ≤ r) (hrd : 1/(r : ℝ) ≤ D) (hbr : b ≤ 1/(r : ℝ))
    (hsmall : ∀ u : ℝ, u ≤ c → (1-u)*D^2/2 + ((2*(k:ℝ)-1)*u)/(2*(k:ℝ)^2) ≤ B)
    (hmid : c < a → a < D/2 → prefixMass (completed Ω ν) D ≤ B)
    (hbig : max (1/((r : ℝ)*(r+1))) (D-1/(r : ℝ)) ≤ B) :
    prefixMass Ω D ≤ B := by
  refine anchor_of_return_with_cut hΩ ha hroot hb hp hD hD' k r hk hkd hr hrd ?_ hsmall hmid hbig
  intro _
  exact hbr.trans (le_min hrd
    (div_le_div_of_nonneg_right (by linarith only [ha.1]) (Nat.cast_nonneg r)))


/-- Three original C15 window rows whose source is the same actual
target time. Only their own horizons are needed. -/
theorem fourth_anchor_three_window_return (hΩ : TargetAdmissible Ω ν)
    {a b : ℝ} (ha : LeastRoot.IsLeastPositive Ω a) (ha₀ : 1/12 ≤ a) (ha₁ : a ≤ 7/60)
    (hb : b ∈ Ω ν) (hb₁ : b ≤ 7/15) :
    4*prefixMass Ω (7/30) ≤ a+3*prefixMass Ω (7/30-a) := by
  obtain ⟨z,hz⟩ := ha.2.1
  let G := prefixMass (completed Ω ν)
  let R (x : ℝ) := G x-G (x-a)
  have hrow (x y : ℝ) (hx : b ≤ x) (hy : 0 ≤ y) (hfit : x+y ≤ 1+a) : R x+R y ≤ R (x+y) :=
    EarlyTargetWindow.window_sum_with_target_input_closed hΩ.toZeroFibre ha.1 hz hb hx hy hfit
  have h₁ := hrow (a+23/60) (7/30) (by linarith only [hb₁,ha₀]) (by norm_num) (by linarith)
  have h₂ := hrow (a+37/60) (7/30) (by linarith only [hb₁,ha₀]) (by norm_num) (by linarith)
  have h₃ := hrow (37/60) (a+3/20) (by first | with_reducible exact hb₁ | linarith only [hb₁]) (by first | with_reducible exact ha₀ | linarith only [ha₀]) (by linarith)
  have hreflect (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : G (1-t)-G t = 1/2-t :=
    ReturnReflection.mass_reflection hΩ.toZeroFibre ht ht'
  have hr₁ := hreflect (23/60-a) (by first | with_reducible exact ha₁ | linarith only [ha₁]) (by first | with_reducible exact ha₀ | linarith only [ha₀])
  have hr₂ := hreflect (23/60) (by norm_num) (by norm_num)
  have hr₃ := hreflect (3/20-a) (by first | with_reducible exact ha₁ | linarith only [ha₁]) (by first | with_reducible exact ha₀ | linarith only [ha₀])
  have hr₄ := hreflect (3/20) (by norm_num) (by norm_num)
  have hr₅ := hreflect (7/30-a) (by first | with_reducible exact ha₁ | linarith only [ha₁]) (by first | with_reducible exact ha₀ | linarith only [ha₀])
  have hr₆ := hreflect (7/30) (by norm_num) (by norm_num)
  have hr₇ := hreflect (23/60+a) (by first | with_reducible exact ha₀ | linarith only [ha₀]) (by first | with_reducible exact ha₁ | linarith only [ha₁])
  have hz' : G (3/20-a) = 0 := by
    dsimp only [G]
    rw [completed_mass hΩ.toZeroFibre (by first | with_reducible exact ha₀ | linarith only [ha₀])]
    exact LeastRoot.mass_zero_below hΩ ha (by first | with_reducible exact ha₀ | linarith only [ha₀])
  have hmono : G (7/30) ≤ G (a+3/20) := prefixMass_mono _ (by first | with_reducible exact ha₀ | linarith only [ha₀])
  have hsum : 4*G (7/30) ≤ a+3*G (7/30-a) := by
    dsimp only [R] at h₁ h₂ h₃
    ring_nf at h₁ h₂ h₃ hr₁ hr₂ hr₃ hr₄ hr₅ hr₆ hr₇ hz' hmono ⊢
    linarith only [h₁,h₂,h₃,hr₁,hr₂,hr₃,hr₄,hr₅,hr₆,hr₇,hz',hmono]
  dsimp only [G] at hsum
  rwa [completed_mass hΩ.toZeroFibre (by norm_num : (7/30 : ℝ) ≤ 1/2),
    completed_mass hΩ.toZeroFibre (by linarith only [ha₀] : (7/30 : ℝ)-a ≤ 1/2)] at hsum

/-- The original high-window return guard on the attained minimum and an
actual positive target time. -/
def HasThirdReturnPayment (Ω : Q → Set ℝ) (ν : Q) : Prop :=
  ∃ a b : ℝ, LeastRoot.IsLeastPositive Ω a ∧ b ∈ Ω ν ∧ 0 < b ∧ 3*b ≤ 1+a

/-- A lawful triple at the actual target time gives both high-window
anchors and the original envelope throughout the high window. -/
theorem prefixMass_le_envelope_of_third_return (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 2/5 ≤ d) (hd' : d ≤ 1/2) (h : HasThirdReturnPayment Ω ν) :
    prefixMass Ω d ≤ envelope d := by
  obtain ⟨a, b, ha, hb, hb₀, hshort⟩ := h
  obtain ⟨z, hz⟩ := ha.2.1
  have hab := ha.2.2 ν b hb hb₀
  have hp := EarlyTargetProfile.of_model hΩ.toZeroFibre ha.1 (by linarith only [hab, hshort])
    hz ha.2.2 hb hshort
  have hcut {D : ℝ} (hD : 5/12 ≤ D) (ha' : a ≤ 1/((3 : ℕ) + 1 : ℝ)) :
      b ≤ min D ((1+a)/(3 : ℝ)) := by
    norm_num at ha'
    exact le_min (by linarith only [hshort, ha', hD]) (by first | with_reducible exact hshort | linarith only [hshort])
  have h59 : prefixMass Ω (59/140) ≤ 1/10 := by
    refine anchor_of_return_with_cut (c := 439/11219) hΩ ha hz hb hp (by norm_num) (by norm_num) 2 3
      (by decide) (by norm_num) (by decide) (by norm_num) (hcut (by norm_num)) ?_ ?_ (by norm_num)
    · intro u hu; norm_num at *; linarith only [hu]
    · intro hlo hhi
      exact Erdos361.W0CertifiedCorners.profile_corner_59_140 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
  have h37 : prefixMass Ω (37/84) ≤ 3/28 := by
    refine anchor_of_return_with_cut (c := 143/3923) hΩ ha hz hb hp (by norm_num) (by norm_num) 2 3
      (by decide) (by norm_num) (by decide) (by norm_num) (hcut (by norm_num)) ?_ ?_ (by norm_num)
    · intro u hu; norm_num at *; linarith only [hu]
    · intro hlo hhi
      exact Erdos361.W0CertifiedCorners.profile_corner_37_84 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
  by_cases h : d ≤ 59/140
  · exact (prefixMass_mono Ω h).trans (h59.trans (Erdos361.W0Propagation.lower_piece_40 d hd h))
  by_cases h' : d ≤ 3/7
  · apply le_trans _ (Erdos361.W0Propagation.lower_piece_41 d (le_of_not_ge h) h')
    linarith only [prefixMass_lipschitz Ω (le_of_not_ge h), h59]
  by_cases h'' : d ≤ 37/84
  · exact (prefixMass_mono Ω h'').trans
      (h37.trans (Erdos361.W0Propagation.lower_piece_42 d (le_of_not_ge h') h''))
  apply le_trans _ (Erdos361.W0Propagation.lower_piece_43 d (le_of_not_ge h'') hd')
  linarith only [prefixMass_lipschitz Ω (le_of_not_ge h''), h37]

/-- A positive actual target return no later than the left edge of one
of the four original intervals provides the complete envelope payer. -/
def HasShortTargetPayment (Ω : Q → Set ℝ) (ν : Q) (d : ℝ) : Prop :=
  ∃ b ∈ Ω ν, 0 < b ∧
    ((1/6 ≤ d ∧ b ≤ 1/6) ∨ (1/5 ≤ d ∧ b ≤ 1/5) ∨
      (1/4 ≤ d ∧ b ≤ 1/4) ∨ (1/3 ≤ d ∧ b ≤ 1/3))

/-- The eight supported anchors give the original continuous envelope on
each full interval under its actual target-clock guard. -/
theorem prefixMass_le_envelope_of_short_target (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd' : d ≤ 1/2) (h : HasShortTargetPayment Ω ν d) : prefixMass Ω d ≤ envelope d := by
  obtain ⟨b, hb, hb₀, hband⟩ := h
  have hb₃ : b ≤ 1/3 := by
    rcases hband with h | h | h | h <;> linarith only [h.2]
  obtain ⟨ε, hε, hgap⟩ := positive_gap_of_early_target hΩ hb hb₀ (by first | with_reducible exact hb₃ | linarith only [hb₃])
  obtain ⟨a, ha⟩ := least_positive_of_uniform_gap hΩ.closed hε hgap ⟨ν, b, hb, hb₀⟩
  obtain ⟨z, hz⟩ := ha.2.1
  have hab := ha.2.2 ν b hb hb₀
  have hp := EarlyTargetProfile.of_model hΩ.toZeroFibre ha.1 (by linarith only [hab, hb₃])
    hz ha.2.2 hb (by linarith only [ha.1, hb₃])
  by_cases hhigh : 1/3 ≤ d
  · have hb' : b ≤ 1/3 := hb₃
    have h23 : prefixMass Ω (23/60) ≤ 1/12 := by
      refine anchor_of_return (c := 71/2171) hΩ ha hz hb hp (by norm_num) (by norm_num) 2 3
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_23_60 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    have h59 : prefixMass Ω (59/140) ≤ 1/10 := by
      refine anchor_of_return (c := 439/11219) hΩ ha hz hb hp (by norm_num) (by norm_num) 2 3
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_59_140 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    have h37 : prefixMass Ω (37/84) ≤ 3/28 := by
      refine anchor_of_return (c := 143/3923) hΩ ha hz hb hp (by norm_num) (by norm_num) 2 3
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_37_84 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    exact prefixMass_upper_of_three_anchors Ω h23 h59 h37 hhigh hd'
  have hd₃ : d ≤ 1/3 := le_of_not_ge hhigh
  have hband : (1/6 ≤ d ∧ b ≤ 1/6) ∨ (1/5 ≤ d ∧ b ≤ 1/5) ∨ (1/4 ≤ d ∧ b ≤ 1/4) := by
    rcases hband with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hhigh h.1).elim
  by_cases hmiddle : 1/4 ≤ d
  · have hb' : b ≤ 1/4 := by
      rcases hband with h | h | h <;> linarith only [h.2]
    have h79 : prefixMass Ω (79/280) ≤ 1/20 := by
      refine anchor_of_return (c := 351/8191) hΩ ha hz hb hp (by norm_num) (by norm_num) 3 4
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_79_280 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    have h921 : prefixMass Ω (921/3080) ≤ 3/56 := by
      refine anchor_of_return (c := 1513431/39797831) hΩ ha hz hb hp (by norm_num) (by norm_num) 3 4
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_921_3080 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    have h67 : prefixMass Ω (67/220) ≤ 3/55 := by
      refine anchor_of_return (c := 7119/201599) hΩ ha hz hb hp (by norm_num) (by norm_num) 3 4
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num; linarith only [hb']) ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_67_220 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    exact prefixMass_middle_of_three_anchors Ω h79 h921 h67 hmiddle hd₃
  have hd₄ : d ≤ 1/4 := le_of_not_ge hmiddle
  have hband : (1/6 ≤ d ∧ b ≤ 1/6) ∨ (1/5 ≤ d ∧ b ≤ 1/5) := by
    rcases hband with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hmiddle h.1).elim
  by_cases hd : 1/5 ≤ d
  · have hb' : b ≤ 1/5 := by
      rcases hband with h | h <;> linarith only [h.2]
    have h730 : prefixMass Ω (7/30) ≤ 1/30 := by
      refine anchor_of_return (c := 44/1379) hΩ ha hz hb hp (by norm_num) (by norm_num) 4 5
        (by decide) (by norm_num) (by decide) (by norm_num) (by simpa using hb') ?_ ?_ (by norm_num)
      · intro u hu; norm_num at *; linarith only [hu]
      · intro hlo hhi
        exact Erdos361.W0CertifiedCorners.profile_corner_7_30 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
    by_cases h : d ≤ 7/30
    · exact ((prefixMass_mono Ω h).trans h730).trans
        (Erdos361.W0Propagation.lower_piece_30 d hd h)
    exact (by linarith only [prefixMass_lipschitz Ω (le_of_not_ge h), h730] :
      prefixMass Ω d ≤ d + (-1/5)).trans (Erdos361.W0Propagation.lower_piece_31 d (le_of_not_ge h) hd₄)
  obtain ⟨hlo, hb'⟩ := hband.resolve_right (fun h => hd h.1)
  have h421 : prefixMass Ω (4/21) ≤ 1/42 := by
    refine anchor_of_return (c := 125/3569) hΩ ha hz hb hp (by norm_num) (by norm_num) 5 6
      (by decide) (by norm_num) (by decide) (by norm_num) (by simpa using hb') ?_ ?_ (by norm_num)
    · intro u hu; norm_num at *; linarith only [hu]
    · intro hlo hhi
      exact Erdos361.W0CertifiedCorners.profile_corner_4_21 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])
  by_cases h : d ≤ 4/21
  · exact ((prefixMass_mono Ω h).trans h421).trans
      (Erdos361.W0Propagation.lower_piece_28 d hlo h)
  exact (by linarith only [prefixMass_lipschitz Ω (le_of_not_ge h), h421] :
    prefixMass Ω d ≤ d + (-1/6)).trans
      (Erdos361.W0Propagation.lower_piece_29 d (le_of_not_ge h) (le_of_not_ge hd))

def HasEarlyTargetPayment (Ω : Q → Set ℝ) (ν : Q) (d : ℝ) : Prop :=
  HasShortTargetPayment Ω ν d ∨ (2/5 ≤ d ∧ HasThirdReturnPayment Ω ν)

theorem prefixMass_le_envelope_of_early_target (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : d ≤ 1/2) (h : HasEarlyTargetPayment Ω ν d) : prefixMass Ω d ≤ envelope d :=
  h.elim (prefixMass_le_envelope_of_short_target hΩ hd)
    (fun hhigh => prefixMass_le_envelope_of_third_return hΩ hhigh.1 hd hhigh.2)

private theorem low_bearing_time (hΩ : TargetAdmissible Ω ν)
    {a d : ℝ} (ha : 0 < a) (hroot : a ∈ Ω σ) (hcarrier : ν ∈ AddSubgroup.zmultiples σ)
    (hd : 0 < d) (hd' : d ≤ 1/6) (ha' : a ≤ d/9) : prefixMass Ω d ≤ envelope d := by
  let n := ⌊1/d⌋₊
  have htwo : (2 : ℝ) ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith only [hd'])
  have hn : 2 ≤ n := by
    exact (Nat.le_floor_iff (by positivity : 0 ≤ 1/d)).mpr (by simpa using htwo)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnd := Nat.floor_le (show (0 : ℝ) ≤ 1/d by positivity)
  change (n : ℝ) ≤ 1/d at hnd
  have hdn : d ≤ 1/(n : ℝ) := by
    exact (le_div_iff₀ hn₀).mpr (by linarith only [(le_div_iff₀ hd).mp hnd, mul_comm d (n : ℝ)])
  have hnext := Nat.lt_floor_add_one (1/d)
  change 1/d < (n : ℝ) + 1 at hnext
  have hstep : 1/(n : ℝ) ≤ 6*d/5 := by
    apply (div_le_iff₀ hn₀).mpr
    have hfit := (div_lt_iff₀ hd).mp hnext
    rw [add_mul, one_mul] at hfit
    nlinarith only [hfit, hd']
  have hcoef : (2*(n : ℝ)-1)/(2*(n : ℝ)^2) ≤ 1/(n : ℝ) := by
    field_simp
    nlinarith only [hn₀]
  have hmass := Erdos361.C9Long.any_bearing_root hΩ.toZeroFibre ha
    (by linarith only [hd', ha']) hroot hcarrier n hn hd hdn
  rw [show (2*(n : ℝ)-1)*a/(2*(n : ℝ)^2) =
    a*((2*(n : ℝ)-1)/(2*(n : ℝ)^2)) by ring] at hmass
  have hdens : prefixMass Ω d ≤ (19/30)*d^2 := by
    nlinarith only [hmass, mul_nonneg ha.le (sq_nonneg d),
      mul_le_mul_of_nonneg_left (hcoef.trans hstep) ha.le,
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ 6*d/5 by positivity)]
  have hden : (1+d)*(1+2*d) ≤ 14/9 := by
    have h := mul_le_mul (show 1+d ≤ 7/6 by linarith only [hd'])
      (show 1+2*d ≤ 4/3 by linarith only [hd']) (show 0 ≤ 1+2*d by positivity)
      (show 0 ≤ (7/6 : ℝ) by positivity)
    norm_num at h ⊢
    exact h
  have hcomparison : (19/30)*d^2 ≤ d^2/((1+d)*(1+2*d)) := by
    calc
      (19/30)*d^2 ≤ d^2/(14/9) := by nlinarith only [sq_nonneg d]
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) hden
  exact hdens.trans (hcomparison.trans (Erdos361.W0SmallCutoff.rational_envelope_lower hd))

/-- An actual bearing time qualifies by its label alone. Its positive lower
prefix need not vanish, and the point need not be a global minimum. -/
def HasEarlyBearingPayment (Ω : Q → Set ℝ) (ν : Q) (d : ℝ) : Prop :=
  ∃ a σ, 0 < a ∧ a ∈ Ω σ ∧ ν ∈ AddSubgroup.zmultiples σ ∧
    ((d ≤ 1/6 ∧ a ≤ d/9) ∨ (1/6 ≤ d ∧ a ≤ 44/1379))

theorem prefixMass_le_envelope_of_early_bearing (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (h : HasEarlyBearingPayment Ω ν d) :
    prefixMass Ω d ≤ envelope d := by
  obtain ⟨a, z, ha, hroot, hcarrier, hlo | hhi⟩ := h
  · exact low_bearing_time hΩ ha hroot hcarrier hd hlo.1 hlo.2
  have anchor {D B : ℝ} := bearing_time_anchor (D := D) (B := B) hΩ ha
    (by linarith only [hhi.2]) hhi.2 hroot hcarrier
  by_cases h₃ : 1/3 ≤ d
  · have h23 : prefixMass Ω (23/60) ≤ 1/12 :=
      anchor 2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h59 : prefixMass Ω (59/140) ≤ 1/10 :=
      anchor 2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h37 : prefixMass Ω (37/84) ≤ 3/28 :=
      anchor 2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact prefixMass_upper_of_three_anchors Ω h23 h59 h37 h₃ hd'
  by_cases h₄ : 1/4 ≤ d
  · have h79 : prefixMass Ω (79/280) ≤ 1/20 :=
      anchor 3 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h921 : prefixMass Ω (921/3080) ≤ 3/56 :=
      anchor 3 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h67 : prefixMass Ω (67/220) ≤ 3/55 :=
      anchor 3 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact prefixMass_middle_of_three_anchors Ω h79 h921 h67 h₄ (le_of_not_ge h₃)
  by_cases h₅ : 1/5 ≤ d
  · have h730 : prefixMass Ω (7/30) ≤ 1/30 :=
      anchor 4 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases h : d ≤ 7/30
    · exact (prefixMass_mono Ω h).trans (h730.trans (Erdos361.W0Propagation.lower_piece_30 d h₅ h))
    apply le_trans _ (Erdos361.W0Propagation.lower_piece_31 d (le_of_not_ge h) (le_of_not_ge h₄))
    linarith only [prefixMass_lipschitz Ω (le_of_not_ge h), h730]
  have h421 : prefixMass Ω (4/21) ≤ 1/42 :=
    anchor 5 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h : d ≤ 4/21
  · exact (prefixMass_mono Ω h).trans (h421.trans (Erdos361.W0Propagation.lower_piece_28 d hhi.1 h))
  apply le_trans _ (Erdos361.W0Propagation.lower_piece_29 d (le_of_not_ge h) (le_of_not_ge h₅))
  linarith only [prefixMass_lipschitz Ω (le_of_not_ge h), h421]

def HasEarlyPayment (Ω : Q → Set ℝ) (ν : Q) (d : ℝ) : Prop :=
  HasEarlyTargetPayment Ω ν d ∨ HasEarlyBearingPayment Ω ν d ∨ HasQualifiedMinimum Ω ν

theorem prefixMass_le_envelope_of_early_payment (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (h : HasEarlyPayment Ω ν d) : prefixMass Ω d ≤ envelope d :=
  h.elim (prefixMass_le_envelope_of_early_target hΩ hd')
    (fun hroot => hroot.elim (prefixMass_le_envelope_of_early_bearing hΩ hd hd')
      (prefixMass_le_envelope_of_qualifiedMinimum hΩ hd hd'))

end Erdos361.Final.EarlyTargetAnchors

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetAnchors.prefixMass_le_envelope_of_short_target
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetAnchors.prefixMass_le_envelope_of_third_return
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetAnchors.fourth_anchor_three_window_return
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetAnchors.prefixMass_le_envelope_of_early_payment
