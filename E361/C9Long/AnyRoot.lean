module
public import BearingGap.WindowSum
public import LocalPayment.Quotient
public import W0Lean.QuadraticGrowth
public import W0Lean.TerminalMass

@[expose] public section


noncomputable section
open Set MeasureTheory
namespace Erdos361.C9Long
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre

def window (G : ℝ → ℝ) (a t : ℝ) : ℝ := (G t-G (t-a))/a
def primitive (G : ℝ → ℝ) (a d : ℝ) : ℝ := ∫ t in 0..d,window G a t

theorem window_strip {G : ℝ → ℝ} (hg : Continuous G)
    (hn : ∀ t, t ≤ 0 → G t=0) {a : ℝ} (ha : 0<a) (d : ℝ) :
    a*primitive G a d=∫ t in d-a..d,G t := by
  have hz : (∫ t in -a..0,G t)=0 := by
    have he : (∫ t in -a..0,G t)=∫ _t in -a..0,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : -a≤0)] at ht
      exact hn t ht.2
    simpa using he
  have hs : IntervalIntegrable (fun t => G (t-a)) volume 0 d :=
    (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 d
  have hl := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-a) 0) (hg.intervalIntegrable (μ := volume) 0 (d-a))
  have hr := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (d-a)) (hg.intervalIntegrable (μ := volume) (d-a) d)
  unfold primitive window
  rw [intervalIntegral.integral_div,mul_div_cancel₀ _ ha.ne',
    intervalIntegral.integral_sub (hg.intervalIntegrable (μ := volume) 0 d) hs,
    intervalIntegral.integral_comp_sub_right]
  simp only [zero_sub] at *
  linarith

/-- Retains early mass and pays it against the terminal-window capacity. -/
theorem functional_any_root {G : ℝ → ℝ} (hg : Continuous G) (hm : Monotone G)
    (hl : ∀ x y, x≤y → G y≤G x+(y-x))
    (hn : ∀ t, t≤0 → G t=0)
    (href : ∀ t, 0≤t → t≤1 → G (1-t)-G t=1/2-t)
    {a d r : ℝ} (ha : 0<a) (ha2 : a≤1/2) (hd : 0<d)
    (hr : 0<r) (hr2 : r≤1/2) (hdr : d≤r)
    (hs : ∀ x y, 0≤x → 0≤y → x+y≤1 → window G a x+window G a y≤window G a (x+y))
    (hcap : window G a d≤(1-G a/a)*r) :
    G d≤(1-a)*d^2/2+a*(r-r^2/2) := by
  let f := G a/a
  let z := window G a d
  let e := (1-f)*r
  have hf0 : 0≤f := div_nonneg (by have hh := hm ha.le; rw [hn 0 le_rfl] at hh; exact hh) ha.le
  have hf1 : f≤1 := by
    have hh := hl 0 a ha.le
    rw [hn 0 le_rfl] at hh
    exact (div_le_one ha).mpr (by linarith)
  have hwc : Continuous (window G a) :=
    (hg.sub (hg.comp (continuous_id.sub continuous_const))).div_const a
  have hearly := Erdos361.W0QuadraticGrowth.twice_integral_le hwc hs ha.le (by linarith : a≤1)
  have hshort : (∫ t in 0..a,window G a t)=(∫ t in 0..a,G t)/a := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha.le] at ht
    simp [window,hn (t-a) (by linarith [ht.2])]
  have hwa : window G a a=f := by simp [window,f,hn 0 le_rfl]
  rw [hshort,hwa] at hearly
  have hi : 2*(∫ t in 0..a,G t)≤a^2*f := by
    have hh := (mul_le_mul_iff_of_pos_right ha).mpr hearly
    nlinarith [div_mul_cancel₀ (∫ t in 0..a,G t) ha.ne']
  have hreflection : (∫ t in (1-a)..1,G t)=
      (∫ t in 0..a,G t)+(1-a)*a/2 := by
    have he : (∫ t in (1-a)..1,G t)=∫ t in (1-a)..1,G (1-t)+t-1/2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : 1-a≤1)] at ht
      have hh := href t (by linarith [ht.1]) ht.2
      linarith
    rw [he,intervalIntegral.integral_sub (f := fun t : ℝ => G (1-t)+t) (g := fun _ : ℝ => 1/2)
      (((hg.comp (continuous_const.sub continuous_id)).add continuous_id).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1/2:ℝ))),
      intervalIntegral.integral_add (f := fun t : ℝ => G (1-t)) (g := fun t : ℝ => t) ((hg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_left,integral_id]
    simp only [sub_self,sub_sub_cancel,one_pow,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hj1 : primitive G a 1≤(1-a+a*f)/2 := by
    have hh := window_strip hg hn ha 1
    rw [hreflection] at hh
    nlinarith
  have hquad := Erdos361.W0QuadraticGrowth.integral_le_quadratic hwc hs hd (by linarith : d≤1)
  change primitive G a d≤d^2*primitive G a 1 at hquad
  have hj : primitive G a d≤d^2*(1-a+a*f)/2 := by
    have hh := mul_le_mul_of_nonneg_left hj1 (sq_nonneg d)
    nlinarith
  have hterm := Erdos361.W0TerminalMass.terminal_integral_lower hg hm hl ha.le d
  rw [← window_strip hg hn ha d] at hterm
  have hzEq : a*z=G d-G (d-a) := by dsimp [z,window]; field_simp
  rw [← hzEq] at hterm
  have hterm' : G d-primitive G a d≤a*(z-z^2/2) := by
    have he := congrArg (fun t : ℝ => a*t) hzEq
    have hp : 0≤a*(a*(z-z^2/2)-(G d-primitive G a d)) := by nlinarith
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ha).mp hp)
  have hz0 : 0≤z := div_nonneg (sub_nonneg.mpr (hm (by linarith : d-a≤d))) ha.le
  have hze : z≤e := hcap
  have he0 : 0≤e := by dsimp [e]; positivity
  have he1 : e≤1 := by dsimp [e]; nlinarith
  have hphi : z-z^2/2≤e-e^2/2 := by
    nlinarith [mul_nonneg (by linarith : 0≤e-z) (by linarith : 0≤2-e-z)]
  have hp := mul_le_mul_of_nonneg_left hphi ha.le
  have hcoef : d^2/2-r+r^2≤0 := by
    nlinarith [mul_nonneg (by linarith : 0≤r-d) (by linarith : 0≤r+d),
      mul_nonneg hr.le (by linarith : 0≤1/2-r)]
  have hcor := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hf0) hcoef
  have hneg : 0≤a*f^2*r^2/2 := by positivity
  have hident : d^2*(1-a+a*f)/2+a*(e-e^2/2)=
      (1-a)*d^2/2+a*(r-r^2/2)+a*f*(d^2/2-r+r^2)-a*f^2*r^2/2 := by
    dsimp [e]; ring
  linarith

open Erdos361.BearingCompletion Erdos361.BearingRootWindows
open Erdos361.BearingReflectionMass Erdos361.BearingWindowSum
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

/-- The root need not be earliest; all actual mass below a is retained. -/
theorem any_bearing_root_trivial (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ) ∈ Ω g → g=0) {a d : ℝ} {sigma : Q}
    (ha : 0<a) (ha2 : a≤1/2) (hroot : a ∈ Ω sigma)
    (hcarrier : nu ∈ AddSubgroup.zmultiples sigma)
    (n : ℕ) (hn : 2≤n) (hd : 0<d) (hdn : d≤1/(n:ℝ)) :
    prefixMass Ω d≤(1-a)*d^2/2+(2*(n:ℝ)-1)*a/(2*(n:ℝ)^2) := by
  let G := prefixMass (completed Ω nu)
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hr : 0<1/(n:ℝ) := by positivity
  have hr2 : 1/(n:ℝ)≤1/2 := by rw [div_le_div_iff₀ hnp (by norm_num : (0:ℝ)<2)]; linarith
  have hd2 : d≤1/2 := hdn.trans hr2
  have hg : Continuous G := by
    have he : G=(fun t => ∫ x in 0..t,density Ω nu x) := funext (mass_integral_all hΩ)
    rw [he]
    exact intervalIntegral.continuous_primitive (density_integrable hΩ) 0
  have hs : ∀ x y, 0≤x → 0≤y → x+y≤1 → window G a x+window G a y≤window G a (x+y) := by
    intro x y hx hy hxy
    have hh := window_sum hΩ hz ha hroot hcarrier hx hy hxy
    have hdiv := div_le_div_of_nonneg_right hh ha.le
    simpa [window,add_div,G] using hdiv
  have hwmono : Monotone (window G a) := by
    intro x y hxy
    exact div_le_div_of_nonneg_right (window_monotone hΩ hz hroot hxy) ha.le
  have hnd : (n:ℝ)*d≤1 := by have hh := (le_div_iff₀ hnp).mp hdn; nlinarith
  have hrep : ∀ k : ℕ, k≤n → (k:ℝ)*window G a d≤window G a ((k:ℝ)*d) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [window,G,mass_nonpos (by linarith : -a≤0), mass_nonpos (show (0:ℝ)≤0 from le_rfl)]
    | succ k ih =>
      intro hkn
      have hkc : (k+1:ℝ)≤n := by exact_mod_cast hkn
      have hsum : (k:ℝ)*d+d≤1 := by nlinarith
      have hh := hs ((k:ℝ)*d) d (by positivity) hd.le hsum
      have hi := ih (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      nlinarith
  have hw1 : window G a 1=1-G a/a := by
    have hh := mass_reflection hΩ ha.le (by linarith : a≤1)
    have h1 := mass_one hΩ
    change G (1-a)-G a=1/2-a at hh
    change G 1=1/2 at h1
    unfold window
    rw [h1]
    apply (div_eq_iff ha.ne').mpr
    have he : (G a/a)*a=G a := div_mul_cancel₀ _ ha.ne'
    nlinarith
  have hcap : window G a d≤(1-G a/a)*(1/(n:ℝ)) := by
    have hh := (hrep n le_rfl).trans (hwmono hnd)
    rw [hw1] at hh
    have ht : window G a d≤(1-G a/a)/(n:ℝ) := (le_div_iff₀ hnp).mpr (by nlinarith)
    simpa [div_eq_mul_inv] using ht
  have hh := functional_any_root hg (fun _ _ h => prefixMass_mono _ h)
    (fun _ _ h => prefixMass_lipschitz _ h) (fun t ht => mass_nonpos ht)
    (fun t ht ht1 => mass_reflection hΩ ht ht1) ha ha2 hd hr hr2 hdn hs hcap
  dsimp only [G] at hh
  rw [completed_mass hΩ hd2] at hh
  have he : a*(1/(n:ℝ)-(1/(n:ℝ))^2/2)=(2*(n:ℝ)-1)*a/(2*(n:ℝ)^2) := by
    field_simp <;> ring
  rwa [he] at hh

/-- Zero-time quotienting preserves both the actual root and the normalized score. -/
theorem any_bearing_root (hΩ : TargetAdmissible Ω nu) {a d : ℝ} {sigma : Q}
    (ha : 0<a) (ha2 : a≤1/2) (hroot : a ∈ Ω sigma)
    (hcarrier : nu ∈ AddSubgroup.zmultiples sigma)
    (n : ℕ) (hn : 2≤n) (hd : 0<d) (hdn : d≤1/(n:ℝ)) :
    prefixMass Ω d≤(1-a)*d^2/2+(2*(n:ℝ)-1)*a/(2*(n:ℝ)^2) := by
  classical
  let pi := QuotientAddGroup.mk' (Erdos361.BearingGap.zeroTimes hΩ)
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hcarrier
  have hqc : pi nu ∈ AddSubgroup.zmultiples (pi sigma) := by
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k,?_⟩
    simpa [map_zsmul] using congrArg pi hk
  have hqr : a ∈ Erdos361.LocalQuotient.quotientFiber hΩ (pi sigma) := by
    exact ⟨sigma,rfl,hroot⟩
  have hh := any_bearing_root_trivial (Erdos361.LocalQuotient.quotient_admissible hΩ)
    (fun g hg => (Erdos361.LocalQuotient.quotient_zero_iff hΩ g).mp hg)
    ha ha2 hqr hqc n hn hd hdn
  simpa only [Erdos361.LocalQuotient.quotient_mass] using hh


end Erdos361.C9Long
