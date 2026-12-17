module
public import Erdos361Final.BetaReturnCompletion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section


/-! The scalar reflection identity of the actual Borel completion. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnReflection
open Erdos361.W0Contract Erdos361.Final.ReturnCompletion Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

def occupancy (Ω : Q → Set ℝ) (nu g : Q) : ℝ → ℝ :=
  (completed Ω nu g).indicator (fun _ => 1)

def density (Ω : Q → Set ℝ) (nu : Q) (t : ℝ) : ℝ :=
  (∑ g : Q, occupancy Ω nu g t) / (Fintype.card Q : ℝ)

private theorem complement_low (g : Q) {t : ℝ} (ht : 0<t) (hh : t<1/2) :
    1-t ∈ completed Ω nu (nu-g) ↔ t ∉ completed Ω nu g := by
  have h1 : ¬ 1-t ≤ (1/2 : ℝ) := by linarith
  have h2 : (1/2 : ℝ)<1-t := by linarith
  have h3 : 1-t<1 := by linarith
  have h4 : ¬ 1-t=1 := by linarith
  have h5 : ¬ 1<1-t := by linarith
  have h6 : t≤(1/2 : ℝ) := hh.le
  have h7 : ¬ (1/2 : ℝ)<t := by linarith
  have h8 : ¬ t=1 := by linarith
  have h9 : ¬ 1<t := by linarith
  have he : 1-(1-t)=t := by ring
  simp only [completed, Set.mem_ofPred_eq, h1,h2,h3,h4,h5,h6,h7,h8,h9,he,sub_sub_cancel]
  simp

private theorem occupancy_pair_low (g : Q) {t : ℝ} (ht : 0<t) (hh : t<1/2) :
    occupancy Ω nu g t + occupancy Ω nu (nu-g) (1-t) = 1 := by
  classical
  have hc := complement_low (Ω := Ω) (nu := nu) g ht hh
  by_cases hm : t ∈ completed Ω nu g
  · have hn : 1-t ∉ completed Ω nu (nu-g) := fun hx => (hc.mp hx) hm
    simp [occupancy, hm, hn]
  · have hy : 1-t ∈ completed Ω nu (nu-g) := hc.mpr hm
    simp [occupancy, hm, hy]

theorem occupancy_pair (g : Q) {t : ℝ} (ht : 0<t) (h1 : t<1) (hh : t≠1/2) :
    occupancy Ω nu g t + occupancy Ω nu (nu-g) (1-t) = 1 := by
  rcases lt_or_gt_of_ne hh with hl | hr
  · exact occupancy_pair_low g ht hl
  · have h := occupancy_pair_low (Ω := Ω) (nu := nu) (nu-g) (t := 1-t) (by linarith) (by linarith)
    have he : 1-(1-t)=t := by ring
    simpa [he, add_comm] using h

theorem density_pair {t : ℝ} (ht : 0<t) (h1 : t<1) (hh : t≠1/2) :
    density Ω nu t + density Ω nu (1-t) = 1 := by
  classical
  have hs := Finset.sum_congr rfl (fun g (_ : g ∈ (Finset.univ : Finset Q)) => occupancy_pair (Ω := Ω) (nu := nu) g ht h1 hh)
  rw [Finset.sum_add_distrib] at hs
  have hp := Equiv.sum_comp (Equiv.subLeft nu) (fun g => occupancy Ω nu g (1-t))
  simp only [Equiv.subLeft_apply] at hp
  rw [hp] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  unfold density
  rw [← add_div,hs,div_self (ne_of_gt (card_pos' (Q := Q)))]

theorem occupancy_integrable (hΩ : TargetAdmissible Ω nu) (g : Q) (a b : ℝ) :
    IntervalIntegrable (occupancy Ω nu g) volume a b := by
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := a) (b := b)).def'.indicator
    (completed_measurable hΩ g)

theorem density_integrable (hΩ : TargetAdmissible Ω nu) (a b : ℝ) :
    IntervalIntegrable (density Ω nu) volume a b := by
  change IntervalIntegrable (fun t => (∑ g : Q, occupancy Ω nu g t) / (Fintype.card Q : ℝ)) volume a b
  have hs := IntervalIntegrable.sum (Finset.univ : Finset Q) (fun g _ => occupancy_integrable hΩ g a b)
  simpa [density, Finset.sum_apply] using hs.div_const (Fintype.card Q : ℝ)

private theorem occupancy_integral (hΩ : TargetAdmissible Ω nu) (g : Q) {d : ℝ} (hd : 0≤d) :
    (∫ t in 0..d, occupancy Ω nu g t) = intervalMass (completed Ω nu g) d := by
  unfold intervalMass
  rw [intervalIntegral.integral_of_le hd]
  unfold occupancy
  rw [setIntegral_indicator (completed_measurable hΩ g),setIntegral_const]
  simp only [smul_eq_mul,mul_one,Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := d)] with t ht
  change (t ∈ Ioc 0 d ∧ t ∈ completed Ω nu g) ↔ (t ∈ completed Ω nu g ∧ t ∈ Icc 0 d)
  rw [ht]; tauto

theorem mass_integral (hΩ : TargetAdmissible Ω nu) {d : ℝ} (hd : 0≤d) :
    prefixMass (completed Ω nu) d = ∫ t in 0..d, density Ω nu t := by
  unfold density prefixMass
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (fun g _ => occupancy_integrable hΩ g 0 d)]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact (occupancy_integral hΩ g hd).symm

/-- Integrating the pointwise complement relation is legitimate despite the
exceptional boundary points 0, 1/2 and 1. -/
private theorem integral_pair (hΩ : TargetAdmissible Ω nu) {d : ℝ} (hd0 : 0≤d) (hd1 : d≤1) :
    (∫ t in 0..d, density Ω nu t) + (∫ t in (1-d)..1, density Ω nu t) = d := by
  have hr : IntervalIntegrable (fun t => density Ω nu (1-t)) volume 0 d := by
    have h := (density_integrable hΩ 1 (1-d)).comp_sub_left 1
    simpa using h
  have hc : (∫ t in 0..d, density Ω nu t + density Ω nu (1-t)) = ∫ _t in 0..d, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ), volume.ae_ne (1/2:ℝ)] with t h1 hh
    intro ht
    rw [Set.uIoc_of_le hd0] at ht
    exact density_pair ht.1 (lt_of_le_of_ne (ht.2.trans hd1) h1) hh
  rw [intervalIntegral.integral_add (density_integrable hΩ 0 d) hr,
    intervalIntegral.integral_comp_sub_left, sub_zero] at hc
  simpa using hc

theorem mass_one (hΩ : TargetAdmissible Ω nu) : prefixMass (completed Ω nu) 1 = 1/2 := by
  have h := integral_pair hΩ (d := 1) (by norm_num) (by norm_num)
  rw [sub_self] at h
  rw [mass_integral hΩ (by norm_num)]
  linarith

/-- The actual completion mass, not an abstract G assumed to reflect. -/
theorem mass_reflection (hΩ : TargetAdmissible Ω nu) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    prefixMass (completed Ω nu) (1-t) - prefixMass (completed Ω nu) t = 1/2-t := by
  have hp := integral_pair hΩ ht0 ht1
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hΩ 0 (1-t)) (density_integrable hΩ (1-t) 1)
  have h1 := mass_one hΩ
  rw [mass_integral hΩ (by norm_num)] at h1
  rw [mass_integral hΩ (by linarith),mass_integral hΩ ht0]
  linarith

end Erdos361.Final.ReturnReflection
