module
public import W0Lean.WindowEstimates
public import W0Lean.QuadraticGrowth

@[expose] public section


/-! The integral of the actual normalized window and its endpoint value. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0WindowIntegral
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows Erdos361.W0ReflectionMass Erdos361.W0WindowEstimates
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

def windowIntegral (Ω : Q → Set ℝ) (a d : ℝ) : ℝ := ∫ t in 0..d,normalizedWindow Ω a t

theorem mass_continuous (hΩ : Admissible Ω) : Continuous (prefixMass (completed Ω)) := by
  have he : prefixMass (completed Ω)=(fun t => ∫ x in 0..t,density Ω x) := funext (mass_integral_all hΩ)
  rw [he]
  exact intervalIntegral.continuous_primitive (density_integrable hΩ) 0

theorem window_continuous (hΩ : Admissible Ω) (a : ℝ) : Continuous (normalizedWindow Ω a) :=
  ((mass_continuous hΩ).sub ((mass_continuous hΩ).comp (continuous_id.sub continuous_const))).div_const a

/-- Cancellation of the sliding integrals; mass at negative times is zero. -/
theorem window_integral_strip (hΩ : Admissible Ω) {a : ℝ} (ha : 0<a) (d : ℝ) :
    a*windowIntegral Ω a d=∫ t in d-a..d,prefixMass (completed Ω) t := by
  let G := prefixMass (completed Ω)
  have hg : Continuous G := mass_continuous hΩ
  have hn : (∫ t in -a..0,G t)=0 := by
    have he : (∫ t in -a..0,G t)=(∫ _t in -a..0,(0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : -a≤0)] at ht
      exact mass_nonpos ht.2
    simpa using he
  have hshift : IntervalIntegrable (fun t => G (t-a)) volume 0 d :=
    (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 d
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) (-a) 0)
    (hg.intervalIntegrable (μ := volume) 0 (d-a))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 (d-a))
    (hg.intervalIntegrable (μ := volume) (d-a) d)
  unfold windowIntegral normalizedWindow
  change a*(∫ t in 0..d,(G t-G (t-a))/a)=_
  rw [intervalIntegral.integral_div,mul_div_cancel₀ _ ha.ne',
    intervalIntegral.integral_sub (hg.intervalIntegrable (μ := volume) 0 d) hshift,
    intervalIntegral.integral_comp_sub_right]
  simp only [zero_sub] at *
  linarith

/-- The actual reflection law and minimum determine the endpoint integral. -/
theorem window_integral_one (hΩ : Admissible Ω) {a : ℝ} (ha : 0<a) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t) : windowIntegral Ω a 1=(1-a)/2 := by
  have hzero := mass_at_minimum hΩ ha2 hmin
  have hline (t : ℝ) (ht : t∈Icc (1-a) 1) : prefixMass (completed Ω) t=t-1/2 := by
    have hz : prefixMass (completed Ω) (1-t)=0 := by
      apply le_antisymm _ (prefixMass_nonneg _ _)
      exact (prefixMass_mono _ (by linarith [ht.1] : 1-t≤a)).trans_eq hzero
    have hr := mass_reflection hΩ (t := t) (by linarith [ht.1]) ht.2
    rw [hz] at hr
    linarith
  have he : (∫ t in (1-a)..1,prefixMass (completed Ω) t)=∫ t in (1-a)..1,t-(1/2:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : 1-a≤1)] at ht
    exact hline t ht
  have hi := window_integral_strip hΩ ha 1
  rw [he,intervalIntegral.integral_sub (f := fun t : ℝ => t) (continuous_id.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1/2:ℝ))),integral_id,
    intervalIntegral.integral_const] at hi
  simp only [one_pow,smul_eq_mul] at hi
  nlinarith

/-- Quadratic growth applied to the real model, not an assumed abstract profile. -/
theorem window_integral_bound (hΩ : Admissible Ω)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hd1 : d≤1) : windowIntegral Ω a d≤(1-a)*d^2/2 := by
  have hh := Erdos361.W0QuadraticGrowth.integral_le_quadratic (window_continuous hΩ a)
    (fun _ _ hx hy hxy => window_superadditive hΩ hz ha hroot hx hy hxy) hd hd1
  change windowIntegral Ω a d≤d^2*windowIntegral Ω a 1 at hh
  rw [window_integral_one hΩ ha ha2 hmin] at hh
  nlinarith

end Erdos361.W0WindowIntegral
