module
public import Erdos361.W0.IntegralBarrier
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! Integrated superadditivity and the resulting quadratic scaling bound. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0QuadraticGrowth

/-- Integrating f(x)+f(t-x)≤f(t) over the whole interval. -/
theorem twice_integral_le {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x y,0≤x → 0≤y → x+y≤1 → f x+f y≤f (x+y))
    {t : ℝ} (ht : 0≤t) (ht1 : t≤1) : 2*(∫ x in 0..t,f x)≤t*f t := by
  have hi : IntervalIntegrable f volume 0 t := hf.intervalIntegrable 0 t
  have hj : IntervalIntegrable (fun x => f (t-x)) volume 0 t :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t
  have hh := intervalIntegral.integral_mono_on ht (hi.add hj)
    (intervalIntegrable_const (c := f t)) (by
      intro x hx
      have hh := hs x (t-x) hx.1 (sub_nonneg.mpr hx.2) (by linarith)
      simpa using hh)
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_comp_sub_left] at hh
  simp only [sub_self,sub_zero,intervalIntegral.integral_const,smul_eq_mul] at hh
  linarith

/-- I(t)/t² is nondecreasing for positive t up to 1. -/
theorem normalized_integral_monotone {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x y,0≤x → 0≤y → x+y≤1 → f x+f y≤f (x+y)) :
    MonotoneOn (fun t => (∫ x in 0..t,f x)/t^2) (Ioc 0 1) := by
  let I : ℝ → ℝ := fun t => ∫ x in 0..t,f x
  have hI : Continuous I := intervalIntegral.continuous_primitive hf.intervalIntegrable 0
  have hD (t : ℝ) : HasDerivAt I (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  let D : ℝ → ℝ := fun t => (f t*t^2-I t*(2*t))/(t^2)^2
  have hderiv (t : ℝ) (ht : 0<t) : HasDerivAt (fun t => I t/t^2) (D t) t := by
    have hh := (hD t).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')
    simpa [D,Pi.div_apply,Pi.pow_apply] using hh
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
    (hI.continuousOn.div (continuous_id.pow 2).continuousOn (fun t ht => pow_ne_zero 2 ht.1.ne'))
    (f' := D)
  · intro t ht
    have hh : t∈Ioc (0:ℝ) 1 := interior_subset ht
    exact (hderiv t hh.1).hasDerivWithinAt
  · intro t ht
    have hh : t∈Ioc (0:ℝ) 1 := interior_subset ht
    have hb := twice_integral_le hf hs hh.1.le hh.2
    have hp := mul_nonneg hh.1.le (show 0≤t*f t-2*I t by dsimp [I]; linarith)
    apply div_nonneg _ (sq_nonneg _)
    nlinarith

/-- The endpoint value at 1 controls every smaller positive cutoff. -/
theorem integral_le_quadratic {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x y,0≤x → 0≤y → x+y≤1 → f x+f y≤f (x+y))
    {d : ℝ} (hd : 0<d) (hd1 : d≤1) :
    (∫ x in 0..d,f x)≤d^2*(∫ x in 0..1,f x) := by
  have hh := normalized_integral_monotone hf hs ⟨hd,hd1⟩ ⟨by norm_num,le_rfl⟩ hd1
  simp only [one_pow,div_one] at hh
  have hp := (div_le_iff₀ (sq_pos_of_pos hd)).mp hh
  nlinarith

end Erdos361.W0QuadraticGrowth
