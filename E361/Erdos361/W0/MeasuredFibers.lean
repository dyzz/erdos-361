module
public import Erdos361.W0.ReflectionMass

@[expose] public section


/-! Density and symmetric-pair bounds for arbitrary measurable real fibers. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0MeasuredFibers
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def occupancy (B : Q → Set ℝ) (q : Q) : ℝ → ℝ := (B q).indicator (fun _ => 1)
def density (B : Q → Set ℝ) (t : ℝ) : ℝ := (∑ q : Q,occupancy B q t)/(Fintype.card Q:ℝ)

theorem density_nonneg (B : Q → Set ℝ) (t : ℝ) : 0≤density B t := by
  exact div_nonneg (Finset.sum_nonneg (fun q _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t)) card_pos'.le

theorem density_le_one (B : Q → Set ℝ) (t : ℝ) : density B t≤1 := by
  classical
  have hh (q : Q) : occupancy B q t≤1 := by
    by_cases ht : t∈B q <;> simp [occupancy,ht]
  unfold density
  rw [div_le_one (card_pos' (Q := Q))]
  simpa using Finset.sum_le_sum (fun q (_ : q∈(Finset.univ:Finset Q)) => hh q)

theorem density_zero {B : Q → Set ℝ} {t : ℝ} (h : ∀ q,t∉B q) : density B t=0 := by
  simp [density,occupancy,h]

theorem density_integrable {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q)) (a b : ℝ) :
    IntervalIntegrable (density B) volume a b := by
  change IntervalIntegrable (fun t => (∑ q : Q,occupancy B q t)/(Fintype.card Q:ℝ)) volume a b
  have hi (q : Q) : IntervalIntegrable (occupancy B q) volume a b := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := a) (b := b)).def'.indicator (hm q)
  have hs := IntervalIntegrable.sum (Finset.univ:Finset Q) (fun q _ => hi q)
  simpa [density,Finset.sum_apply] using hs.div_const (Fintype.card Q:ℝ)

theorem density_pair_le {B : Q → Set ℝ} {x y : ℝ} (h : Q)
    (hmiss : ∀ g,x∈B g → y∉B (h-g)) : density B x+density B y≤1 := by
  classical
  have hr (g : Q) : occupancy B g x+occupancy B (h-g) y≤1 := by
    by_cases hx : x∈B g
    · simp [occupancy,hx,hmiss g hx]
    · by_cases hy : y∈B (h-g) <;> simp [occupancy,hx,hy]
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ:Finset Q)) => hr g)
  rw [Finset.sum_add_distrib] at hh
  have he := Equiv.sum_comp (Equiv.subLeft h) (fun g => occupancy B g y)
  change (∑ g : Q,occupancy B (h-g) y)=∑ g : Q,occupancy B g y at he
  rw [he] at hh
  unfold density
  rw [← add_div,div_le_one (card_pos' (Q := Q))]
  simpa using hh

/-- If the reflected pair is absent, at most half of the symmetric interval is occupied. -/
theorem pair_integral_bound {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {a b : ℝ} (hab : a≤b) (h : Q)
    (hmiss : ∀ x∈Icc a b,∀ g,x∈B g → a+b-x∉B (h-g)) :
    (∫ t in a..b,density B t)≤(b-a)/2 := by
  have hi := density_integrable hm a b
  have hj : IntervalIntegrable (fun t => density B (a+b-t)) volume a b := by
    simpa using (density_integrable hm b a).comp_sub_left (a+b)
  have hh := intervalIntegral.integral_mono_on hab (hi.add hj)
    (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => density_pair_le h (hmiss x hx))
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_comp_sub_left] at hh
  have he1 : a+b-b=a := by ring
  have he2 : a+b-a=b := by ring
  rw [he1,he2] at hh
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
  linarith

/-- The mass integral of a bounded fiber family can be used independently of
an additive completion or any forbidden target. -/
theorem integral_eq_prefix {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {d : ℝ} (hd : 0≤d) : (∫ t in 0..d,density B t)=prefixMass B d := by
  have hi (q : Q) : IntervalIntegrable (occupancy B q) volume 0 d := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := 0) (b := d)).def'.indicator (hm q)
  unfold density prefixMass
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun q _ => hi q)]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_of_le hd]
  unfold occupancy intervalMass
  rw [setIntegral_indicator (hm q),setIntegral_const]
  simp only [smul_eq_mul,mul_one,Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := d)] with t ht
  change (t∈Ioc 0 d ∧ t∈B q) ↔ (t∈B q ∧ t∈Icc 0 d)
  rw [ht]; tauto

end Erdos361.W0MeasuredFibers
