module

public import Erdos361.Layered.Interface.HalfRescale
public import Erdos361.Layered.Interface.HalfCircleSaturation
public import Erdos361.Layered.Interface.HalfEndpointSums

@[expose] public section





/-! The exact unit-circle carrier of a physical compact family. This is the
common source for all period branches; its mass is tied to the original real
mass once, before any support quotient is taken. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfCarrier
open Erdos361.W0RootOrbit Erdos361.W0CompactKneser
open HalfRescale HalfActualBridge HalfEndpointLift HalfCircleSaturation HalfPeriod

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {T : ℝ} [Fact (0 < T)]

def carrier (E : Q → Set ℝ) (h : ℝ) (σ : Q) (n : ℕ) : Q → Set UnitAddCircle :=
  toUnit (circleOrbit T E h σ n)

omit [Fintype Q] in
theorem carrier_compact (E : Q → Set ℝ) (h : ℝ) (σ : Q) (n : ℕ)
    (hE : ∀ q, IsCompact (E q)) : ∀ q, IsCompact (carrier (T := T) E h σ n q) :=
  toUnit_compact _ (actualCarrier_isCompact σ n E hE)

theorem actual_point_mem_carrier (E : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0)
    {x : ℝ} {g : Q} (hx : x ∈ E g) :
    scaleEquiv (x : AddCircle T) ∈ carrier (T := T) E h σ n g :=
  ⟨(x : AddCircle T),actual_point_mem σ hn hnT hnσ E hx,rfl⟩

theorem carrier_zero (E : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0)
    (hzero : (0 : ℝ) ∈ E 0) : (0 : UnitAddCircle) ∈ carrier (T := T) E h σ n 0 := by
  simpa only [AddCircle.coe_zero,map_zero] using
    actual_point_mem_carrier E σ hn hnT hnσ hzero

theorem carrier_sum (A B : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0) :
    carrier (T := T) (RealFiniteGrowth.sumset A B) h σ n =
      sumset (carrier (T := T) A h σ n) (carrier (T := T) B h σ n) :=
  carrier_toUnit_sum σ hn hnT hnσ A B

theorem quotientMass_eq_unit_mass (A : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) :
    quotientMass T A h σ n = h*mass (carrier (T := T) A h σ n)/(Fintype.card Q : ℝ) := by
  unfold quotientMass
  rw [family_mass_rescale]
  change T*mass (carrier (T := T) A h σ n)/(n : ℝ)/(Fintype.card Q : ℝ) = _
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have halg (b : ℝ) : T*b/(n : ℝ)/(Fintype.card Q : ℝ) = h*b/(Fintype.card Q : ℝ) := by
    rw [← hnT]
    field_simp [hnR]
  exact halg _

theorem quotientMass_eq_source (E : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hh : 0 < h)
    (hEm : ∀ q, MeasurableSet (E q)) (hE : ∀ q, E q ⊆ Icc 0 h) :
    quotientMass T E h σ n = RealFiniteGrowth.mass E := by
  unfold quotientMass
  rw [actualCarrier_mass σ n hh hnT E hEm hE]
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  simp only [mul_div_cancel_left₀ _ hnR]
  rfl

/-- Exact normalization retained through the finite covering and circle scale. -/
theorem source_mass_identity (E : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hh : 0 < h)
    (hEm : ∀ q, MeasurableSet (E q)) (hE : ∀ q, E q ⊆ Icc 0 h) :
    h*mass (carrier (T := T) E h σ n) =
      (Fintype.card Q : ℝ)*RealFiniteGrowth.mass E := by
  have hsource := quotientMass_eq_source E σ hn hnT hh hEm hE
  rw [quotientMass_eq_unit_mass E σ hn hnT] at hsource
  have hcard : (Fintype.card Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hresult := (div_eq_iff hcard).mp hsource
  simpa only [mul_comm] using hresult


theorem carrier_diagonal_period (A : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0) :
    ∀ z q, z ∈ carrier (T := T) A h σ n q ↔
      z+scaleEquiv (h : AddCircle T) ∈ carrier (T := T) A h σ n (q+σ) := by
  intro z q
  obtain ⟨w,rfl⟩ := (scaleEquiv (T := T)).surjective z
  rw [← map_add]
  exact (mem_toUnit_iff _ q w).trans
    ((actualCarrier_root_period σ hn hnT hnσ A w q).trans
      (mem_toUnit_iff _ (q+σ) (w+(h : AddCircle T))).symm)

theorem twist_mem_carrier_support_stabilizer [DecidableEq Q] (A : Q → Set ℝ) {h : ℝ} (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0)
    (hne : (support (carrier (T := T) A h σ n)).Nonempty) :
    σ ∈ (support (carrier (T := T) A h σ n)).addStab :=
  twist_mem_support_stabilizer _ hne _ σ (carrier_diagonal_period A σ hn hnT hnσ)


end CoreJia.HalfCarrier

#print axioms CoreJia.HalfCarrier.carrier_compact
#print axioms CoreJia.HalfCarrier.actual_point_mem_carrier
#print axioms CoreJia.HalfCarrier.carrier_zero
#print axioms CoreJia.HalfCarrier.carrier_sum
#print axioms CoreJia.HalfCarrier.quotientMass_eq_unit_mass
#print axioms CoreJia.HalfCarrier.quotientMass_eq_source
#print axioms CoreJia.HalfCarrier.source_mass_identity
#print axioms CoreJia.HalfCarrier.carrier_diagonal_period
#print axioms CoreJia.HalfCarrier.twist_mem_carrier_support_stabilizer
