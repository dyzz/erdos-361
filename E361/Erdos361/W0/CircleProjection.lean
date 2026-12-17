module
public import Erdos361.W0.CompactKneser

@[expose] public section


/-! Measure of real sets projected to a circle from one half-open fundamental
interval. This supplies the measure interface for the finite root-orbit lift. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0CircleProjection
variable {T : ℝ} [Fact (0<T)]

def projected (A : Set ℝ) : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' A

/-- A measurable fundamental-interval representative describes exactly the
circle image. The half-open convention makes this equality exact. -/
theorem projected_eq_preimage {A : Set ℝ} {a : ℝ} (hA : A⊆Ioc a (a+T)) :
    projected (T := T) A = (AddCircle.measurableEquivIoc T a) ⁻¹'
      ((Subtype.val : Ioc a (a+T) → ℝ) ⁻¹' A) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ((AddCircle.equivIoc T a) (x : AddCircle T)).val∈A
    rw [AddCircle.equivIoc_coe_eq (hA hx)]
    exact hx
  · intro hz
    refine ⟨((AddCircle.equivIoc T a) z).val,hz,?_⟩
    exact AddCircle.coe_equivIoc

theorem projected_measurable {A : Set ℝ} (hAm : MeasurableSet A) {a : ℝ}
    (hA : A⊆Ioc a (a+T)) : MeasurableSet (projected (T := T) A) := by
  rw [projected_eq_preimage hA]
  exact (hAm.preimage measurable_subtype_coe).preimage
    (AddCircle.measurableEquivIoc T a).measurable

/-- Circle Haar volume has total mass T. On a length-T fundamental interval,
projection preserves the actual Lebesgue measure, with no extra normalisation. -/
theorem projected_volume {A : Set ℝ} (hAm : MeasurableSet A) {a : ℝ}
    (hA : A⊆Ioc a (a+T)) : volume (projected (T := T) A) = volume A := by
  let B : Set (Ioc a (a+T)) := (Subtype.val : Ioc a (a+T) → ℝ) ⁻¹' A
  have hB : MeasurableSet B := hAm.preimage measurable_subtype_coe
  have hp := (AddCircle.measurePreserving_equivIoc T (a := a)).measure_preimage
    hB.nullMeasurableSet
  rw [projected_eq_preimage hA]
  change volume ((AddCircle.equivIoc T a) ⁻¹' B) = volume A
  rw [hp,Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hm => measurableSet_Ioc.subtype_image hm) volume hB]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x,hA hx⟩,hx,rfl⟩

end Erdos361.W0CircleProjection
