module
public import Erdos361.W0.CompactKneser
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section


/-! Transport the unit-circle Kneser theorem to any positive period.
Haar uniqueness supplies one common positive measure multiplier, which cancels. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.W0PeriodKneser
open Erdos361.W0CompactKneser
variable {T : ℝ} [Fact (0<T)]

/-- All subsets scale by the same positive factor under the circle isomorphism. -/
theorem rescale_mass : ∃ c : ℝ, 0<c ∧ ∀ A : Set (AddCircle T),
    (volume A).toReal = c*(volume
      ((AddCircle.equivAddCircle T 1 (ne_of_gt (Fact.out : 0<T)) one_ne_zero) '' A)).toReal := by
  let e := AddCircle.equivAddCircle T 1 (ne_of_gt (Fact.out : 0<T)) one_ne_zero
  let h := AddCircle.homeomorphAddCircle T 1 (ne_of_gt (Fact.out : 0<T)) one_ne_zero
  let μ : Measure UnitAddCircle := Measure.map e volume
  letI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume h.continuous h.symm.continuous
  let c : NNReal := μ.addHaarScalarFactor volume
  refine ⟨(c:ℝ),?_,?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  · intro A
    have hm : μ (e '' A)=volume A := by
      change (Measure.map h volume) (e '' A)=volume A
      rw [h.measurableEmbedding.map_apply]
      exact congrArg volume (Set.preimage_image_eq A e.injective)
    have hs := Measure.isAddInvariant_eq_smul_of_compactSpace μ volume
    rw [hs,Measure.smul_apply] at hm
    have hr := congrArg ENNReal.toReal hm
    simpa only [ENNReal.toReal_smul,NNReal.smul_def,smul_eq_mul] using hr.symm

/-- Rooted Borel Kneser on a circle of arbitrary positive period and arbitrary
finite abelian labels. The containing family can be any set family. -/
theorem borel_missing_axis {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (C D Y : Q → Set (AddCircle T))
    (hCm : ∀ q,MeasurableSet (C q)) (hDm : ∀ q,MeasurableSet (D q))
    (hC : 0∈C 0) (hD : 0∈D 0)
    (hadd : ∀ g q z w,z∈C g → w∈D q → z+w∈Y (g+q))
    (ξ : AddCircle T) (hmiss : ξ∉Y 0) :
    (∑ q : Q,(volume (C q)).toReal)+(∑ q : Q,(volume (D q)).toReal)
      ≤∑ q : Q,(volume (Y q)).toReal := by
  classical
  let e := AddCircle.equivAddCircle T 1 (ne_of_gt (Fact.out : 0<T)) one_ne_zero
  let h := AddCircle.homeomorphAddCircle T 1 (ne_of_gt (Fact.out : 0<T)) one_ne_zero
  let C' : Q → Set UnitAddCircle := fun q => e '' C q
  let D' : Q → Set UnitAddCircle := fun q => e '' D q
  let Y' : Q → Set UnitAddCircle := fun q => e '' Y q
  have hCm' (q : Q) : MeasurableSet (C' q) :=
    h.measurableEmbedding.measurableSet_image.mpr (hCm q)
  have hDm' (q : Q) : MeasurableSet (D' q) :=
    h.measurableEmbedding.measurableSet_image.mpr (hDm q)
  have hC' : 0∈C' 0 := ⟨0,hC,map_zero e⟩
  have hD' : 0∈D' 0 := ⟨0,hD,map_zero e⟩
  have hadd' (q : Q) : sumset C' D' q⊆Y' q := by
    intro z hz
    obtain ⟨g,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u,⟨a,ha,rfl⟩,v,⟨b,hb,rfl⟩,rfl⟩ := hz
    refine ⟨a+b,?_,map_add e a b⟩
    simpa using hadd g (q-g) a b ha hb
  have hm' : e ξ∉Y' 0 := by
    rintro ⟨x,hx,he⟩
    exact hmiss (e.injective he ▸ hx)
  have hk := Erdos361.W0CompactKneser.borel_missing_axis C' D' Y'
    hCm' hDm' hC' hD' hadd' (e ξ) hm'
  obtain ⟨c,hc,hscale⟩ := rescale_mass (T := T)
  have heq (A : Q → Set (AddCircle T)) :
      (∑ q : Q,(volume (A q)).toReal)=c*mass (fun q => e '' A q) := by
    simp_rw [hscale]
    exact (Finset.mul_sum ..).symm
  rw [heq C,heq D,heq Y,← mul_add]
  exact mul_le_mul_of_nonneg_left hk hc.le

end Erdos361.W0PeriodKneser
