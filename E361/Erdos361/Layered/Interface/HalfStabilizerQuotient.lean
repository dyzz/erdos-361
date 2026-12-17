module

public import Erdos361.Layered.Interface.HalfPeriod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section





/-! The actual finite support quotient by an output stabilizer.
All support images and cardinalities are exact. No positive-measure support,
aperiodicity assumption on the original set, or target character is inserted.
-/
noncomputable section
open scoped Pointwise
namespace CoreJia.HalfStabilizerQuotient

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q]

/-- The genuine additive subgroup of translations preserving the actual output. -/
abbrev periodSubgroup (A : Finset Q) : AddSubgroup Q :=
  AddAction.stabilizer Q (A : Set Q)

instance periodSubgroupFintype [Fintype Q] (A : Finset Q) : Fintype (periodSubgroup A) :=
  Fintype.ofFinite _

instance periodQuotientFintype [Fintype Q] (A : Finset Q) : Fintype (Q ⧸ periodSubgroup A) :=
  Fintype.ofFinite _

/-- The actual quotient image of a finite source, in the output's period quotient. -/
def quotientImage (A S : Finset Q) : Finset (Q ⧸ periodSubgroup A) := by
  classical
  exact S.image (QuotientAddGroup.mk' (periodSubgroup A))

theorem mem_periodSubgroup_iff (A : Finset Q) (hA : A.Nonempty) (x : Q) :
    x ∈ periodSubgroup A ↔ x ∈ A.addStab := by
  exact Set.ext_iff.mp (Finset.coe_addStab hA).symm x



theorem quotientImage_nonempty (A S : Finset Q) (hS : S.Nonempty) :
    (quotientImage A S).Nonempty := hS.image _

theorem quotientImage_add (A S T : Finset Q) :
    quotientImage A (S+T) = quotientImage A S + quotientImage A T := by
  classical
  exact Finset.image_add (QuotientAddGroup.mk' (periodSubgroup A))

/-- The inverse image of the actual source image is exactly its period saturation. -/
theorem mem_saturation_iff (A S : Finset Q) (hA : A.Nonempty) (x : Q) :
    x ∈ S + A.addStab ↔
      QuotientAddGroup.mk' (periodSubgroup A) x ∈ quotientImage A S := by
  classical
  have he := Finset.preimage_image_quotientMk_stabilizer_eq_add_addStab hA S
  have hx := Set.ext_iff.mp he x
  simpa only [quotientImage, periodSubgroup, Set.mem_preimage, ← Finset.coe_add,
    Finset.mem_coe, Finset.coe_image, Set.mem_image, Finset.mem_image,
    QuotientAddGroup.coe_mk', QuotientAddGroup.mk'_apply] using hx.symm

/-- The output's image has trivial stabilizer in its genuine period quotient. -/
theorem quotientImage_self_aperiodic (A : Finset Q) (hA : A.Nonempty) :
    (quotientImage A A).addStab = 0 := by
  classical
  exact Finset.addStab_image_coe_quotient hA


end CoreJia.HalfStabilizerQuotient
