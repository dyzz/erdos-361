module

public import CoreJia.HalfPeriod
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

theorem periodSubgroup_card [Fintype Q] (A : Finset Q) (hA : A.Nonempty) :
    Fintype.card (periodSubgroup A) = A.addStab.card := by
  let e : periodSubgroup A ≃ A.addStab :=
    { toFun := fun x => ⟨x, (mem_periodSubgroup_iff A hA x).mp x.property⟩
      invFun := fun x => ⟨x, (mem_periodSubgroup_iff A hA x).mpr x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem quotient_card_mul_period_card [Fintype Q] (A : Finset Q) (hA : A.Nonempty) :
    Fintype.card Q = Fintype.card (Q ⧸ periodSubgroup A) * A.addStab.card := by
  have h := (periodSubgroup A).card_eq_card_quotient_mul_card_addSubgroup
  simpa only [Nat.card_eq_fintype_card, periodSubgroup_card A hA] using h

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


/-- Exact number of original labels in the saturated source. -/
theorem saturation_card (A S : Finset Q) :
    (S + A.addStab).card = (quotientImage A S).card * A.addStab.card := by
  classical
  simpa only [quotientImage, periodSubgroup, QuotientAddGroup.coe_mk', mul_comm] using
    (Finset.card_addStab_add_card_image_coe' S A).symm

/-- Exact number of original labels in the stabilized output. -/
theorem output_card (A : Finset Q) :
    A.card = (quotientImage A A).card * A.addStab.card := by
  classical
  simpa only [Finset.add_addStab] using saturation_card A A


















end CoreJia.HalfStabilizerQuotient
