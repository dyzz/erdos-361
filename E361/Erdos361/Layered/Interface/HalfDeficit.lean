module

public import Erdos361.Layered.Interface.HalfCarrier
public import Erdos361.Layered.Interface.HalfCosetReflection
public import Erdos361.Layered.Interface.HalfStabilizerQuotient
public import Erdos361.Layered.Interface.HalfPeriod

@[expose] public section





/-! Complete physical interval production in the proper, strict double-deficit
branch. The period quotient retains actual support, its cardinality supplies
an exact physical hole budget, and the final seed is on the original axis. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfDeficit
open Erdos361.W0RootOrbit Erdos361.W0CompactKneser
open HalfCarrier HalfPeriod HalfRescale HalfStabilizerQuotient HalfCosetReflection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
variable {T : ℝ} [Fact (0 < T)]

/-- The finite quotient image of the entire carrier is exactly the occupied
physical source cosets when the root label belongs to that subgroup. -/
theorem occupied_eq_quotient (A : Finset Q) (E : Q → Set ℝ) (h : ℝ) (σ : Q)
    {n : ℕ} (hn : 0 < n) (hσ : σ ∈ periodSubgroup A) :
    occupied (periodSubgroup A) E = quotientImage A (support (carrier (T := T) E h σ n)) := by
  classical
  ext s
  rw [occupied_iff_carrier (periodSubgroup A) E T h σ hn hσ]
  constructor
  · rintro ⟨g,hg,hne⟩
    exact Finset.mem_image.mpr ⟨g,(support_toUnit (circleOrbit T E h σ n) g).mpr hne,hg⟩
  · intro hs
    obtain ⟨g,hg,hgs⟩ := Finset.mem_image.mp hs
    exact ⟨g,hgs,(support_toUnit (circleOrbit T E h σ n) g).mp hg⟩





end CoreJia.HalfDeficit

#print axioms CoreJia.HalfDeficit.occupied_eq_quotient
