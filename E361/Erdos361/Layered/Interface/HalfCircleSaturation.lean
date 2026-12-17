module

public import Erdos361.Layered.Interface.HalfPeriod

@[expose] public section





/-! Actual triple saturation above density one third. The proof uses the
existing strict-deficit theorem and retains empty or null source fibres. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfCircleSaturation
open Erdos361.W0CompactKneser HalfPeriod
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

theorem support_sum (C D : Q → Set UnitAddCircle) :
    support (sumset C D) = support C + support D := by
  ext q
  rw [mem_support,sumset_nonempty]



/-- A full actual left fibre fills every sum fibre whose support it reaches. -/
theorem sumset_eq_of_saturated (C D : Q → Set UnitAddCircle)
    (hC : ∀ q, C q = univ ∨ C q = ∅) (q : Q) :
    sumset C D q = if q ∈ support C+support D then univ else ∅ := by
  classical
  split_ifs with hq
  · obtain ⟨g,hg,h,hh,rfl⟩ := Finset.mem_add.mp hq
    obtain ⟨b,hb⟩ := (mem_support D h).mp hh
    have hfull : C g = univ := by
      rcases hC g with hf | he
      · exact hf
      · have hn := (mem_support C g).mp hg
        rw [he] at hn
        exact False.elim (hn.ne_empty rfl)
    apply Set.eq_univ_of_forall
    intro z
    exact Set.mem_iUnion.mpr ⟨g,z-b,by rw [hfull]; trivial,
      b,by simpa using hb,sub_add_cancel z b⟩
  · exact Set.not_nonempty_iff_eq_empty.mp (fun hn => hq ((sumset_nonempty C D q).mp hn))




/-- A genuine diagonal circle period preserves the complete actual support. -/
theorem support_period_of_diagonal (C : Q → Set UnitAddCircle)
    (a : UnitAddCircle) (σ : Q)
    (hperiod : ∀ z q, z ∈ C q ↔ z+a ∈ C (q+σ)) :
    ∀ q, q ∈ support C ↔ q+σ ∈ support C := by
  intro q
  rw [mem_support,mem_support]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z+a,(hperiod z q).mp hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨z-a,(hperiod (z-a) q).mpr ?_⟩
    simpa only [sub_add_cancel] using hz

theorem twist_mem_support_stabilizer (C : Q → Set UnitAddCircle)
    (hne : (support C).Nonempty) (a : UnitAddCircle) (σ : Q)
    (hperiod : ∀ z q, z ∈ C q ↔ z+a ∈ C (q+σ)) :
    σ ∈ (support C).addStab := by
  apply (Finset.mem_addStab' hne).mpr
  intro q hq
  simpa only [vadd_eq_add,add_comm] using
    (support_period_of_diagonal C a σ hperiod q).mp hq

end CoreJia.HalfCircleSaturation

#print axioms CoreJia.HalfCircleSaturation.support_sum
#print axioms CoreJia.HalfCircleSaturation.sumset_eq_of_saturated
#print axioms CoreJia.HalfCircleSaturation.support_period_of_diagonal
#print axioms CoreJia.HalfCircleSaturation.twist_mem_support_stabilizer
