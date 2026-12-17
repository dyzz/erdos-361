module

public import Erdos361.Layered.Interface.HalfStabilizerQuotient

@[expose] public section





/-! Multi-input finite Kneser counting in the stabilizer of the ACTUAL final
sumset. Every input support is nonempty; null measure is irrelevant here.
The quotient is the genuine output-period quotient already constructed in
HalfStabilizerQuotient. No aperiodicity hypothesis is imposed on the sources. -/
noncomputable section
open scoped Pointwise BigOperators
namespace CoreJia.MultiKneser
open HalfStabilizerQuotient

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q]

/-- Actual finite multi-input sumset, retaining the empty word at zero. -/
def sumSupports (l : List (Finset Q)) : Finset Q := l.foldr (·+·) {0}

@[simp] theorem sumSupports_nil : sumSupports ([] : List (Finset Q))={0} := rfl

@[simp] theorem sumSupports_cons (S : Finset Q) (l : List (Finset Q)) :
    sumSupports (S::l)=S+sumSupports l := rfl


theorem sumSupports_nonempty (l : List (Finset Q))
    (hne : ∀ S∈l, S.Nonempty) : (sumSupports l).Nonempty := by
  revert hne
  induction l with
  | nil => intro _; exact Finset.singleton_nonempty 0
  | cons S l ih =>
    intro hne
    exact (hne S (by simp)).add (ih (fun T hT => hne T (List.mem_cons_of_mem S hT)))

/-- In an actually aperiodic final sum, every partial sum is aperiodic.
The balanced cardinal form also handles an empty input list exactly. -/
theorem aperiodic_sum_bound (l : List (Finset Q))
    (hne : ∀ S∈l, S.Nonempty) (haper : (sumSupports l).addStab=0) :
    (l.map Finset.card).sum+1 ≤ (sumSupports l).card+l.length := by
  revert hne haper
  induction l with
  | nil => intro _ _; simp
  | cons S l ih =>
    intro hne haper
    have hS : S.Nonempty := hne S (by simp)
    have htail : ∀ T∈l, T.Nonempty := fun T hT => hne T (List.mem_cons_of_mem S hT)
    have hT : (sumSupports l).Nonempty := sumSupports_nonempty l htail
    have hsub : (sumSupports l).addStab ⊆ (S+sumSupports l).addStab :=
      Finset.subset_addStab_add_right hS
    have htailaper : (sumSupports l).addStab=0 := by
      apply Finset.Subset.antisymm
      · simpa only [← sumSupports_cons,haper] using hsub
      · intro g hg
        have hg0 : g=0 := by simpa using hg
        subst g
        exact Finset.zero_mem_addStab.mpr hT
    have hi := ih htail htailaper
    have hk := Finset.add_kneser S (sumSupports l)
    change (S+(sumSupports (S::l)).addStab).card+
      (sumSupports l+(sumSupports (S::l)).addStab).card ≤
      (sumSupports (S::l)).card+(sumSupports (S::l)).addStab.card at hk
    rw [haper] at hk
    simp only [add_zero,Finset.card_zero] at hk
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem quotientImage_sumSupports (A : Finset Q) (l : List (Finset Q)) :
    quotientImage A (sumSupports l)=sumSupports (l.map (quotientImage A)) := by
  classical
  induction l with
  | nil => simp [quotientImage]
  | cons S l ih =>
    rw [sumSupports_cons,quotientImage_add,List.map_cons,sumSupports_cons,ih]



end CoreJia.MultiKneser

#print axioms CoreJia.MultiKneser.sumSupports_nonempty
#print axioms CoreJia.MultiKneser.aperiodic_sum_bound
#print axioms CoreJia.MultiKneser.quotientImage_sumSupports
