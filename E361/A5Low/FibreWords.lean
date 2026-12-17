module
public import A5Low.Endpoint

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def fibreWord (f : ℤ →+ G) (H : AddSubgroup G) (A : Finset ℤ) (w : List G) : Finset ℤ :=
  (w.map (integerFibre f H A)).sum

theorem fibreWord_subset (f : ℤ →+ G) (H : AddSubgroup G) (A : Finset ℤ) (w : List G) :
    fibreWord f H A w⊆sums A w.length := by
  induction w with
  | nil => exact Finset.Subset.refl _
  | cons a w ih =>
    change integerFibre f H A a+fibreWord f H A w⊆sums A (w.length+1)
    rw [sums_succ,add_comm (sums A w.length) A]
    exact Finset.add_subset_add (Finset.filter_subset _ _) ih

theorem fibreWord_coset (f : ℤ →+ G) (H : AddSubgroup G) (A : Finset ℤ)
    (w : List G) {x : ℤ} (hx : x∈fibreWord f H A w) : f x-w.sum∈H := by
  induction w generalizing x with
  | nil =>
    have hx0 : x=0 := by simpa [fibreWord] using hx
    simp [hx0]
  | cons a w ih =>
    change x∈integerFibre f H A a+fibreWord f H A w at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hx
    have hh := H.add_mem (Finset.mem_filter.mp hu).2 (ih hv)
    simpa only [map_add,List.sum_cons,add_sub_add_comm] using hh

theorem integer_family_nonempty (w : List (Finset ℤ))
    (hne : ∀ A∈w,A.Nonempty) : w.sum.Nonempty := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons A w ih =>
    exact (hne A (by simp)).add (ih (fun B hB => hne B (by simp [hB])))

theorem integer_family_growth (w : List (Finset ℤ))
    (hne : ∀ A∈w,A.Nonempty) : (w.map Finset.card).sum+1≤w.sum.card+w.length := by
  induction w with
  | nil => simp
  | cons A w ih =>
    have hw : ∀ B∈w,B.Nonempty := fun B hB => hne B (by simp [hB])
    have hi := ih hw
    have hs := integer_sum_growth A w.sum (hne A (by simp)) (integer_family_nonempty w hw)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem fibreWord_income (f : ℤ →+ G) (H : AddSubgroup G) (A : Finset ℤ)
    (w : List G) (hw : ∀ a∈w,a∈A.image f) :
    w.length*(subgroupFinset H).card+1≤(fibreWord f H A w).card+
      w.length*((A.image f+subgroupFinset H).card-(A.image f).card)+w.length := by
  let d := (A.image f+subgroupFinset H).card-(A.image f).card
  have hd : w.length*(subgroupFinset H).card≤
      ((w.map (integerFibre f H A)).map Finset.card).sum+w.length*d := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have hh := integerFibre_defect f H A (hw a (by simp))
      have hi := ih (fun b hb => hw b (by simp [hb]))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      dsimp [d] at *
      omega
  have hg := integer_family_growth (w.map (integerFibre f H A)) (by
    intro B hB
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hB
    exact integerFibre_nonempty f H A (hw a ha))
  simp only [List.length_map] at hg
  dsimp only [fibreWord]
  dsimp [d] at hd
  omega
end Erdos361.A5Low
