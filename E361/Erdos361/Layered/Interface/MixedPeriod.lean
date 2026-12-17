module

public import Erdos361.Layered.Interface.HalfStabilizerQuotient

@[expose] public section





/-! A generating support containing zero reaches a new coset of the stabilizer of a proper
mixed output. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.MixedPeriod
open HalfPeriod HalfStabilizerQuotient Erdos361.W0CompactKneser

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

/-- A generating source containing zero cannot preserve a nonempty proper
mixed output's old R-cosets. The new coset is witnessed by actual u∈S,v∈R. -/
theorem exists_new_coset (S R : Finset Q) (h0 : 0 ∈ S)
    (hgen : AddSubgroup.closure (S : Set Q) = ⊤) (hR : R.Nonempty)
    (hproper : S+R ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v ∈ R, u+v ∉ R+(S+R).addStab := by
  classical
  let A := S+R
  have hA : A.Nonempty := (show S.Nonempty from ⟨0,h0⟩).add hR
  have hRsub : R ⊆ A := by
    intro v hv
    exact Finset.mem_add.mpr ⟨0,h0,v,hv,zero_add v⟩
  have hsat : R+A.addStab ⊆ A := by
    calc
      R+A.addStab ⊆ A+A.addStab := Finset.add_subset_add hRsub Finset.Subset.rfl
      _ = A := Finset.add_addStab A
  by_contra hn
  have hall : ∀ u ∈ S, ∀ v ∈ R, u+v ∈ R+A.addStab := by
    intro u hu v hv
    by_contra h
    exact hn ⟨u,hu,v,hv,h⟩
  have hsub : A ⊆ R+A.addStab := by
    intro a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ha
    exact hall u hu v hv
  have heq : A = R+A.addStab := Finset.Subset.antisymm hsub hsat
  have hsH : (S : Set Q) ⊆ periodSubgroup A := by
    intro u hu
    apply (mem_periodSubgroup_iff A hA u).mpr
    apply (Finset.mem_addStab' hA).mpr
    intro a ha
    rw [heq] at ha
    obtain ⟨v,hv,h,hh,rfl⟩ := Finset.mem_add.mp ha
    have huv : u+v ∈ A := Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩
    have hp := (Finset.mem_addStab' hA).mp hh huv
    simpa only [vadd_eq_add, add_assoc, add_comm, add_left_comm] using hp
  have htop : periodSubgroup A = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact (AddSubgroup.closure_le (periodSubgroup A)).mpr hsH
  apply hproper
  change A = Finset.univ
  apply Finset.eq_univ_of_forall
  intro w
  obtain ⟨a,ha⟩ := hA
  have hw : w-a ∈ periodSubgroup A := by rw [htop]; trivial
  have hh := (mem_periodSubgroup_iff A ⟨a,ha⟩ (w-a)).mp hw
  have hp := (Finset.mem_addStab' ⟨a,ha⟩).mp hh ha
  simpa only [vadd_eq_add, sub_add_cancel] using hp


end CoreJia.MixedPeriod

#print axioms CoreJia.MixedPeriod.exists_new_coset
