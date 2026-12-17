module
public import A5H.FreimanPeriod

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5H
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- A proper modular sumset of a generating source, in the small-doubling
regime, has an actual outer coset and the exact Kneser identity. -/
theorem kneser_outer_coset (C : Finset G) (h0 : 0∈C)
    (hsmall : (C+C).card+2≤2*C.card) (hproper : C+C≠Finset.univ)
    (hgen : ∀ H : AddSubgroup G,C⊆subgroupFinset H → H=⊤) :
    ∃ H : AddSubgroup G, ∃ a∈C, ∃ b∈C,
      a+b∉C+subgroupFinset H ∧
      2*(C+subgroupFinset H).card=(C+C).card+(subgroupFinset H).card := by
  let S := C+C
  have hzero : 0∈S := by simpa using Finset.add_mem_add h0 h0
  have hne : S.Nonempty := ⟨0,hzero⟩
  let H := AddAction.stabilizer G (S : Set G)
  have hH : subgroupFinset H=S.addStab := by
    ext x
    rw [mem_subgroupFinset]
    exact (Set.ext_iff.mp (Finset.coe_addStab hne) x).symm
  let T := C+subgroupFinset H
  have hCT : C⊆T := by
    intro c hc
    simpa using Finset.add_mem_add hc (show (0 : G)∈subgroupFinset H by simp)
  have heq : 2*T.card=S.card+(subgroupFinset H).card := by
    have hk := Finset.add_kneser C C
    have hle : 2*T.card≤S.card+(subgroupFinset H).card := by
      simpa [T,S,hH,two_mul] using hk
    apply le_antisymm hle
    by_contra hh
    have hlt : (C+(C+C).addStab).card+(C+(C+C).addStab).card <
        (C+C).card+(C+C).addStab.card := by
      have hh' : 2*T.card<S.card+(subgroupFinset H).card := by omega
      simpa [T,S,hH,two_mul] using hh'
    have hs := Finset.add_strict_kneser C C hlt
    have hc := Finset.card_le_card hCT
    dsimp [T,S] at *
    rw [←hH] at hs
    omega
  have hTS : T⊆S := by
    intro x hx
    obtain ⟨c,hc,h,hh,rfl⟩ := Finset.mem_add.mp hx
    have hcS : c∈S := by simpa using Finset.add_mem_add h0 hc
    have hhS : h∈S.addStab := by rwa [←hH]
    have hh := Finset.add_mem_add hcS hhS
    simpa only [Finset.add_addStab] using hh
  have hHT : subgroupFinset H⊆T := by
    intro h hh
    simpa using Finset.add_mem_add h0 hh
  have hout : ∃ z∈S,z∉T := by
    by_contra hh
    push_neg at hh
    have hST : S⊆T := hh
    have heTS : T=S := Finset.Subset.antisymm hTS hST
    have heHT : subgroupFinset H=T := by
      apply Finset.eq_of_subset_of_card_le hHT
      rw [←heTS] at heq
      omega
    have heH : H=⊤ := hgen H (by rwa [heHT])
    apply hproper
    apply Finset.eq_univ_of_forall
    intro z
    apply hTS
    rw [←heHT]
    simp [heH]
  obtain ⟨z,hz,hzT⟩ := hout
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
  exact ⟨H,a,ha,b,hb,hzT,heq⟩

end Erdos361.A5H
