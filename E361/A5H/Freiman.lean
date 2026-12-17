module
public import A5H.FreimanKneser

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5H

/-- Freiman's exact j=2 bound on the original finite integer set. All
periodic lifting and Kneser steps are proved dependencies, not hypotheses. -/
theorem freiman_j2 {A : Finset ℤ} {L : ℕ} (hLpos : 0<L)
    (h0 : 0∈A) (hL : (L : ℤ)∈A) (hb : ∀ a∈A,0≤a ∧ a≤L)
    (hg : A.gcd id=1) (hk : 3≤A.card) :
    min (L+A.card) (3*A.card-3)≤(A+A).card := by
  letI : NeZero L := ⟨hLpos.ne'⟩
  let f : ℤ →+ ZMod L := Int.castAddHom (ZMod L)
  let C := A.image f
  let S := C+C
  have hfL : f (L : ℤ)=0 := by simp [f]
  have hfsurj : Function.Surjective f := by
    intro z
    exact ⟨z.val,by simpa [f] using ZMod.natCast_zmod_val z⟩
  have hC : C.card+1=A.card := modular_image_card hLpos h0 hL hb
  have h0C : 0∈C := by
    exact Finset.mem_image.mpr ⟨0,h0,map_zero f⟩
  have hSC : (A+A).image f=S := Finset.image_add f
  have hbase := endpointBase_card h0 hL hb
  have hgain := card_image_gain f (endpointBase_subset h0 hL)
  rw [endpointBase_image f A hfL,hSC] at hgain
  change S.card+(endpointBase A (L : ℤ)).card≤(A+A).card+C.card at hgain
  have hSgain : S.card+A.card≤(A+A).card := by omega
  by_contra hfail
  have hfail' : (A+A).card<L+A.card ∧ (A+A).card<3*A.card-3 := by
    have hh := Nat.lt_of_not_ge hfail
    exact ⟨hh.trans_le (min_le_left _ _),hh.trans_le (min_le_right _ _)⟩
  have hproper : S≠Finset.univ := by
    intro he
    have hcS : S.card=L := by rw [he,Finset.card_univ,ZMod.card]
    omega
  have hsmall : S.card+2≤2*C.card := by omega
  obtain ⟨H,a,ha,b,hb',hout,heq⟩ := kneser_outer_coset C h0C hsmall hproper (by
    intro H hCH
    apply primitive_image_generates hg f hfsurj H
    intro a ha
    exact (mem_subgroupFinset H _).mp (hCH (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
  have hpay := periodic_lift_income f H h0 hL hb hfL ha hb' hout
  have hCT : C⊆C+subgroupFinset H := by
    intro c hc
    simpa using Finset.add_mem_add hc (show (0 : ZMod L)∈subgroupFinset H by simp)
  have hcards := Finset.card_le_card hCT
  change S.card+2*A.card+(subgroupFinset H).card ≤
    (A+A).card+C.card+2*((C+subgroupFinset H).card-C.card)+2 at hpay
  change 2*(C+subgroupFinset H).card=S.card+(subgroupFinset H).card at heq
  omega

#print axioms freiman_j2
end Erdos361.A5H
