module
public import A5H.FreimanCount
public import W0Lean.Vendor.Kneser
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise
namespace Erdos361.A5H
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def endpointBase (A : Finset ℤ) (L : ℤ) : Finset ℤ :=
  A ∪ A.image (fun a => L+a)

theorem endpointBase_subset {A : Finset ℤ} {L : ℤ} (h0 : 0∈A) (hL : L∈A) :
    endpointBase A L⊆A+A := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · simpa using Finset.add_mem_add h0 hz
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.add_mem_add hL ha

theorem endpointBase_card {A : Finset ℤ} {L : ℤ} (h0 : 0∈A) (hL : L∈A)
    (hb : ∀ a∈A,0≤a ∧ a≤L) : (endpointBase A L).card+1=2*A.card := by
  have hi : A∩A.image (fun a => L+a)={L} := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨hz,a,ha,he⟩
      have := hb z hz
      have := hb a ha
      omega
    · rintro rfl
      exact ⟨hL,0,h0,by simp⟩
  have hc : (A.image (fun a => L+a)).card=A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hh := Finset.card_union_add_card_inter A (A.image (fun a => L+a))
  rw [hi,Finset.card_singleton,hc] at hh
  exact hh.trans (by omega)

theorem endpointBase_image (f : ℤ →+ G) (A : Finset ℤ) {L : ℤ}
    (hfL : f L=0) : (endpointBase A L).image f=A.image f := by
  ext z
  simp only [endpointBase,Finset.image_union,Finset.image_image,Function.comp_def,map_add,hfL,zero_add]
  simp

theorem primitive_image_generates {A : Finset ℤ} (hg : A.gcd id=1)
    (f : ℤ →+ G) (hf : Function.Surjective f)
    (H : AddSubgroup G) (hA : ∀ a∈A,f a∈H) : H=⊤ := by
  have hs : AddSubgroup.closure (A : Set ℤ)=⊤ := by
    rw [Int.closure_eq_zmultiples_finsetGcd,hg]
    ext z; simp [AddSubgroup.mem_zmultiples_iff]
  have hp : (⊤ : AddSubgroup ℤ)≤H.comap f := by
    rw [←hs]
    apply (AddSubgroup.closure_le _).mpr
    exact hA
  apply top_unique
  intro g _
  obtain ⟨a,rfl⟩ := hf g
  exact hp (by trivial)

theorem modular_image_card {A : Finset ℤ} {L : ℕ} (hLpos : 0<L)
    (h0 : 0∈A) (hL : (L : ℤ)∈A) (hb : ∀ a∈A,0≤a ∧ a≤L) :
    (A.image (fun a : ℤ => (a : ZMod L))).card+1=A.card := by
  let C := A.erase (L : ℤ)
  have h0C : 0∈C := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hi : Set.InjOn (fun a : ℤ => (a : ZMod L)) (C : Set ℤ) := by
    intro a ha b hc he
    have haA := Finset.mem_of_mem_erase ha
    have hbA := Finset.mem_of_mem_erase hc
    have hba := hb a haA
    have hbb := hb b hbA
    have haL : a<(L : ℤ) := by have := Finset.ne_of_mem_erase ha;omega
    have hbL : b<(L : ℤ) := by have := Finset.ne_of_mem_erase hc;omega
    have hmod := (ZMod.intCast_eq_intCast_iff a b L).mp he
    change a%(L : ℤ)=b%(L : ℤ) at hmod
    simpa [Int.emod_eq_of_lt hba.1 haL,Int.emod_eq_of_lt hbb.1 hbL] using hmod
  have he : A.image (fun a : ℤ => (a : ZMod L))=C.image (fun a : ℤ => (a : ZMod L)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      by_cases hh : a=(L : ℤ)
      · subst a
        exact Finset.mem_image.mpr ⟨0,h0C,by simp⟩
      · exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hh,ha⟩,rfl⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨a,Finset.mem_of_mem_erase ha,rfl⟩
  rw [he,Finset.card_image_of_injOn hi]
  exact Finset.card_erase_add_one hL

end Erdos361.A5H
