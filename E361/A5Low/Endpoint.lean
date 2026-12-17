module
public import A5Low.IterSum

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One distinct new integer per occupied residue; applies to every higher sumset. -/
theorem endpoint_gain (f : ℤ →+ G) (B : Finset ℤ) {L : ℤ}
    (hL : 0<L) (hfL : f L=0) :
    B.card+(B.image f).card≤(endpointBase B L).card := by
  let P := B.image f
  let F (c : {x // x∈P}) := B.filter (fun b => f b=c.val)
  have hF (c : {x // x∈P}) : (F c).Nonempty := by
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp c.property
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,he⟩⟩
  let top (c : {x // x∈P}) := (F c).max' (hF c)
  have htop (c : {x // x∈P}) : top c∈B ∧ f (top c)=c.val :=
    Finset.mem_filter.mp (Finset.max'_mem (F c) (hF c))
  let E := P.attach.image (fun c => L+top c)
  have hEcard : E.card=P.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro c d he
      apply Subtype.ext
      have hh := congrArg f he
      simpa [map_add,hfL,(htop c).2,(htop d).2] using hh
  have hdis : Disjoint B E := by
    apply Finset.disjoint_left.mpr
    intro b hb he
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp he
    have hf : f (L+top c)=c.val := by simp [map_add,hfL,(htop c).2]
    have hm := Finset.le_max' (F c) (L+top c) (Finset.mem_filter.mpr ⟨hb,hf⟩)
    change L+top c≤top c at hm
    omega
  have hs : B∪E⊆endpointBase B L := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ hb
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨top c,(htop c).1,rfl⟩)
  have hh := Finset.card_le_card hs
  rwa [Finset.card_union_of_disjoint hdis,hEcard] at hh

theorem higher_endpoint_subset {A : Finset ℤ} {L : ℤ}
    (h0 : 0∈A) (hL : L∈A) (h : ℕ) :
    endpointBase (sums A h) L⊆sums A (h+1) := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · simpa using Finset.add_mem_add hz h0
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    simpa [add_comm] using Finset.add_mem_add ha hL
end Erdos361.A5Low
