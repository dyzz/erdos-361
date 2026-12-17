module
public import A5Low.IntegerGrowth

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H

/-- Count the SAME fourth sumset inside the missing-target budget and in its
single disjoint upper tail. Repeated word representations receive no credit. -/
theorem sums_truncated_card (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (h0 : 0∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) :
    2*(sums B 4).card≤N+2+2*(4*L-N) := by
  let P := (Finset.Icc 1 N).filter (fun a => a∈K)
  let E := Finset.Icc (N+1) (4*L)
  have hs : (sums B 4).erase 0⊆P∪E := by
    intro a ha
    have hn := Finset.ne_of_mem_erase ha
    have hh := sums_mem_bound K hb 4 a (Finset.mem_of_mem_erase ha)
    by_cases haN : a≤N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,haN⟩,hh.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,hh.1⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have he := Finset.card_erase_add_one (zero_mem_sums h0 4)
  have ht : E.card=4*L-N := by simp [E]
  have hh := missing_half_density K hN (le_refl N)
  change 2*P.card≤N at hh
  rw [ht] at hc
  omega

theorem primitive_truncated (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hbudget : 3*L≤N) (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) (hg : B.gcd id=1) :
    20*(B.card-1)≤N+12+2*(4*L-N) := by
  have hgrowth := primitive_four_growth K hN hbudget hLpos h0 hL hb hg
  have hcap := sums_truncated_card K hN h0 hb
  omega

theorem primitive_U_four (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hbudget : 4*L≤N) (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) (hg : B.gcd id=1) :
    5*(B.card-1)≤L+3 := by
  have hgrowth := primitive_four_growth K hN (by omega : 3*L≤N) hLpos h0 hL hb hg
  have hcap := sums_half_card K hN h0 hb hbudget
  omega

#print axioms primitive_truncated
#print axioms primitive_U_four
end Erdos361.A5Low
