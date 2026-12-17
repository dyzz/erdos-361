module
public import A5Payment.ClosedReceiver
public import A5Payment.Reflection

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Every original source point survives as its actual one-letter word. -/
theorem source_subset_receiver (K : Q → Set ℝ) (g : Q) : K g⊆generatedReceiver K g := by
  intro t ht
  have hz : (0:ℝ)∈generatedLevel K 0 (0:Q) := by simp [generatedLevel]
  have hh := sumFamily_add ht hz
  apply mem_iUnion.mpr
  exact ⟨1,by simpa [generatedLevel] using hh⟩

/-- A source's whole physical prefix mass is retained, with the original
1/card(Q) normalization. -/
theorem receiver_retains_mass {K : Q → Set ℝ} {d : ℝ}
    (hs : ∀ g, K g⊆Icc 0 d) :
    totalMass K/(Fintype.card Q:ℝ)≤prefixMass (generatedReceiver K) d := by
  unfold totalMass prefixMass intervalMass
  apply div_le_div_of_nonneg_right _ (card_pos' (Q := Q)).le
  apply Finset.sum_le_sum
  intro g _
  apply measureReal_mono _ (intervalMass_lt_top _ _).ne
  exact fun t ht => ⟨source_subset_receiver K g ht,hs g ht⟩

/-- Actual same-group ordinary output with an explicit retained mass guarantee.
Compact-source exhaustion to a2+L or a2+R remains a separate integration step. -/
theorem compact_receiver_output {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {low : Bool} {ε d : ℝ} (hε : 0<ε) (hd : d≤1/2)
    {K : Q → Set ℝ} (hKc : ∀ g, IsCompact (K g))
    (hK : ∀ g t, t∈K g → ∃ r, receiverSource (η := η) D low ε d (r,t,g)) :
    ∃ A : Q → Set ℝ, TargetAdmissible A η ∧
      totalMass K/(Fintype.card Q:ℝ)≤prefixMass A d := by
  refine ⟨generatedReceiver K,compact_receiver_admissible hD hε hd hKc hK,?_⟩
  apply receiver_retains_mass
  intro g t ht
  obtain ⟨r,hr⟩ := hK g t ht
  exact ⟨by linarith [hr.1],by linarith [hr.2.1]⟩

/-- The output is now consumed by the literal permitted induction at n,
without supplying a desired receiver-capacity theorem as a premise. -/
theorem compact_receiver_income {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {low : Bool} {ε d : ℝ}
    (hε : 0<ε) (hd : 0<d) (hdmax : d≤1/2)
    {K : ZMod n → Set ℝ} (hKc : ∀ g, IsCompact (K g))
    (hK : ∀ g t, t∈K g → ∃ r, receiverSource (η := η) D low ε d (r,t,g)) :
    totalMass K/(n:ℝ)≤cyclicCandidate n η.val d := by
  obtain ⟨A,hA,hm⟩ := compact_receiver_output hD hε hdmax hKc hK
  have hlt : n<5*n := by have := NeZero.pos n; omega
  have hh := ih n hlt η A hA d hd hdmax
  simpa only [ZMod.card] using hm.trans hh

#print axioms compact_receiver_output
#print axioms compact_receiver_income
end Erdos361.A5Payment
