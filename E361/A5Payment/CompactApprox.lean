module
public import A5Payment.ReceiverMass
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Finite families of compact sources in the open prefix admit one common
strict time collar; no null original endpoint is deleted from the model. -/
theorem compact_common_collar {K : Q → Set ℝ} (hK : ∀ g, IsCompact (K g))
    {d : ℝ} (hd : 0<d) (hs : ∀ g, K g⊆Ioo 0 d) :
    ∃ ε : ℝ, 0<ε ∧ ∀ g t, t∈K g → ε≤t ∧ t≤d-ε := by
  let T := ⋃ g, K g
  have hTc : IsCompact T := isCompact_iUnion hK
  by_cases hn : T.Nonempty
  · obtain ⟨a,ha,hamin⟩ := hTc.exists_isLeast hn
    obtain ⟨b,hb,hbmax⟩ := hTc.exists_isGreatest hn
    have hTs : T⊆Ioo 0 d := by
      intro t ht
      obtain ⟨g,hg⟩ := mem_iUnion.mp ht
      exact hs g hg
    have ha0 := (hTs ha).1
    have hbd := (hTs hb).2
    refine ⟨min a (d-b),lt_min ha0 (by linarith),?_⟩
    intro g t ht
    have htT : t∈T := mem_iUnion.mpr ⟨g,ht⟩
    have hl := hamin htT
    have hu := hbmax htT
    exact ⟨(min_le_left _ _).trans hl,by have := min_le_right a (d-b); linarith⟩
  · refine ⟨d/2,by linarith,?_⟩
    intro g t ht
    exact False.elim (hn ⟨t,mem_iUnion.mpr ⟨g,ht⟩⟩)

/-- Inner compact approximation with an error in the ORIGINAL normalized mass.
Each fiber loses less than δ, so averaging never introduces a card(Q) loss. -/
theorem compact_mass_approx {S : Q → Set ℝ} (hS : ∀ g, MeasurableSet (S g))
    (hSf : ∀ g, volume (S g)≠⊤) {δ : ℝ} (hδ : 0<δ) :
    ∃ K : Q → Set ℝ, (∀ g, K g⊆S g) ∧ (∀ g, IsCompact (K g)) ∧
      totalMass S/(Fintype.card Q:ℝ)≤totalMass K/(Fintype.card Q:ℝ)+δ := by
  classical
  have hex (g : Q) : ∃ K : Set ℝ, K⊆S g ∧ IsCompact K ∧ volume.real (S g)≤volume.real K+δ := by
    obtain ⟨K,hKS,hKc,hKm⟩ := (hS g).exists_isCompact_lt_add (hSf g)
      (show ENNReal.ofReal δ≠0 by exact ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    refine ⟨K,hKS,hKc,?_⟩
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hKc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩) hKm.le
    rw [ENNReal.toReal_add hKc.measure_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at hh
    exact hh
  choose K hKS hKc hKm using hex
  refine ⟨K,hKS,hKc,?_⟩
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset Q)) => hKm g)
  rw [Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hn := div_le_div_of_nonneg_right hh (card_pos' (Q := Q)).le
  rw [add_div,mul_div_cancel_left₀ δ (ne_of_gt (card_pos' (Q := Q)))] at hn
  exact hn

/-- The complete measurable-source income theorem. Compact approximation,
common collars, safe closed words, actual retained mass and the literal IH are
all proved dependencies; none is an extra theorem premise. -/
theorem measurable_receiver_income {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {low : Bool} {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    {S : ZMod n → Set ℝ} (hSm : ∀ g, MeasurableSet (S g))
    (hSd : ∀ g, S g⊆Ioo 0 d)
    (hS : ∀ g t, t∈S g → t∈D 2 g ∨
      (t∈D 1 g ∧ if low then t<1/3 else 1/3<t)) :
    totalMass S/(n:ℝ)≤cyclicCandidate n η.val d := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hSf (g : ZMod n) : volume (S g)≠⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioo (0:ℝ) d)≠⊤) (measure_mono (hSd g))
  obtain ⟨K,hKS,hKc,hKm⟩ := compact_mass_approx hSm hSf hδ
  obtain ⟨ε,hε,hcollar⟩ := compact_common_collar hKc hd (fun g => (hKS g).trans (hSd g))
  have hqual : ∀ g t, t∈K g → ∃ r, receiverSource (η := η) D low ε d (r,t,g) := by
    intro g t ht
    rcases hS g t (hKS g ht) with h2 | ⟨h1,hside⟩
    · exact ⟨2,(hcollar g t ht).1,(hcollar g t ht).2,Or.inl ⟨rfl,h2⟩⟩
    · exact ⟨1,(hcollar g t ht).1,(hcollar g t ht).2,Or.inr ⟨rfl,h1,hside⟩⟩
  have hc := compact_receiver_income hD ih hε hd hdmax hKc hqual
  simp only [ZMod.card] at hKm
  linarith

#print axioms compact_mass_approx
#print axioms measurable_receiver_income
end Erdos361.A5Payment
