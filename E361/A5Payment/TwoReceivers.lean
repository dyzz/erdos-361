module
public import A5Payment.CompactApprox

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem open_prefix_mass (A : Set ℝ) (d : ℝ) :
    volume.real (A∩Ioo 0 d)=intervalMass A d := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne d] with t ht0 htd
  simp only [mem_inter_iff,mem_Ioo,mem_Icc]
  constructor
  · rintro ⟨ha,h0,hd⟩; exact ⟨ha,h0.le,hd.le⟩
  · rintro ⟨ha,h0,hd⟩
    exact ⟨ha,lt_of_le_of_ne h0 (Ne.symm ht0),lt_of_le_of_ne hd htd⟩

def receiverSet (D : ℕ → Q → Set ℝ) (low : Bool) (d : ℝ) (g : Q) : Set ℝ :=
  (D 2 g ∪ (D 1 g∩if low then Iio (1/3) else Ioi (1/3)))∩Ioo 0 d

def receiverIncome (D : ℕ → Q → Set ℝ) (low : Bool) (d : ℝ) : ℝ :=
  totalMass (receiverSet D low d)/(Fintype.card Q:ℝ)

theorem receiverSet_measurable {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    (low : Bool) (d : ℝ) (g : Q) : MeasurableSet (receiverSet D low d g) := by
  unfold receiverSet
  apply MeasurableSet.inter _ measurableSet_Ioo
  apply MeasurableSet.union (hD.closed 2 (by omega) g).measurableSet
  apply MeasurableSet.inter (hD.closed 1 (by omega) g).measurableSet
  cases low <;> simp

theorem receiver_income_le {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) (low : Bool) :
    receiverIncome D low d≤cyclicCandidate n η.val d := by
  simp only [receiverIncome,ZMod.card]
  apply measurable_receiver_income hD ih (low := low) hd hdmax (receiverSet_measurable hD low d)
    (fun _ => Set.inter_subset_right)
  intro g t ht
  rcases ht.1 with h2 | ⟨h1,hside⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h1,by cases low <;> simpa using hside⟩

/-- Exact overlap accounting: the two receivers share exactly D2; their union
is D1 except for a null one-third slice and the original null endpoints. -/
theorem receiver_income_sum {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    (d : ℝ) : receiverIncome D true d+receiverIncome D false d=
      prefixMass (D 1) d+prefixMass (D 2) d := by
  classical
  have hf (g : Q) : volume.real (receiverSet D true d g)+volume.real (receiverSet D false d g)=
      intervalMass (D 1 g) d+intervalMass (D 2 g) d := by
    let L := receiverSet D true d g
    let R := receiverSet D false d g
    have hfin (low : Bool) : volume (receiverSet D low d g)≠⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Ioo (0:ℝ) d)≠⊤) (measure_mono Set.inter_subset_right)
    have hinter : L∩R=D 2 g∩Ioo 0 d := by
      ext t
      simp only [L,R,receiverSet,Bool.false_eq_true,↓reduceIte,mem_inter_iff,mem_union,mem_Iio,mem_Ioi]
      have hh : ¬(t<(1:ℝ)/3 ∧ 1/3<t) := by intro ⟨ha,hb⟩; linarith
      tauto
    have hunion : volume (L∪R)=volume (D 1 g∩Ioo 0 d) := by
      apply measure_congr
      filter_upwards [volume.ae_ne (1/3:ℝ)] with t ht
      have hnest : t∈D 2 g → t∈D 1 g := fun hh => hD.nested 1 2 (by omega) (by omega) g hh
      have hside : t<(1:ℝ)/3 ∨ 1/3<t := lt_or_gt_of_ne ht
      simp only [L,R,receiverSet,Bool.false_eq_true,↓reduceIte,mem_inter_iff,mem_union,mem_Iio,mem_Ioi]
      tauto
    have hh := measureReal_union_add_inter (μ := volume)
      (receiverSet_measurable hD false d g) (hfin true) (hfin false)
    rw [hinter] at hh
    change (volume (L∪R)).toReal+_= _ at hh
    rw [hunion] at hh
    change volume.real (D 1 g∩Ioo 0 d)+volume.real (D 2 g∩Ioo 0 d)=_ at hh
    rw [open_prefix_mass,open_prefix_mass] at hh
    exact hh.symm
  have hh := Finset.sum_congr rfl (fun g (_ : g∈(Finset.univ : Finset Q)) => hf g)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  unfold receiverIncome totalMass prefixMass
  rw [← add_div,← add_div,hh]

theorem two_receiver_budget {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) :
    prefixMass (D 1) d+prefixMass (D 2) d≤2*cyclicCandidate n η.val d := by
  have hl := receiver_income_le hD ih hd hdmax true
  have hr := receiver_income_le hD ih hd hdmax false
  rw [← receiver_income_sum hD d]
  linarith

/-- The part of D1 not retained by the lower receiver lies in the actual
upper time tail, whose full-label capacity is (d-1/3)+. -/
theorem first_income_tail {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    (d : ℝ) : prefixMass (D 1) d≤receiverIncome D true d+max 0 (d-1/3) := by
  have hf (g : Q) : intervalMass (D 1 g) d≤
      volume.real (receiverSet D true d g)+max 0 (d-1/3) := by
    have hsub : D 1 g∩Ioo 0 d⊆receiverSet D true d g∪Icc (1/3) d := by
      intro t ht
      by_cases hh : t<1/3
      · exact Or.inl ⟨Or.inr ⟨ht.1,hh⟩,ht.2⟩
      · exact Or.inr ⟨le_of_not_gt hh,ht.2.2.le⟩
    have hfin : volume (receiverSet D true d g)≠⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Ioo (0:ℝ) d)≠⊤) (measure_mono Set.inter_subset_right)
    have hufin : volume (receiverSet D true d g∪Icc (1/3) d)≠⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin,by simp⟩) (measure_union_le _ _)
    have hm := (measureReal_mono (μ := volume) hsub hufin).trans
      (measureReal_union_le _ _)
    rw [open_prefix_mass] at hm
    have hv : volume.real (Icc (1/3:ℝ) d)=max 0 (d-1/3) := by
      simp only [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal']; exact max_comm _ _
    rwa [hv] at hm
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset Q)) => hf g)
  rw [Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hn := div_le_div_of_nonneg_right hh (card_pos' (Q := Q)).le
  rw [add_div,mul_div_cancel_left₀ _ (ne_of_gt (card_pos' (Q := Q)))] at hn
  exact hn

#print axioms two_receiver_budget
#print axioms first_income_tail
end Erdos361.A5Payment
