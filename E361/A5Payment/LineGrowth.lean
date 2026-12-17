module
public import A5Payment.Reflection
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section


set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.A5Payment

/-- One-dimensional compact sumset growth. The two translated copies can meet
only at one endpoint, so their entire Lebesgue masses add. -/
theorem compact_real_growth {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    volume.real A+volume.real B ≤ volume.real (A+B) := by
  obtain ⟨a, ha, hmax⟩ := hA.exists_isGreatest hAn
  obtain ⟨b, hb, hmin⟩ := hB.exists_isLeast hBn
  let L := (fun x : ℝ => x+b) '' A
  let R := (fun y : ℝ => a+y) '' B
  have hLc : IsCompact L := hA.image (continuous_id.add continuous_const)
  have hRc : IsCompact R := hB.image (continuous_const.add continuous_id)
  have hLm : volume.real L=volume.real A := by
    change (volume ((fun x : ℝ => x+b) '' A)).toReal = _
    rw [Set.image_add_right, measure_preimage_add_right]
    rfl
  have hRm : volume.real R=volume.real B := by
    change (volume ((fun y : ℝ => a+y) '' B)).toReal = _
    rw [Set.image_add_left, measure_preimage_add]
    rfl
  have hsub : L∩R ⊆ {a+b} := by
    rintro t ⟨⟨x,hx,hxt⟩,⟨y,hy,hyt⟩⟩
    have hxmax := hmax hx
    have hymin := hmin hy
    change t=a+b
    linarith
  have hnullm : volume (L∩R)=0 := measure_mono_null hsub (measure_singleton (a+b))
  have hnull : volume.real (L∩R)=0 := congrArg ENNReal.toReal hnullm
  have hsum := measureReal_union_add_inter (μ := volume) hRc.measurableSet
    hLc.measure_lt_top.ne hRc.measure_lt_top.ne
  rw [hnull, hLm, hRm, add_zero] at hsum
  have hinc : L∪R ⊆ A+B := by
    intro t ht
    rcases ht with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · exact Set.add_mem_add hx hb
    · exact Set.add_mem_add ha hy
  rw [← hsum]
  exact measureReal_mono hinc (hA.add hB).measure_lt_top.ne

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def totalMass (A : Q → Set ℝ) : ℝ := ∑ g : Q, volume.real (A g)

def support (A : Q → Set ℝ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun g => (A g).Nonempty)

theorem totalMass_support (A : Q → Set ℝ) :
    totalMass A=∑ g ∈ support A, volume.real (A g) := by
  classical
  unfold totalMass support
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro g _ hg
  have hh : ¬(A g).Nonempty := by simpa using hg
  simp [Set.not_nonempty_iff_eq_empty.mp hh]

/-- Finite-label growth for nested compact actual sources. Nonemptiness of the
smaller source is retained even when its measure is zero. -/
theorem nested_compact_growth {A B C : Q → Set ℝ}
    (hA : ∀ g, IsCompact (A g)) (hB : ∀ g, IsCompact (B g))
    (hC : ∀ g, IsCompact (C g)) (hBA : ∀ g, B g⊆A g)
    (hBn : ∃ g, (B g).Nonempty)
    (hadd : ∀ g h s t, s∈A g → t∈B h → s+t∈C (g+h)) :
    totalMass A+totalMass B ≤ totalMass C := by
  classical
  have hSne : (support B).Nonempty := by
    obtain ⟨g,hg⟩ := hBn
    exact ⟨g,by simp [support,hg]⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (support B) (fun g => volume.real (B g)) hSne
  have hbn : (B b).Nonempty := by simpa [support] using hb
  have hsub : support B⊆support A := by
    intro g hg
    have hgn : (B g).Nonempty := by simpa [support] using hg
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hgn.mono (hBA g)
  have hmassB : totalMass B≤(support A).card*volume.real (B b) := by
    rw [totalMass_support B]
    calc
      _ ≤ ∑ _g ∈ support B, volume.real (B b) := Finset.sum_le_sum (fun g hg => hmax g hg)
      _ = (support B).card*volume.real (B b) := by simp
      _ ≤ (support A).card*volume.real (B b) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  have hsingle (g : Q) (hg : g∈support A) :
      volume.real (A g)+volume.real (B b) ≤ volume.real (C (g+b)) := by
    have hgn : (A g).Nonempty := by simpa [support] using hg
    apply (compact_real_growth (hA g) (hB b) hgn hbn).trans
    apply measureReal_mono _ (hC (g+b)).measure_lt_top.ne
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact hadd g b s t hs ht
  have hsum := Finset.sum_le_sum hsingle
  rw [Finset.sum_add_distrib, ← totalMass_support A] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsmall : (∑ g ∈ support A, volume.real (C (g+b)))≤totalMass C := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (support A))
      (fun g _ _ => show 0≤volume.real (C (g+b)) by positivity)
    apply hle.trans_eq
    exact Equiv.sum_comp (Equiv.addRight b) (fun g => volume.real (C g))
  linarith

#print axioms compact_real_growth
#print axioms nested_compact_growth
end Erdos361.A5Payment
