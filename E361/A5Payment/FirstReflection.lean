module
public import A5Payment.Support

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem bounded_total_eq_prefix (Y : Q → Set ℝ) {b : ℝ}
    (hs : ∀ g, Y g⊆Icc 0 b) : totalMass Y/(Fintype.card Q:ℝ)=prefixMass Y b := by
  unfold totalMass prefixMass intervalMass
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Set.inter_eq_left.mpr (hs g)]
  rfl

/-- Reflection capacity with endpoint atoms preserved and counted with mass zero. -/
theorem bounded_reflection_mass {Y : Q → Set ℝ}
    (hY : ∀ g, MeasurableSet (Y g)) {L U : ℝ} {η : Q}
    (hL : 0≤L) (hLU : L≤U) (hs : ∀ g, Y g⊆Icc L U)
    (hpair : ∀ t∈Icc L U, ∀ g, t∈Y g → L+U-t∉Y (η-g)) :
    totalMass Y/(Fintype.card Q:ℝ)≤(U-L)/2 := by
  have hz : prefixMass Y L=0 := prefix_zero_of_support Y (fun g t ht => (hs g ht).1) le_rfl
  have hh := pair_integral_bound hY hLU η hpair
  have he := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hY 0 L) (density_integrable hY L U)
  rw [integral_eq_prefix hY hL, integral_eq_prefix hY (hL.trans hLU),hz,zero_add] at he
  rw [he] at hh
  rw [bounded_total_eq_prefix Y (fun g t ht => ⟨hL.trans (hs g ht).1,(hs g ht).2⟩)]
  exact hh

/-- The last geometric row needed by the half-density theorem. This derives
it from the actual first-layer sumset and top onset, not from a price budget. -/
theorem first_reflection_row {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {d e : ℝ} (hd : 1/4≤d) (hdmax : d≤1/2) (he : 0≤e) (hemax : e≤d/2)
    (htop : ∀ g t, t∈D 4 g → 1-2*e≤t) :
    prefixMass (D 1) d≤max (e/2) (d-1/4) := by
  by_cases hp : 0<prefixMass (D 1) d
  · let A := prefixFamily D 1 d
    let Y := sumFamily A A
    let L := min (1/2-e) (1-2*d)
    let U := 1-L
    have hAc : ∀ g, IsCompact (A g) := prefixFamily_compact hD (by omega) d
    have hYc : ∀ g, IsCompact (Y g) := sumFamily_compact hAc hAc
    have hY2 : ∀ g, Y g⊆D 2 g := by
      intro g t ht
      obtain ⟨h,ht⟩ := mem_iUnion.mp ht
      obtain ⟨s,hs,u,hu,rfl⟩ := ht
      have hh := hD.additive 1 1 (by omega) (by omega) h (g-h) s u hs.1 hu.1
      simpa using hh
    have hlow := first_support hD htop
    have hLs : L≤1/2-e := min_le_left _ _
    have hL2 : L≤1-2*d := min_le_right _ _
    have hL0 : 0≤L := le_min (by linarith) (by linarith)
    have hLU : L≤U := by dsimp [U]; linarith
    have hs : ∀ g, Y g⊆Icc L U := by
      intro g t ht
      obtain ⟨h,ht⟩ := mem_iUnion.mp ht
      obtain ⟨s,hs,u,hu,rfl⟩ := ht
      have hh1 := hlow h s hs.1
      have hh2 := hlow (g-h) u hu.1
      exact ⟨by linarith,by dsimp [U]; linarith [hs.2.2,hu.2.2]⟩
    have hm := bounded_reflection_mass (fun g => (hYc g).measurableSet) hL0 hLU hs
      (η := η) (by
        intro t _ g ht hr
        have hh := hD.additive 2 2 (by omega) (by omega) g (η-g) t (L+U-t)
          (hY2 g ht) (hY2 (η-g) hr)
        apply hD.avoids
        have hs1 : L+U=1 := by dsimp [U]; ring
        convert hh using 1 <;> simp <;> linarith)
    have hg := sumFamily_nested_mass hAc hAc (fun _ => Set.Subset.rfl)
      (positive_prefix_nonempty D 1 d hp)
    have hnorm := div_le_div_of_nonneg_right hg (card_pos' (Q := Q)).le
    rw [add_div,prefixFamily_mass] at hnorm
    have hbound : (U-L)/2=2*max (e/2) (d-1/4) := by
      dsimp [U,L]
      rcases le_total (1/2-e) (1-2*d) with hh | hh
      · rw [min_eq_left hh,max_eq_left (by linarith : d-1/4≤e/2)]
        ring
      · rw [min_eq_right hh,max_eq_right (by linarith : e/2≤d-1/4)]
        ring
    rw [hbound] at hm
    linarith
  · have hn : prefixMass (D 1) d≤0 := le_of_not_gt hp
    exact hn.trans ((by linarith : (0:ℝ)≤e/2).trans (le_max_left _ _))

#print axioms first_reflection_row
end Erdos361.A5Payment
