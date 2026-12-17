module
public import Erdos361.Paper.ScalarModel
public import Erdos361.Paper.Window.Final

@[expose] public section


/-!
# The window lemma for clocked families (E361_Unified §5)

`Clocked.win`: a clocked completed family is a `Window.Win`; hence `prefixMass X d ≤ envelope d`
by the corner estimates of `Window/`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers

namespace Erdos361.Paper.Scalar

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {X : Q → Set ℝ} {ν : Q}

namespace Clocked
variable {a : ℝ} (hX : Clocked X ν a)
include hX

theorem mass_low {t : ℝ} (ht : t ≤ a) : prefixMass X t = 0 := by
  have h := hX.toComp.slice_empty hX.pos.le fun g t ht hm =>
    (not_le_of_gt ht.2) (hX.least g t hm ht.1)
  rw [mass_nonpos X le_rfl, sub_zero] at h
  exact le_antisymm ((prefixMass_mono _ ht).trans_eq h) (prefixMass_nonneg _ _)

theorem mass_high {t : ℝ} (ht : 1 ≤ t) : prefixMass X t = t - 1 / 2 := by
  have h1 := hX.toComp.mass_one
  have h2 := hX.toComp.slice 1 t
  have h3 : (∫ x in (1 : ℝ)..t, density X x) = ∫ _x in (1 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht fun x hx => ?_
    have hc : (Fintype.card Q : ℝ) ≠ 0 := (card_pos' (Q := Q)).ne'
    simp [density, occupancy, hX.full _ _ hx.1, hc]
  rw [h3, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

theorem win : Window.Win 1 a (prefixMass X) {t | ∃ g, t ∈ X g} where
  L_pos := one_pos
  a_pos := hX.pos
  a_half := hX.half
  nonneg := prefixMass_nonneg _
  mono := fun h => prefixMass_mono _ h
  lip := fun h => by have := prefixMass_lipschitz X h; linarith
  low := hX.mass_low
  refl := fun t => by
    rcases lt_or_ge t 0 with h | h
    · rw [mass_nonpos X h.le, hX.mass_high (by linarith)]; ring
    rcases le_or_gt t 1 with h' | h'
    · exact hX.toComp.reflection h h'
    · rw [mass_nonpos X (by linarith : 1 - t ≤ 0), hX.mass_high h'.le]; ring
  time_mul := fun k => by
    obtain ⟨σ, hσ⟩ := hX.root
    exact ⟨k • σ, hX.toComp.multiple_mem hσ k⟩
  time_add := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g + h, hX.add _ _ _ _ hg hh⟩
  time_ex := fun hxy h => by
    obtain ⟨g, t, ht, h1, h2⟩ := hX.toComp.positive_slice_nonempty hxy h
    exact ⟨t, ⟨g, ht⟩, h1, h2⟩
  slice := fun ⟨t, ⟨g, ht⟩, h1, h2⟩ ⟨s, ⟨h, hs⟩, h3, h4⟩ =>
    hX.toComp.slice_sum ⟨g, t, ht, h1, h2⟩ ⟨h, s, hs, h3, h4⟩
  window := fun ⟨g, hs⟩ hs0 hs2 hx hy hxy => hX.window _ g hs hs0 hs2 _ _ hx hy hxy
  wmono := fun {s x y} ⟨g, hs⟩ hxy => by
    have h := hX.toComp.slice_anchor hs (by linarith : x - s ≤ y - s)
    rw [sub_add_cancel, sub_add_cancel] at h
    linarith
  center := fun ⟨_, ht⟩ hn hc hbd => hX.toComp.center_bound hn ht hc hbd

/-- The window lemma: the staircase bound for every clocked completed family. -/
theorem bound {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) : prefixMass X d ≤ envelope d :=
  Window.win_bound hX.win hd hd2

end Clocked

end Erdos361.Paper.Scalar
end
