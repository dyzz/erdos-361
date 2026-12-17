module
public import A5Payment.HalfDensity
public import A5Payment.TwoReceivers
public import PrefixGeometry

@[expose] public section


set_option autoImplicit false

namespace Erdos361.Final
open Set Erdos361.W0Contract Erdos361.W0Foundations Erdos361.A5Payment

/-- Two ordinary receivers account for the middle three A5 layers using
their exact overlap. The first and top layers keep their original scores. -/
theorem a5_layerMass_le_two_receivers {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5 * n)) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1 / 2) :
    5 * layerMass 4 D d ≤ prefixMass (D 0) d + 3 * cyclicCandidate n η.val d + prefixMass (D 4) d := by
  have h12 := two_receiver_budget hD ih hd hh
  have h21 := prefixMass_layer_mono hD (show 1 ≤ 2 by decide) (by decide) d
  have h32 := prefixMass_layer_mono hD (show 2 ≤ 3 by decide) (by decide) d
  simp [layerMass, Finset.sum_range_succ] at ⊢
  linarith

/-- The top layer is bounded by either middle receiver's candidate.
The two lower middle layers already have a joint bound of twice this price. -/
theorem a5_topMass_le_candidate {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5 * n)) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1 / 2) :
    prefixMass (D 4) d ≤ cyclicCandidate n η.val d := by
  have h12 := two_receiver_budget hD ih hd hh
  have h21 := prefixMass_layer_mono hD (show 1 ≤ 2 by decide) (by decide) d
  have h42 := prefixMass_layer_mono hD (show 2 ≤ 4 by decide) (by decide) d
  linarith

theorem stair_five_of_third_half {d : ℝ} (hd : 1 / 3 ≤ d) (hh : d ≤ 1 / 2) :
    stair 5 d = (2 * d - 1 / 4) / 5 := by
  norm_num [stair, Finset.sum_range_succ]
  rw [max_eq_right (by linarith only [hd] : 0 ≤ d), max_eq_right (by linarith only [hd] : 0 ≤ d - 1 / 4),
    max_eq_left (by linarith only [hh] : d - 1 / 2 ≤ 0), max_eq_left (by linarith only [hh] : d - 3 / 4 ≤ 0)]
  ring

/-- The two receiver estimates take place at the smaller modulus, while
the first and top layers can also use the full modulus's price. -/
theorem a5_layerMass_le_of_endLayers {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5 * n)) {d B : ℝ} (hd : 0 < d) (hh : d ≤ 1 / 2)
    (hB : cyclicCandidate n η.val d ≤ B)
    (hends : prefixMass (D 0) d + prefixMass (D 4) d ≤ 2 * B) :
    layerMass 4 D d ≤ B := by
  linarith [a5_layerMass_le_two_receivers hD ih hd hh]

/-- All top fibers are retained. This exit uses only their scored mass,
so it applies to zero mass with actual top points and to positive mass. -/
theorem a5_layerMass_le_of_small_top {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5 * n)) {d : ℝ} (hd : 1 / 3 ≤ d) (hh : d ≤ 1 / 2)
    (h_top : prefixMass (D 4) d ≤ (3 * d - 1) / 10) :
    layerMass 4 D d ≤ max (stair 5 d) (cyclicCandidate n η.val d) := by
  have hd0 : 0 < d := by linarith only [hd]
  by_cases hbottom : prefixMass (D 0) d ≤ d / 2
  · apply a5_layerMass_le_of_endLayers hD ih hd0 hh (le_max_right _ _)
    have hp := le_max_left (stair 5 d) (cyclicCandidate n η.val d)
    rw [stair_five_of_third_half hd hh] at hp ⊢
    linarith
  · exact (half_density hD ih hd0 hh (lt_of_not_ge hbottom)).trans (le_max_left _ _)




end Erdos361.Final

#print axioms Erdos361.Final.a5_layerMass_le_two_receivers
#print axioms Erdos361.Final.a5_topMass_le_candidate
#print axioms Erdos361.Final.a5_layerMass_le_of_endLayers
#print axioms Erdos361.Final.a5_layerMass_le_of_small_top
