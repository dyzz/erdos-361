module
public import W0Lean.Propagation
public import W0Lean.AllCorners
public import Erdos361Final.Models

@[expose] public section


set_option autoImplicit false

namespace Erdos361.Final

open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0Propagation
open Set MeasureTheory







variable {Q : Type*} [Fintype Q] [AddCommGroup Q]


/-- PPR assembly §6 and the CR three-anchor consumer. All three bounds
use the same original prefix mass, including at the shared endpoints. -/
theorem prefixMass_middle_of_three_anchors (Ω : Q → Set ℝ)
    (h₁ : prefixMass Ω (79 / 280) ≤ 1 / 20)
    (h₂ : prefixMass Ω (921 / 3080) ≤ 3 / 56)
    (h₃ : prefixMass Ω (67 / 220) ≤ 3 / 55)
    {d : ℝ} (hd : 1 / 4 ≤ d) (hd' : d ≤ 1 / 3) :
    prefixMass Ω d ≤ envelope d := by
  by_cases h : d ≤ 79 / 280
  · exact (prefixMass_mono Ω h).trans (h₁.trans (lower_piece_32 d hd h))
  by_cases h' : d ≤ 2 / 7
  · apply le_trans _ (lower_piece_33 d (le_of_not_ge h) h')
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h)]
  by_cases h'' : d ≤ 921 / 3080
  · exact (prefixMass_mono Ω h'').trans (h₂.trans (lower_piece_34 d (le_of_not_ge h') h''))
  by_cases h₄ : d ≤ 3 / 10
  · apply le_trans _ (lower_piece_35 d (le_of_not_ge h'') h₄)
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h'')]
  by_cases h₅ : d ≤ 67 / 220
  · exact (prefixMass_mono Ω h₅).trans (h₃.trans (lower_piece_36 d (le_of_not_ge h₄) h₅))
  · apply le_trans _ (lower_piece_37 d (le_of_not_ge h₅) hd')
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h₅)]

/-- The upper-half-window part of the same anchor assembly. -/
theorem prefixMass_upper_of_three_anchors (Ω : Q → Set ℝ)
    (h₁ : prefixMass Ω (23 / 60) ≤ 1 / 12)
    (h₂ : prefixMass Ω (59 / 140) ≤ 1 / 10)
    (h₃ : prefixMass Ω (37 / 84) ≤ 3 / 28)
    {d : ℝ} (hd : 1 / 3 ≤ d) (hd' : d ≤ 1 / 2) :
    prefixMass Ω d ≤ envelope d := by
  by_cases h : d ≤ 23 / 60
  · exact (prefixMass_mono Ω h).trans (h₁.trans (lower_piece_38 d hd h))
  by_cases h' : d ≤ 2 / 5
  · apply le_trans _ (lower_piece_39 d (le_of_not_ge h) h')
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h)]
  by_cases h'' : d ≤ 59 / 140
  · exact (prefixMass_mono Ω h'').trans (h₂.trans (lower_piece_40 d (le_of_not_ge h') h''))
  by_cases h₄ : d ≤ 3 / 7
  · apply le_trans _ (lower_piece_41 d (le_of_not_ge h'') h₄)
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h'')]
  by_cases h₅ : d ≤ 37 / 84
  · exact (prefixMass_mono Ω h₅).trans (h₃.trans (lower_piece_42 d (le_of_not_ge h₄) h₅))
  · apply le_trans _ (lower_piece_43 d (le_of_not_ge h₅) hd')
    linarith [prefixMass_lipschitz Ω (le_of_not_ge h₅)]



end Erdos361.Final

#print axioms Erdos361.Final.prefixMass_middle_of_three_anchors
#print axioms Erdos361.Final.prefixMass_upper_of_three_anchors
