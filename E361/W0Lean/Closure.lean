module
public import W0Lean.Propagation
public import W0Lean.Completion
public import W0Lean.FiniteKneser

@[expose] public section


/-! Exact remaining obligations, NOT a proof of W0. No axioms or placeholder proofs. -/
noncomputable section
namespace Erdos361.W0Closure
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0AllCorners
open Erdos361.W0Propagation Erdos361.W0QuotientModel Erdos361.W0Model
universe u
variable {Q : Type u} [Fintype Q] [AddCommGroup Q]

def CornerMassBounds (Ω : Q → Set ℝ) : Prop :=
  prefixMass Ω (11 / 210 : ℝ) ≤ (1 / 420 : ℝ) ∧
  prefixMass Ω (21 / 380 : ℝ) ≤ (1 / 380 : ℝ) ∧
  prefixMass Ω (10 / 171 : ℝ) ≤ (1 / 342 : ℝ) ∧
  prefixMass Ω (19 / 306 : ℝ) ≤ (1 / 306 : ℝ) ∧
  prefixMass Ω (9 / 136 : ℝ) ≤ (1 / 272 : ℝ) ∧
  prefixMass Ω (17 / 240 : ℝ) ≤ (1 / 240 : ℝ) ∧
  prefixMass Ω (8 / 105 : ℝ) ≤ (1 / 210 : ℝ) ∧
  prefixMass Ω (15 / 182 : ℝ) ≤ (1 / 182 : ℝ) ∧
  prefixMass Ω (7 / 78 : ℝ) ≤ (1 / 156 : ℝ) ∧
  prefixMass Ω (13 / 132 : ℝ) ≤ (1 / 132 : ℝ) ∧
  prefixMass Ω (6 / 55 : ℝ) ≤ (1 / 110 : ℝ) ∧
  prefixMass Ω (11 / 90 : ℝ) ≤ (1 / 90 : ℝ) ∧
  prefixMass Ω (5 / 36 : ℝ) ≤ (1 / 72 : ℝ) ∧
  prefixMass Ω (9 / 56 : ℝ) ≤ (1 / 56 : ℝ) ∧
  prefixMass Ω (4 / 21 : ℝ) ≤ (1 / 42 : ℝ) ∧
  prefixMass Ω (7 / 30 : ℝ) ≤ (1 / 30 : ℝ) ∧
  prefixMass Ω (79 / 280 : ℝ) ≤ (1 / 20 : ℝ) ∧
  prefixMass Ω (921 / 3080 : ℝ) ≤ (3 / 56 : ℝ) ∧
  prefixMass Ω (67 / 220 : ℝ) ≤ (3 / 55 : ℝ) ∧
  prefixMass Ω (23 / 60 : ℝ) ≤ (1 / 12 : ℝ) ∧
  prefixMass Ω (59 / 140 : ℝ) ≤ (1 / 10 : ℝ) ∧
  prefixMass Ω (37 / 84 : ℝ) ≤ (3 / 28 : ℝ)

def SmallMassBound (Ω : Q → Set ℝ) : Prop :=
  ∀ d : ℝ, 0<d → d≤1/20 → prefixMass Ω d ≤ envelope d

/-- Full equivalence: the geometry of the continuum is discharged. The model
    bounds at the corners and on the small interval remain to be proved. -/
theorem w0_iff_small_and_corners : W0 Q ↔
    ∀ Ω : Q → Set ℝ, Admissible Ω → SmallMassBound Ω ∧ CornerMassBounds Ω := by
  constructor
  · intro h Ω hΩ
    refine ⟨?_, ?_⟩
    · intro d hd hdhi
      exact h Ω hΩ d hd (by linarith)
    · have h0 := h Ω hΩ
      unfold CornerMassBounds
      refine ⟨?_, ?_⟩
      · have hc := h0 (11 / 210 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_11_210] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (21 / 380 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_21_380] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (10 / 171 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_10_171] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (19 / 306 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_19_306] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (9 / 136 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_9_136] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (17 / 240 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_17_240] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (8 / 105 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_8_105] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (15 / 182 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_15_182] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (7 / 78 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_7_78] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (13 / 132 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_13_132] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (6 / 55 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_6_55] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (11 / 90 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_11_90] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (5 / 36 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_5_36] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (9 / 56 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_9_56] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (4 / 21 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_4_21] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (7 / 30 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_7_30] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (79 / 280 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_79_280] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (921 / 3080 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_921_3080] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (67 / 220 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_67_220] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (23 / 60 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_23_60] using hc
      refine ⟨?_, ?_⟩
      · have hc := h0 (59 / 140 : ℝ) (by norm_num) (by norm_num)
        simpa only [envelope_59_140] using hc
      have hc := h0 (37 / 84 : ℝ) (by norm_num) (by norm_num)
      simpa only [envelope_37_84] using hc
  · intro h Ω hΩ d hd hdhi
    obtain ⟨hs, hc⟩ := h Ω hΩ
    by_cases hsmall : d≤1/20
    · exact hs d hd hsmall
    rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21⟩
    exact prefixMass_large_band Ω hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 d (le_of_lt (lt_of_not_ge hsmall)) hdhi


end Erdos361.W0Closure
