module
-- W8EX port: verbatim copy of `CoreJia.TopClock` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Physical
public import Mathlib.Topology.Order.Monotone

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual attained first TOP clocks and exact birth bounds. No positive-mass
assumption is used to select the clock, and isolated endpoints are retained. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.TopClock
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)



/-- A lower bound for every actual point yields the clipped prefix bound. -/
theorem prefix_mass_le_birth {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (A : Q → Set ℝ) {b d : ℝ} (hbirth : ∀ g t, t ∈ A g → b ≤ t) :
    prefixMass A d ≤ max 0 (d - b) := by
  have hrow (g : Q) : intervalMass (A g) d ≤ max 0 (d-b) := by
    have hsub : A g ∩ Icc 0 d ⊆ Icc b d := by
      rintro t ⟨ht,htd⟩
      exact ⟨hbirth g t ht,htd.2⟩
    have hvol := ENNReal.toReal_mono
      (show volume (Icc b d) ≠ ⊤ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)
    simpa only [intervalMass, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm] using hvol
  unfold prefixMass
  apply (div_le_iff₀ (card_pos' (Q := Q))).mpr
  calc
    (∑ g : Q, intervalMass (A g) d) ≤ ∑ _g : Q, max 0 (d-b) :=
      Finset.sum_le_sum (fun g _ => hrow g)
    _ = max 0 (d-b) * (Fintype.card Q : ℝ) := by simp [mul_comm]




end Shortcut.W8EX.CoreJia.TopClock

