module
-- W8EX port: verbatim copy of `CoreJia.PhaseOrdinary` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SafeIdealOrdinary
public import Shortcut.W8EX.Port.CommonPhaseWords
public import Shortcut.W8EX.Port.PhaseAveragedMass

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual original Model wrapper for finite common-phase coverage.
Every finite-frequency bound follows from closed ordinary completions of
positive compact inner approximations to the actual word-safe source. The
same original ideal J is used throughout; no supremum attainment is asserted.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace Shortcut.W8EX.CoreJia.PhaseOrdinary
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q]

def strip {r : ℕ} (c : ℝ) (B : Fin r → ZMod q → Set ℝ) (α : ℝ) (N : ℕ)
    (i : Fin r) (g : ZMod q) : Set ℝ :=
  B i g ∩ PhaseMeasure.scaledWindow ((N : ℝ)+α)
    (α*c*(i.val : ℝ)/r) (α*c*((i.val : ℝ)+1)/r)

def source {r : ℕ} (X : Model q ℓ) (c : ℝ) (B : Fin r → ZMod q → Set ℝ)
    (α : ℝ) (N : ℕ) (g : ZMod q) : Set ℝ :=
  X.w8ex_safeIdeal g ∪ ⋃ i : Fin r, strip c B α N i g


theorem source_measurable {r : ℕ} (X : Model q ℓ) (c : ℝ) (B : Fin r → ZMod q → Set ℝ)
    (hB : ∀ i g, MeasurableSet (B i g)) (α : ℝ) (N : ℕ) (g : ZMod q) :
    MeasurableSet (source X c B α N g) :=
  PhaseAveragedMass.source_measurable X.w8ex_safeIdeal (safeIdeal_measurable X) c B hB α N g




/-- The pointwise all-word hypothesis is proved for rank and time sources
in their respective modules. It is not an ordinary mass inequality. -/
theorem finite_phase_price {r : ℕ} (hr : 0 < r) (X : Model q ℓ)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (B : Fin r → ZMod q → Set ℝ) (hB : ∀ i g, MeasurableSet (B i g))
    (hBJ : ∀ i g, Disjoint (B i g) (X.w8ex_safeIdeal g))
    (hwords : ∀ (α : ℝ), 0 < α → α < 1 → ∀ (N n : ℕ),
      ((1 : ℝ),X.eta) ∉ PositiveCompactCompletion.words
        {p : ℝ × ZMod q | p.1 ∈ source X c B α N p.2} n) :
    X.w8ex_safeMass + c/r * (∑ i, prefixMass (B i) X.d) ≤ X.ordinary := by
  apply PhaseAveragedMass.finite_phase_price hr X.w8ex_safeIdeal X.d X.ordinary c hc hc1 B hB hBJ
  intro α hα hα1 N
  exact borel_word_mass_le_ordinary X (source X c B α N)
    (source_measurable X c B hB α N) (hwords α hα hα1 N)

end Shortcut.W8EX.CoreJia.PhaseOrdinary

