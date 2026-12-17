module
-- W8EX port: verbatim copy of `CoreJia.OriginalGrowth` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.TopClock
public import Shortcut.W8EX.Port.FinitePrefix

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual reflection and finite-label growth applied to the unchanged
layered model. Positive mass is used only to obtain a real nonempty anchor. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.OriginalGrowth
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth FinitePrefix TopClock

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)








end Shortcut.W8EX.CoreJia.OriginalGrowth

