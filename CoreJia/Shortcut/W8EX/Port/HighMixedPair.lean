module
-- W8EX port: verbatim copy of `CoreJia.HighMixedPair` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.MiddleMixedPair
public import Shortcut.W8EX.Port.HighOrdinaryBounds

@[expose] public section

namespace CoreJia
end CoreJia

/-! Actual mixed-source bounds in the closed third-to-half window.
The part above time one is paid by the enlarged reflection container,
whose extra length is exactly the physical overflow. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.HighMixedPair
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth RealReflection DenseWordBudget MiddlePrefix MiddleMixedPair

variable {q ℓ : ℕ} [NeZero q]



end Shortcut.W8EX.CoreJia.HighMixedPair

