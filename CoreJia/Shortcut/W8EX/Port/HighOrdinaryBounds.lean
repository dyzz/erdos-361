module
-- W8EX port: verbatim copy of `CoreJia.HighOrdinaryBounds` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.OrdinaryBands
public import Shortcut.W8EX.Port.GammaOrdinary

@[expose] public section

namespace CoreJia
end CoreJia

/-! Explicit high-window lower bounds for the original ordinary supremum.
The two contributing fifth bands belong to one actual additive source.
Their open endpoints are used only by compact approximation; no actual
model fibre or atom is removed. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Shortcut.W8EX.CoreJia.HighOrdinaryBounds
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations


variable {q ℓ : ℕ} [NeZero q]




end Shortcut.W8EX.CoreJia.HighOrdinaryBounds

