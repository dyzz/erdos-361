module
-- W8EX port: verbatim copy of `CoreJia.SparseHighPayment` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SparsePairPayment
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace CoreJia
end CoreJia

/-! Exact finite payment in the high sparse window. All prime layer
counts are covered by their two residue classes; no finite upper bound
or numerical grid is used. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.SparseHighPayment
open _root_.CoreJia
open PrefixPrice SparsePairPayment






end Shortcut.W8EX.CoreJia.SparseHighPayment

