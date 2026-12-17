module
public import Shortcut.W8.Reduction
public import Shortcut.W8EX.Port.PositiveTopSmallComplete
public import Shortcut.W8EX.Port.ZeroTopSmallComplete
public import Shortcut.W8EX.Port.ZeroTopC0Complete

@[expose] public section


/-! W8EX: (E6) for `d < 1/4` and the full (E1) of Prop 8.45, from light copies (`Shortcut.W8EX.Port.*`) of the
old `CoreJia.{ZeroTopSmall,ZeroTopC0,PositiveTopSmall}Complete` proofs. -/

noncomputable section
namespace Shortcut.W8EX
open _root_.CoreJia

/-- (E6) on the range `d < 1/4` (old `ZeroTopSmall` ∪ `ZeroTopC0`). -/
theorem zeroTopPaid_lt_quarter {q ℓ : ℕ} [NeZero q] (X : Model q ℓ) (ht : X.topMass = 0) (hd : X.d < 1 / 4) :
    X.Paid := by
  by_cases hs : X.d ≤ 1 / ((ℓ - 1 : ℕ) : ℝ)
  · exact Shortcut.W8EX.CoreJia.ZeroTopSmallComplete.paid_zero_top_small X ht hs
  · exact Shortcut.W8EX.CoreJia.ZeroTopC0Complete.paid_zero_top_c0 X ht (lt_of_not_ge hs) hd

/-- (E1) of Prop 8.45, same statement as `CoreJiaG6.paid_small`. -/
theorem smallCutoffPaid : Shortcut.W8.SmallCutoffPaid := by
  intro q ℓ _ X hd
  by_cases hz : X.topMass = 0
  · apply zeroTopPaid_lt_quarter X hz
    have h7 := X.large
    have h5 : (5 : ℝ) ≤ ((ℓ - 2 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ ℓ - 2 by omega)
    calc X.d ≤ 1 / ((ℓ - 2 : ℕ) : ℝ) := hd
      _ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      _ < 1 / 4 := by norm_num
  · exact Shortcut.W8EX.CoreJia.PositiveTopSmallComplete.paid_positive_top_small X
      (lt_of_le_of_ne (Shortcut.W8EX.CoreJia.topMass_nonneg X) (Ne.symm hz)) hd

end Shortcut.W8EX

#print axioms Shortcut.W8EX.zeroTopPaid_lt_quarter
#print axioms Shortcut.W8EX.smallCutoffPaid
