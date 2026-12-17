module
public import Shortcut.W8EX.Small
public import Shortcut.W8EX.Port.ZeroTopMiddleComplete
public import Shortcut.W8EX.Port.ZeroTopHighSparse

@[expose] public section


/-! W8EX: (E6) of Prop 8.45 (`Shortcut.W8.ZeroTopPaid`) from light copies of the old proofs, except for one
residual window: zero top, `1/3 ≤ d` and strictly dense bottom (`d/2 < bot`).  That window is exported as the
hypothesis `DenseHighZeroTop`; it is discharged
* by any proof of Thm 8.221 for all models with `1/3 ≤ d` (`zeroTopPaid_of_upper`), or
* unconditionally by the (heavier) port in `Shortcut.W8EX.DenseHigh` (`zeroTopPaid`). -/

noncomputable section
namespace Shortcut.W8EX
open _root_.CoreJia
open Shortcut.W8EX.CoreJia.HalfSupport Shortcut.W8EX.CoreJia.ModelRestriction Shortcut.W8EX.CoreJia.MiddlePrefix
open Shortcut.W8EX.CoreJia.DenseWordBudget


/-- (E6) on `d < 1/3`: old ZeroTopSmall ∪ ZeroTopC0 ∪ ZeroTopMiddle (all light). -/
theorem zeroTopPaid_lt_third {q ℓ : ℕ} [NeZero q] (X : Model q ℓ) (ht : X.topMass = 0) (hd : X.d < 1 / 3) :
    X.Paid := by
  by_cases hq : X.d < 1 / 4
  · exact zeroTopPaid_lt_quarter X ht hq
  · exact Shortcut.W8EX.CoreJia.ZeroTopMiddleComplete.paid_zero_top_middle X ht (le_of_not_gt hq) hd.le



/-- (E6) from the upper window (Thm 8.221 in the form "every model with `1/3 ≤ d` is paid"). -/
theorem zeroTopPaid_of_upper (hU : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), 1 / 3 ≤ X.d → X.Paid) :
    Shortcut.W8.ZeroTopPaid := by
  intro q ℓ _ X ht
  by_cases hd : X.d < 1 / 3
  · exact zeroTopPaid_lt_third X ht hd
  · exact hU q ℓ X (le_of_not_gt hd)

end Shortcut.W8EX

#print axioms Shortcut.W8EX.zeroTopPaid_lt_third
#print axioms Shortcut.W8EX.zeroTopPaid_of_upper
