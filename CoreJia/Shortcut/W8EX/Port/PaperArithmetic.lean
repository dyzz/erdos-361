module
-- W8EX port: verbatim copy of `CoreJia.PaperArithmetic` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Physical

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Numerical implications from the paper. Geometric inputs are explicit;
these theorems do not certify the constructions that supply those inputs. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model Erdos361.Final




namespace SevenArithmetic

/-- §7(x), including zero-mass cases. The mixed growth row is demanded
only when the relevant higher mass is positive. -/
theorem late_clock {a f0 f1 f2 f3 f4 f5 f6 : ℝ}
    (ha : 2 / 3 ≤ a) (ha' : a ≤ 1)
    (h0 : f0 ≤ 5 / 12 - 1 / 2 + a / 2)
    (h1 : f1 ≤ 5 / 12 - a / 6) (h2 : f2 ≤ 5 / 12 - a / 3)
    (h3 : f3 ≤ max 0 (5 / 12 - a / 2))
    (h4 : f4 ≤ f3) (h5 : f5 ≤ f4) (h6 : f6 = 0)
    (hn4 : 0 ≤ f4) (hn5 : 0 ≤ f5)
    (h15 : 0 < f5 → f1 + f5 ≤ 5 / 6 - a)
    (h24 : 0 < f4 → f2 + f4 ≤ 5 / 6 - a)
    (hcap1 : f1 ≤ 1 / 4) (hcap2 : f2 ≤ 1 / 10) :
    f0 + f1 + f2 + f3 + f4 + f5 + f6 ≤ 3 / 4 := by
  by_cases h : 5 / 6 ≤ a
  · rw [max_eq_left (by linarith)] at h3
    linarith
  have hbirth : f3 ≤ 5 / 12 - a / 2 := by
    rwa [max_eq_right (by linarith)] at h3
  by_cases hp5 : 0 < f5
  · have := h15 hp5
    have := h24 (lt_of_lt_of_le hp5 h5)
    linarith
  have hz5 : f5 = 0 := by linarith
  by_cases hp4 : 0 < f4
  · have := h24 hp4
    linarith
  have hz4 : f4 = 0 := by linarith
  linarith






end SevenArithmetic
end Shortcut.W8EX.CoreJia
