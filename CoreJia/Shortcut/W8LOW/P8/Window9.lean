module
public import Shortcut.W8LOW.P8.Parts
public import Shortcut.W8LOW.P8.Part9At1
public import Shortcut.W8LOW.P8.Part9At11

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap9 : capOK 25 (56/9) (1/9) 11 1 = true := by decide +kernel
theorem row9Checked : rowOK 25 (56/9) (1/9) 11 1 7 = true :=
  assemble cap9 (joinParts (joinParts (joinParts (joinParts wnd9_1 wnd9_11) wnd9_21) wnd9_31) wnd9_41) (by decide +kernel)

end Shortcut.W8LOW.P8
