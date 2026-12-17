module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap3 : capOK 14 (4) (5/28) 7 1 = true := by decide +kernel
private theorem wnd3_1 : partOK 14 (4) (5/28) 7 (List.range' 1 10) = true := by decide +kernel
theorem row3Checked : rowOK 14 (4) (5/28) 7 1 7 = true :=
  assemble cap3 wnd3_1 (by decide +kernel)

end Shortcut.W8LOW.P8
