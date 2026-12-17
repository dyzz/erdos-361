module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap4 : capOK 14 (9/2) (1/6) 7 1 = true := by decide +kernel
private theorem wnd4_1 : partOK 14 (9/2) (1/6) 7 (List.range' 1 8) = true := by decide +kernel
theorem row4Checked : rowOK 14 (9/2) (1/6) 7 1 7 = true :=
  assemble cap4 wnd4_1 (by decide +kernel)

end Shortcut.W8LOW.P8
