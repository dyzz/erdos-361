module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap2 : capOK 14 (252/73) (4/21) 7 1 = true := by decide +kernel
private theorem wnd2_1 : partOK 14 (252/73) (4/21) 7 (List.range' 1 10) = true := by decide +kernel
private theorem wnd2_11 : partOK 14 (252/73) (4/21) 7 (List.range' 11 10) = true := by decide +kernel
theorem row2Checked : rowOK 14 (252/73) (4/21) 7 1 7 = true :=
  assemble cap2 (joinParts wnd2_1 wnd2_11) (by decide +kernel)

end Shortcut.W8LOW.P8
