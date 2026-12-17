module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap5 : capOK 24 (17/4) (3/20) 11 1 = true := by decide +kernel
private theorem wnd5_1 : partOK 24 (17/4) (3/20) 11 (List.range' 1 10) = true := by decide +kernel
private theorem wnd5_11 : partOK 24 (17/4) (3/20) 11 (List.range' 11 5) = true := by decide +kernel
theorem row5Checked : rowOK 24 (17/4) (3/20) 11 1 7 = true :=
  assemble cap5 (joinParts wnd5_1 wnd5_11) (by decide +kernel)

end Shortcut.W8LOW.P8
