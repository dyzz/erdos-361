module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap8 : capOK 24 (42/8) (1/8) 11 1 = true := by decide +kernel
private theorem wnd8_1 : partOK 24 (42/8) (1/8) 11 (List.range' 1 10) = true := by decide +kernel
private theorem wnd8_11 : partOK 24 (42/8) (1/8) 11 (List.range' 11 10) = true := by decide +kernel
private theorem wnd8_21 : partOK 24 (42/8) (1/8) 11 (List.range' 21 2) = true := by decide +kernel
theorem row8Checked : rowOK 24 (42/8) (1/8) 11 1 7 = true :=
  assemble cap8 (joinParts (joinParts wnd8_1 wnd8_11) wnd8_21) (by decide +kernel)

end Shortcut.W8LOW.P8
