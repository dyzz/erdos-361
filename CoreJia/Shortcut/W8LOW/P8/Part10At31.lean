module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd10_31 : partOK 25 (72/10) (1/10) 11 (List.range' 31 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd10_41 : partOK 25 (72/10) (1/10) 11 (List.range' 41 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
