module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd1_21 : partOK 22 (7/2) (14/79) 11 (List.range' 21 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd1_31 : partOK 22 (7/2) (14/79) 11 (List.range' 31 9) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
