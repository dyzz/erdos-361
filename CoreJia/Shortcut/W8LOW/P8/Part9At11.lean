module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd9_11 : partOK 25 (56/9) (1/9) 11 (List.range' 11 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd9_21 : partOK 25 (56/9) (1/9) 11 (List.range' 21 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
