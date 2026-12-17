module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd9_1 : partOK 25 (56/9) (1/9) 11 (List.range' 1 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd9_41 : partOK 25 (56/9) (1/9) 11 (List.range' 41 2) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd9_31 : partOK 25 (56/9) (1/9) 11 (List.range' 31 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
