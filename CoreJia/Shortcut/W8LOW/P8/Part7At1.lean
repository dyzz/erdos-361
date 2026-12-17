module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_1 : partOK 24 (30/7) (1/7) 17 (List.range' 1 4) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_11 : partOK 24 (30/7) (1/7) 17 (List.range' 11 1) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_13 : partOK 24 (30/7) (1/7) 17 (List.range' 13 2) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
