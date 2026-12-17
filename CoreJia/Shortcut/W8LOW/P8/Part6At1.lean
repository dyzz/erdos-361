module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd6_1 : partOK 24 (175/41) (6/41) 13 (List.range' 1 4) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd6_9 : partOK 24 (175/41) (6/41) 13 (List.range' 9 4) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
