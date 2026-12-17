module
public import Shortcut.W8LOW.P8.Parts

@[expose] public section

section
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_10 : partOK 24 (30/7) (1/7) 17 (List.range' 10 1) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_17 : partOK 24 (30/7) (1/7) 17 (List.range' 17 5) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_15 : partOK 24 (30/7) (1/7) 17 (List.range' 15 2) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
