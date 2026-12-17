module
public import Shortcut.W8LOW.P8.Parts
public import Shortcut.W8LOW.P8.Part6At1

@[expose] public section

-- Shortcut.W8LOW.P8.Part6At13
section
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd6_13 : partOK 24 (175/41) (6/41) 13 (List.range' 13 5) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd6_5 : partOK 24 (175/41) (6/41) 13 (List.range' 5 4) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
end

-- Shortcut.W8LOW.P8.Window6
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap6 : capOK 24 (175/41) (6/41) 13 1 = true := by decide +kernel
theorem row6Checked : rowOK 24 (175/41) (6/41) 13 1 7 = true :=
  assemble cap6 (joinParts (joinParts (joinParts wnd6_1 wnd6_5) wnd6_9) wnd6_13) (by decide +kernel)

end Shortcut.W8LOW.P8
end
