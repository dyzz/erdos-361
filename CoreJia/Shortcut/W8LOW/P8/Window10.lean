module
public import Shortcut.W8LOW.P8.Parts
public import Shortcut.W8LOW.P8.Part10At1
public import Shortcut.W8LOW.P8.Part10At21
public import Shortcut.W8LOW.P8.Part10At31

@[expose] public section

-- Shortcut.W8LOW.P8.Part10At11
section
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd10_11 : partOK 25 (72/10) (1/10) 11 (List.range' 11 10) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd10_81 : partOK 25 (72/10) (1/10) 11 (List.range' 81 6) = true := by decide +kernel
end Shortcut.W8LOW.P8
end
end

-- Shortcut.W8LOW.P8.Window10
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap10 : capOK 25 (72/10) (1/10) 11 1 = true := by decide +kernel
theorem row10Checked : rowOK 25 (72/10) (1/10) 11 1 7 = true :=
  assemble cap10 (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts wnd10_1 wnd10_11) wnd10_21) wnd10_31) wnd10_41) wnd10_51) wnd10_61) wnd10_71) wnd10_81) (by decide +kernel)

end Shortcut.W8LOW.P8
end
