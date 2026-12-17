module
public import Shortcut.W8LOW.P8.Parts
public import Shortcut.W8LOW.P8.Part7At1
public import Shortcut.W8LOW.P8.Part7At12
public import Shortcut.W8LOW.P8.Part7At10

@[expose] public section

-- Shortcut.W8LOW.P8.Part7At9
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
theorem wnd7_9 : partOK 24 (30/7) (1/7) 17 (List.range' 9 1) = true := by decide +kernel
end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Window7
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap7 : capOK 24 (30/7) (1/7) 17 1 = true := by decide +kernel
theorem row7Checked : rowOK 24 (30/7) (1/7) 17 1 7 = true :=
  assemble cap7 (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts (joinParts wnd7_1 wnd7_5) wnd7_9) wnd7_10) wnd7_11) wnd7_12) wnd7_13) wnd7_15) wnd7_17) (by decide +kernel)

end Shortcut.W8LOW.P8
end
