module
public import Shortcut.W8LOW.P8.Parts
public import Shortcut.W8LOW.P8.Part1At1
public import Shortcut.W8LOW.P8.Part1At21
public import Shortcut.W8LOW.P8.Window2
public import Shortcut.W8LOW.P8.Window3
public import Shortcut.W8LOW.P8.Window4
public import Shortcut.W8LOW.P8.Window5
public import Shortcut.W8LOW.P8.Window6
public import Shortcut.W8LOW.P8.Window7
public import Shortcut.W8LOW.P8.Window8
public import Shortcut.W8LOW.P8.Window9
public import Shortcut.W8LOW.P8.Window10

@[expose] public section

-- Shortcut.W8LOW.P8.Window1
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap1 : capOK 22 (7/2) (14/79) 11 1 = true := by decide +kernel
theorem row1Checked : rowOK 22 (7/2) (14/79) 11 1 7 = true :=
  assemble cap1 (joinParts (joinParts (joinParts wnd1_1 wnd1_11) wnd1_21) wnd1_31) (by decide +kernel)

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Window11
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap11 : capOK 16 (1628/511) (104/511) 7 2 = true := by decide +kernel
private theorem wnd11_2 : partOK 16 (1628/511) (104/511) 7 (List.range' 2 10) = true := by decide +kernel
private theorem wnd11_12 : partOK 16 (1628/511) (104/511) 7 (List.range' 12 2) = true := by decide +kernel
theorem extraRowOK_ok : rowOK 16 (1628/511) (104/511) 7 2 7 = true :=
  assemble cap11 (joinParts wnd11_2 wnd11_12) (by decide +kernel)

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Window0
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.P8
private theorem cap0 : capOK 22 (252/73) (27/146) 11 1 = true := by decide +kernel
private theorem wnd0_1 : partOK 22 (252/73) (27/146) 11 (List.range' 1 10) = true := by decide +kernel
private theorem wnd0_11 : partOK 22 (252/73) (27/146) 11 (List.range' 11 10) = true := by decide +kernel
theorem row0Checked : rowOK 22 (252/73) (27/146) 11 1 7 = true :=
  assemble cap0 (joinParts wnd0_1 wnd0_11) (by decide +kernel)

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.CheckRow
section
namespace Shortcut.W8LOW.P8

def allRowsOK : Bool := rows.all fun r => rowOK r.1 r.2.1 r.2.2.1 r.2.2.2 1 7

theorem allRowsOK_ok : allRowsOK = true := by
  simp only [allRowsOK, rows, List.all_cons, List.all_nil, Bool.and_self,
    row0Checked, row1Checked, row2Checked, row3Checked, row4Checked, row5Checked, row6Checked, row7Checked, row8Checked, row9Checked, row10Checked]

end Shortcut.W8LOW.P8
end
