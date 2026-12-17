module
public import Shortcut.W8T.R8General.Three.Uniform
public import Shortcut.W8T.R8General.Three.N16C8B0
public import Shortcut.W8T.R8General.Three.N16C8B1
public import Shortcut.W8T.R8General.Three.N16C8B2
public import Shortcut.W8T.R8General.Three.N16C8B5
public import Shortcut.W8T.R8General.Three.N16C8B11
public import Shortcut.W8T.R8General.Three.N16C8B8

@[expose] public section

-- Shortcut.W8T.R8General.Three.N16C8B12
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB.Three

end Shortcut.W8T.R8General.LB.Three
end

-- Shortcut.W8T.R8General.Three.N16C8
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB.Three
def repsN16C8 : List (List ℕ × ℕ) := [([1, 10], 10), ([1, 10], 1), ([0, 1, 10], 0), ([0, 1, 10], 10), ([0, 1, 10], 1), ([2, 10], 2), ([0, 2, 10], 0), ([0, 2, 10], 2), ([1, 2, 10], 10), ([1, 2, 10], 1), ([1, 2, 10], 2), ([0, 1, 2, 10], 0), ([0, 1, 2, 10], 10), ([0, 1, 2, 10], 1), ([0, 1, 2, 10], 2), ([1, 3, 10], 10), ([1, 3, 10], 1), ([1, 3, 10], 3), ([0, 1, 3, 10], 0), ([0, 1, 3, 10], 10), ([0, 1, 3, 10], 1), ([0, 1, 3, 10], 3), ([1, 3], 1), ([1, 3], 3), ([0, 1, 3], 0), ([0, 1, 3], 1), ([0, 1, 3], 3), ([1, 9, 10], 10), ([1, 9, 10], 1), ([0, 1, 9, 10], 0), ([0, 1, 9, 10], 10), ([0, 1, 9, 10], 1), ([1, 2, 9, 10], 10), ([1, 2, 9, 10], 1), ([1, 2, 9, 10], 2), ([0, 1, 2, 9, 10], 0), ([0, 1, 2, 9, 10], 10), ([0, 1, 2, 9, 10], 1), ([0, 1, 2, 9, 10], 2), ([1, 3, 9, 10], 10), ([1, 3, 9, 10], 1), ([1, 3, 9, 10], 3), ([1, 3, 9, 10], 9), ([0, 1, 3, 9, 10], 0), ([0, 1, 3, 9, 10], 10), ([0, 1, 3, 9, 10], 1), ([0, 1, 3, 9, 10], 3), ([0, 1, 3, 9, 10], 9), ([1, 14], 14), ([1, 14], 1), ([0, 1, 14], 0), ([0, 1, 14], 14), ([0, 1, 14], 1), ([2, 14], 2), ([0, 2, 14], 0), ([0, 2, 14], 2), ([1, 2, 14], 14), ([1, 2, 14], 1), ([1, 2, 14], 2), ([0, 1, 2, 14], 0), ([0, 1, 2, 14], 14), ([0, 1, 2, 14], 1), ([0, 1, 2, 14], 2), ([1, 3, 14], 14), ([1, 3, 14], 1), ([1, 3, 14], 3), ([0, 1, 3, 14], 0), ([0, 1, 3, 14], 14), ([0, 1, 3, 14], 1), ([0, 1, 3, 14], 3), ([0], 0), ([1, 3, 9, 11], 11), ([0, 1, 3, 9, 11], 0), ([0, 1, 3, 9, 11], 1), ([1], 1), ([1, 15], 1), ([0, 1, 15], 0), ([0, 1, 15], 1), ([1, 2, 15], 15), ([1, 2, 15], 1), ([1, 2, 15], 2), ([0, 1, 2, 15], 0), ([0, 1, 2, 15], 15), ([0, 1, 2, 15], 1), ([0, 1, 2, 15], 2), ([1, 3, 15], 15), ([1, 3, 15], 1), ([1, 3, 15], 3), ([0, 1, 3, 15], 0), ([0, 1, 3, 15], 15), ([0, 1, 3, 15], 1), ([0, 1, 3, 15], 3), ([1, 5], 1), ([1, 5], 5), ([0, 1, 5], 0), ([0, 1, 5], 1), ([0, 1, 5], 5), ([0, 1], 0), ([0, 1], 1), ([1, 2, 13, 15], 13), ([1, 2, 13, 15], 15), ([1, 2, 13, 15], 1), ([1, 2, 13, 15], 2), ([0, 1, 2, 13, 15], 0), ([0, 1, 2, 13, 15], 13), ([0, 1, 2, 13, 15], 15), ([0, 1, 2, 13, 15], 1), ([0, 1, 2, 13, 15], 2), ([1, 3, 13, 15], 1), ([1, 3, 13, 15], 3), ([0, 1, 3, 13, 15], 0), ([0, 1, 3, 13, 15], 1), ([0, 1, 3, 13, 15], 3), ([1, 2, 14, 15], 1), ([1, 2, 14, 15], 2), ([0, 1, 2, 14, 15], 0), ([0, 1, 2, 14, 15], 1), ([0, 1, 2, 14, 15], 2), ([2], 2), ([1, 9], 1), ([0, 1, 9], 0), ([0, 1, 9], 1), ([1, 2, 9], 1), ([1, 2, 9], 2), ([0, 1, 2, 9], 0), ([0, 1, 2, 9], 1), ([0, 1, 2, 9], 2), ([1, 3, 9], 1), ([1, 3, 9], 3), ([1, 3, 9], 9), ([0, 1, 3, 9], 0), ([0, 1, 3, 9], 1), ([0, 1, 3, 9], 3), ([0, 1, 3, 9], 9), ([1, 5, 9], 1), ([1, 5, 9], 5), ([1, 5, 9], 9), ([0, 1, 5, 9], 0), ([0, 1, 5, 9], 1), ([0, 1, 5, 9], 5), ([0, 1, 5, 9], 9), ([0, 2], 0), ([0, 2], 2), ([1, 2], 1), ([1, 2], 2), ([0, 1, 2], 0), ([0, 1, 2], 1), ([0, 1, 2], 2), ([1, 2, 13], 13), ([1, 2, 13], 1), ([1, 2, 13], 2), ([0, 1, 2, 13], 0), ([0, 1, 2, 13], 13), ([0, 1, 2, 13], 1), ([0, 1, 2, 13], 2), ([1, 3, 13], 13), ([1, 3, 13], 1), ([1, 3, 13], 3), ([0, 1, 3, 13], 0), ([0, 1, 3, 13], 13), ([0, 1, 3, 13], 1), ([0, 1, 3, 13], 3), ([1, 3, 9, 13], 13), ([1, 3, 9, 13], 1), ([1, 3, 9, 13], 3), ([1, 3, 9, 13], 9), ([0, 1, 3, 9, 13], 0), ([0, 1, 3, 9, 13], 13), ([0, 1, 3, 9, 13], 1), ([0, 1, 3, 9, 13], 3), ([0, 1, 3, 9, 13], 9), ([1, 5, 9, 13], 1), ([0, 1, 5, 9, 13], 0), ([0, 1, 5, 9, 13], 1)]
theorem rootN16C8Z1026A10 : Ticket 16 8 ([1, 10],10) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf4 (.left 2 okN16C8Leaf5 okN16C8Leaf6))
theorem rootN16C8Z1026A1 : Ticket 16 8 ([1, 10],1) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf4 (.left 2 okN16C8Leaf5 okN16C8Leaf6))
theorem rootN16C8Z1027A0 : Ticket 16 8 ([0, 1, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf7
theorem rootN16C8Z1027A10 : Ticket 16 8 ([0, 1, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf7
theorem rootN16C8Z1027A1 : Ticket 16 8 ([0, 1, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf7
theorem rootN16C8Z1028A2 : Ticket 16 8 ([2, 10],2) := by
  unfold Ticket
  exact (.left 0 (.left 1 okN16C8Leaf10 okN16C8Leaf11) (.left 1 (.left 3 okN16C8Leaf12 okN16C8Leaf13) (.left 3 okN16C8Leaf14 okN16C8Leaf15)))
theorem rootN16C8Z1029A0 : Ticket 16 8 ([0, 2, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf16
theorem rootN16C8Z1029A2 : Ticket 16 8 ([0, 2, 10],2) := by
  unfold Ticket
  exact okN16C8Leaf16
theorem rootN16C8Z1030A10 : Ticket 16 8 ([1, 2, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf19
theorem rootN16C8Z1030A1 : Ticket 16 8 ([1, 2, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf19
theorem rootN16C8Z1030A2 : Ticket 16 8 ([1, 2, 10],2) := by
  unfold Ticket
  exact okN16C8Leaf19
theorem rootN16C8Z1031A0 : Ticket 16 8 ([0, 1, 2, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf21
theorem rootN16C8Z1031A10 : Ticket 16 8 ([0, 1, 2, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf21
theorem rootN16C8Z1031A1 : Ticket 16 8 ([0, 1, 2, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf21
theorem rootN16C8Z1031A2 : Ticket 16 8 ([0, 1, 2, 10],2) := by
  unfold Ticket
  exact okN16C8Leaf21
theorem rootN16C8Z1034A10 : Ticket 16 8 ([1, 3, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf26
theorem rootN16C8Z1034A1 : Ticket 16 8 ([1, 3, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf26
theorem rootN16C8Z1034A3 : Ticket 16 8 ([1, 3, 10],3) := by
  unfold Ticket
  exact okN16C8Leaf26
theorem rootN16C8Z1035A0 : Ticket 16 8 ([0, 1, 3, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf28
theorem rootN16C8Z1035A10 : Ticket 16 8 ([0, 1, 3, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf28
theorem rootN16C8Z1035A1 : Ticket 16 8 ([0, 1, 3, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf28
theorem rootN16C8Z1035A3 : Ticket 16 8 ([0, 1, 3, 10],3) := by
  unfold Ticket
  exact okN16C8Leaf28
theorem rootN16C8Z10A1 : Ticket 16 8 ([1, 3],1) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf34 okN16C8Leaf35)
theorem rootN16C8Z10A3 : Ticket 16 8 ([1, 3],3) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf34 okN16C8Leaf35)
theorem rootN16C8Z11A0 : Ticket 16 8 ([0, 1, 3],0) := by
  unfold Ticket
  exact okN16C8Leaf36
theorem rootN16C8Z11A1 : Ticket 16 8 ([0, 1, 3],1) := by
  unfold Ticket
  exact okN16C8Leaf36
theorem rootN16C8Z11A3 : Ticket 16 8 ([0, 1, 3],3) := by
  unfold Ticket
  exact okN16C8Leaf36
theorem rootN16C8Z1538A10 : Ticket 16 8 ([1, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf40
theorem rootN16C8Z1538A1 : Ticket 16 8 ([1, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf40
theorem rootN16C8Z1539A0 : Ticket 16 8 ([0, 1, 9, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf41
theorem rootN16C8Z1539A10 : Ticket 16 8 ([0, 1, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf41
theorem rootN16C8Z1539A1 : Ticket 16 8 ([0, 1, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf41
theorem rootN16C8Z1542A10 : Ticket 16 8 ([1, 2, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf45
theorem rootN16C8Z1542A1 : Ticket 16 8 ([1, 2, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf45
theorem rootN16C8Z1542A2 : Ticket 16 8 ([1, 2, 9, 10],2) := by
  unfold Ticket
  exact okN16C8Leaf45
theorem rootN16C8Z1543A0 : Ticket 16 8 ([0, 1, 2, 9, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf47
theorem rootN16C8Z1543A10 : Ticket 16 8 ([0, 1, 2, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf47
theorem rootN16C8Z1543A1 : Ticket 16 8 ([0, 1, 2, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf47
theorem rootN16C8Z1543A2 : Ticket 16 8 ([0, 1, 2, 9, 10],2) := by
  unfold Ticket
  exact okN16C8Leaf47
theorem rootN16C8Z1546A10 : Ticket 16 8 ([1, 3, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf52
theorem rootN16C8Z1546A1 : Ticket 16 8 ([1, 3, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf52
theorem rootN16C8Z1546A3 : Ticket 16 8 ([1, 3, 9, 10],3) := by
  unfold Ticket
  exact okN16C8Leaf52
theorem rootN16C8Z1546A9 : Ticket 16 8 ([1, 3, 9, 10],9) := by
  unfold Ticket
  exact okN16C8Leaf52
theorem rootN16C8Z1547A0 : Ticket 16 8 ([0, 1, 3, 9, 10],0) := by
  unfold Ticket
  exact okN16C8Leaf55
theorem rootN16C8Z1547A10 : Ticket 16 8 ([0, 1, 3, 9, 10],10) := by
  unfold Ticket
  exact okN16C8Leaf55
theorem rootN16C8Z1547A1 : Ticket 16 8 ([0, 1, 3, 9, 10],1) := by
  unfold Ticket
  exact okN16C8Leaf55
theorem rootN16C8Z1547A3 : Ticket 16 8 ([0, 1, 3, 9, 10],3) := by
  unfold Ticket
  exact okN16C8Leaf55
theorem rootN16C8Z1547A9 : Ticket 16 8 ([0, 1, 3, 9, 10],9) := by
  unfold Ticket
  exact okN16C8Leaf55
theorem rootN16C8Z16386A14 : Ticket 16 8 ([1, 14],14) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf62 okN16C8Leaf63)
theorem rootN16C8Z16386A1 : Ticket 16 8 ([1, 14],1) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf62 okN16C8Leaf63)
theorem rootN16C8Z16387A0 : Ticket 16 8 ([0, 1, 14],0) := by
  unfold Ticket
  exact okN16C8Leaf64
theorem rootN16C8Z16387A14 : Ticket 16 8 ([0, 1, 14],14) := by
  unfold Ticket
  exact okN16C8Leaf64
theorem rootN16C8Z16387A1 : Ticket 16 8 ([0, 1, 14],1) := by
  unfold Ticket
  exact okN16C8Leaf64
theorem rootN16C8Z16388A2 : Ticket 16 8 ([2, 14],2) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf67 okN16C8Leaf68)
theorem rootN16C8Z16389A0 : Ticket 16 8 ([0, 2, 14],0) := by
  unfold Ticket
  exact okN16C8Leaf69
theorem rootN16C8Z16389A2 : Ticket 16 8 ([0, 2, 14],2) := by
  unfold Ticket
  exact okN16C8Leaf69
theorem rootN16C8Z16390A14 : Ticket 16 8 ([1, 2, 14],14) := by
  unfold Ticket
  exact okN16C8Leaf72
theorem rootN16C8Z16390A1 : Ticket 16 8 ([1, 2, 14],1) := by
  unfold Ticket
  exact okN16C8Leaf72
theorem rootN16C8Z16390A2 : Ticket 16 8 ([1, 2, 14],2) := by
  unfold Ticket
  exact okN16C8Leaf72
theorem rootN16C8Z16391A0 : Ticket 16 8 ([0, 1, 2, 14],0) := by
  unfold Ticket
  exact okN16C8Leaf74
theorem rootN16C8Z16391A14 : Ticket 16 8 ([0, 1, 2, 14],14) := by
  unfold Ticket
  exact okN16C8Leaf74
theorem rootN16C8Z16391A1 : Ticket 16 8 ([0, 1, 2, 14],1) := by
  unfold Ticket
  exact okN16C8Leaf74
theorem rootN16C8Z16391A2 : Ticket 16 8 ([0, 1, 2, 14],2) := by
  unfold Ticket
  exact okN16C8Leaf74
theorem rootN16C8Z16394A14 : Ticket 16 8 ([1, 3, 14],14) := by
  unfold Ticket
  exact okN16C8Leaf79
theorem rootN16C8Z16394A1 : Ticket 16 8 ([1, 3, 14],1) := by
  unfold Ticket
  exact okN16C8Leaf79
theorem rootN16C8Z16394A3 : Ticket 16 8 ([1, 3, 14],3) := by
  unfold Ticket
  exact okN16C8Leaf79
theorem rootN16C8Z16395A0 : Ticket 16 8 ([0, 1, 3, 14],0) := by
  unfold Ticket
  exact okN16C8Leaf81
theorem rootN16C8Z16395A14 : Ticket 16 8 ([0, 1, 3, 14],14) := by
  unfold Ticket
  exact okN16C8Leaf81
theorem rootN16C8Z16395A1 : Ticket 16 8 ([0, 1, 3, 14],1) := by
  unfold Ticket
  exact okN16C8Leaf81
theorem rootN16C8Z16395A3 : Ticket 16 8 ([0, 1, 3, 14],3) := by
  unfold Ticket
  exact okN16C8Leaf81
theorem rootN16C8Z1A0 : Ticket 16 8 ([0],0) := by
  unfold Ticket
  exact (.left 1 (.left 7 okN16C8S0B0 (.left 10 (.left 14 okN16C8S0B1 (.left 3 okN16C8S0B2 (.left 5 okN16C8S0B3 okN16C8S0B4))) (.left 14 (.left 4 okN16C8S0B5 (.left 13 okN16C8S0B6 okN16C8S0B7)) (.left 3 okN16C8S0B8 (.left 5 okN16C8S0B9 okN16C8S0B10))))) (.left 7 (.left 6 (.left 2 okN16C8S0B11 (.left 5 okN16C8S0B12 (.left 3 okN16C8S0B13 okN16C8S0B14))) (.left 2 (.left 12 okN16C8S0B15 (.left 11 okN16C8S0B16 okN16C8S0B17)) (.left 5 okN16C8S0B18 (.left 3 okN16C8S0B19 okN16C8S0B20)))) (.left 6 (.left 2 okN16C8S0B21 (.left 5 okN16C8S0B22 okN16C8S0B23)) (.left 2 (.left 11 okN16C8S0B24 (.left 13 okN16C8S0B25 okN16C8S0B26)) (.left 5 okN16C8S0B27 okN16C8S0B28)))))
theorem rootN16C8Z2570A11 : Ticket 16 8 ([1, 3, 9, 11],11) := by
  unfold Ticket
  exact okN16C8Leaf172
theorem rootN16C8Z2571A0 : Ticket 16 8 ([0, 1, 3, 9, 11],0) := by
  unfold Ticket
  exact okN16C8Leaf173
theorem rootN16C8Z2571A1 : Ticket 16 8 ([0, 1, 3, 9, 11],1) := by
  unfold Ticket
  exact okN16C8Leaf173
theorem rootN16C8Z2A1 : Ticket 16 8 ([1],1) := by
  unfold Ticket
  exact (.left 5 (.left 0 okN16C8S1B29 (.left 2 okN16C8S1B30 (.left 4 (.left 3 okN16C8S1B31 okN16C8S1B32) (.left 7 okN16C8S1B33 okN16C8S1B34)))) (.left 0 okN16C8S1B35 (.left 2 okN16C8S1B36 okN16C8S1B37)))
theorem rootN16C8Z32770A1 : Ticket 16 8 ([1, 15],1) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf251 (.left 2 okN16C8Leaf252 okN16C8Leaf253))
theorem rootN16C8Z32771A0 : Ticket 16 8 ([0, 1, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf254
theorem rootN16C8Z32771A1 : Ticket 16 8 ([0, 1, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf254
theorem rootN16C8Z32774A15 : Ticket 16 8 ([1, 2, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf257
theorem rootN16C8Z32774A1 : Ticket 16 8 ([1, 2, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf257
theorem rootN16C8Z32774A2 : Ticket 16 8 ([1, 2, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf257
theorem rootN16C8Z32775A0 : Ticket 16 8 ([0, 1, 2, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf259
theorem rootN16C8Z32775A15 : Ticket 16 8 ([0, 1, 2, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf259
theorem rootN16C8Z32775A1 : Ticket 16 8 ([0, 1, 2, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf259
theorem rootN16C8Z32775A2 : Ticket 16 8 ([0, 1, 2, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf259
theorem rootN16C8Z32778A15 : Ticket 16 8 ([1, 3, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf264
theorem rootN16C8Z32778A1 : Ticket 16 8 ([1, 3, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf264
theorem rootN16C8Z32778A3 : Ticket 16 8 ([1, 3, 15],3) := by
  unfold Ticket
  exact okN16C8Leaf264
theorem rootN16C8Z32779A0 : Ticket 16 8 ([0, 1, 3, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf266
theorem rootN16C8Z32779A15 : Ticket 16 8 ([0, 1, 3, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf266
theorem rootN16C8Z32779A1 : Ticket 16 8 ([0, 1, 3, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf266
theorem rootN16C8Z32779A3 : Ticket 16 8 ([0, 1, 3, 15],3) := by
  unfold Ticket
  exact okN16C8Leaf266
theorem rootN16C8Z34A1 : Ticket 16 8 ([1, 5],1) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf273 (.left 3 okN16C8Leaf274 okN16C8Leaf275))
theorem rootN16C8Z34A5 : Ticket 16 8 ([1, 5],5) := by
  unfold Ticket
  exact (.left 0 okN16C8Leaf273 (.left 3 okN16C8Leaf274 okN16C8Leaf275))
theorem rootN16C8Z35A0 : Ticket 16 8 ([0, 1, 5],0) := by
  unfold Ticket
  exact okN16C8Leaf276
theorem rootN16C8Z35A1 : Ticket 16 8 ([0, 1, 5],1) := by
  unfold Ticket
  exact okN16C8Leaf276
theorem rootN16C8Z35A5 : Ticket 16 8 ([0, 1, 5],5) := by
  unfold Ticket
  exact okN16C8Leaf276
theorem rootN16C8Z3A0 : Ticket 16 8 ([0, 1],0) := by
  unfold Ticket
  exact (.left 3 (.left 9 okN16C8Leaf279 okN16C8Leaf280) (.left 4 okN16C8Leaf281 okN16C8Leaf282))
theorem rootN16C8Z3A1 : Ticket 16 8 ([0, 1],1) := by
  unfold Ticket
  exact (.left 3 (.left 9 okN16C8Leaf279 okN16C8Leaf280) (.left 4 okN16C8Leaf281 okN16C8Leaf282))
theorem rootN16C8Z40966A13 : Ticket 16 8 ([1, 2, 13, 15],13) := by
  unfold Ticket
  exact okN16C8Leaf289
theorem rootN16C8Z40966A15 : Ticket 16 8 ([1, 2, 13, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf289
theorem rootN16C8Z40966A1 : Ticket 16 8 ([1, 2, 13, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf289
theorem rootN16C8Z40966A2 : Ticket 16 8 ([1, 2, 13, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf289
theorem rootN16C8Z40967A0 : Ticket 16 8 ([0, 1, 2, 13, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf291
theorem rootN16C8Z40967A13 : Ticket 16 8 ([0, 1, 2, 13, 15],13) := by
  unfold Ticket
  exact okN16C8Leaf291
theorem rootN16C8Z40967A15 : Ticket 16 8 ([0, 1, 2, 13, 15],15) := by
  unfold Ticket
  exact okN16C8Leaf291
theorem rootN16C8Z40967A1 : Ticket 16 8 ([0, 1, 2, 13, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf291
theorem rootN16C8Z40967A2 : Ticket 16 8 ([0, 1, 2, 13, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf291
theorem rootN16C8Z40970A1 : Ticket 16 8 ([1, 3, 13, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf296
theorem rootN16C8Z40970A3 : Ticket 16 8 ([1, 3, 13, 15],3) := by
  unfold Ticket
  exact okN16C8Leaf296
theorem rootN16C8Z40971A0 : Ticket 16 8 ([0, 1, 3, 13, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf298
theorem rootN16C8Z40971A1 : Ticket 16 8 ([0, 1, 3, 13, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf298
theorem rootN16C8Z40971A3 : Ticket 16 8 ([0, 1, 3, 13, 15],3) := by
  unfold Ticket
  exact okN16C8Leaf298
theorem rootN16C8Z49158A1 : Ticket 16 8 ([1, 2, 14, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf301
theorem rootN16C8Z49158A2 : Ticket 16 8 ([1, 2, 14, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf301
theorem rootN16C8Z49159A0 : Ticket 16 8 ([0, 1, 2, 14, 15],0) := by
  unfold Ticket
  exact okN16C8Leaf303
theorem rootN16C8Z49159A1 : Ticket 16 8 ([0, 1, 2, 14, 15],1) := by
  unfold Ticket
  exact okN16C8Leaf303
theorem rootN16C8Z49159A2 : Ticket 16 8 ([0, 1, 2, 14, 15],2) := by
  unfold Ticket
  exact okN16C8Leaf303
theorem rootN16C8Z4A2 : Ticket 16 8 ([2],2) := by
  unfold Ticket
  exact (.left 0 okN16C8S2B38 (.left 1 okN16C8S2B39 (.left 3 okN16C8S2B40 okN16C8S2B41)))
theorem rootN16C8Z514A1 : Ticket 16 8 ([1, 9],1) := by
  unfold Ticket
  exact (.left 0 (.left 2 (.left 3 okN16C8Leaf368 okN16C8Leaf369) (.left 3 okN16C8Leaf370 okN16C8Leaf371)) (.left 2 (.left 3 (.left 7 okN16C8Leaf372 okN16C8Leaf373) (.left 4 okN16C8Leaf374 okN16C8Leaf375)) (.left 3 (.left 5 okN16C8Leaf376 okN16C8Leaf377) (.left 4 okN16C8Leaf378 okN16C8Leaf379))))
theorem rootN16C8Z515A0 : Ticket 16 8 ([0, 1, 9],0) := by
  unfold Ticket
  exact okN16C8Leaf380
theorem rootN16C8Z515A1 : Ticket 16 8 ([0, 1, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf380
theorem rootN16C8Z518A1 : Ticket 16 8 ([1, 2, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf382
theorem rootN16C8Z518A2 : Ticket 16 8 ([1, 2, 9],2) := by
  unfold Ticket
  exact okN16C8Leaf382
theorem rootN16C8Z519A0 : Ticket 16 8 ([0, 1, 2, 9],0) := by
  unfold Ticket
  exact okN16C8Leaf384
theorem rootN16C8Z519A1 : Ticket 16 8 ([0, 1, 2, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf384
theorem rootN16C8Z519A2 : Ticket 16 8 ([0, 1, 2, 9],2) := by
  unfold Ticket
  exact okN16C8Leaf384
theorem rootN16C8Z522A1 : Ticket 16 8 ([1, 3, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf387
theorem rootN16C8Z522A3 : Ticket 16 8 ([1, 3, 9],3) := by
  unfold Ticket
  exact okN16C8Leaf387
theorem rootN16C8Z522A9 : Ticket 16 8 ([1, 3, 9],9) := by
  unfold Ticket
  exact okN16C8Leaf387
theorem rootN16C8Z523A0 : Ticket 16 8 ([0, 1, 3, 9],0) := by
  unfold Ticket
  exact okN16C8Leaf390
theorem rootN16C8Z523A1 : Ticket 16 8 ([0, 1, 3, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf390
theorem rootN16C8Z523A3 : Ticket 16 8 ([0, 1, 3, 9],3) := by
  unfold Ticket
  exact okN16C8Leaf390
theorem rootN16C8Z523A9 : Ticket 16 8 ([0, 1, 3, 9],9) := by
  unfold Ticket
  exact okN16C8Leaf390
theorem rootN16C8Z546A1 : Ticket 16 8 ([1, 5, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf394
theorem rootN16C8Z546A5 : Ticket 16 8 ([1, 5, 9],5) := by
  unfold Ticket
  exact okN16C8Leaf394
theorem rootN16C8Z546A9 : Ticket 16 8 ([1, 5, 9],9) := by
  unfold Ticket
  exact okN16C8Leaf394
theorem rootN16C8Z547A0 : Ticket 16 8 ([0, 1, 5, 9],0) := by
  unfold Ticket
  exact okN16C8Leaf397
theorem rootN16C8Z547A1 : Ticket 16 8 ([0, 1, 5, 9],1) := by
  unfold Ticket
  exact okN16C8Leaf397
theorem rootN16C8Z547A5 : Ticket 16 8 ([0, 1, 5, 9],5) := by
  unfold Ticket
  exact okN16C8Leaf397
theorem rootN16C8Z547A9 : Ticket 16 8 ([0, 1, 5, 9],9) := by
  unfold Ticket
  exact okN16C8Leaf397
theorem rootN16C8Z5A0 : Ticket 16 8 ([0, 2],0) := by
  unfold Ticket
  exact (.left 1 okN16C8Leaf401 okN16C8Leaf402)
theorem rootN16C8Z5A2 : Ticket 16 8 ([0, 2],2) := by
  unfold Ticket
  exact (.left 1 okN16C8Leaf401 okN16C8Leaf402)
theorem rootN16C8Z6A1 : Ticket 16 8 ([1, 2],1) := by
  unfold Ticket
  exact (.left 7 okN16C8Leaf405 okN16C8Leaf406)
theorem rootN16C8Z6A2 : Ticket 16 8 ([1, 2],2) := by
  unfold Ticket
  exact (.left 7 okN16C8Leaf405 okN16C8Leaf406)
theorem rootN16C8Z7A0 : Ticket 16 8 ([0, 1, 2],0) := by
  unfold Ticket
  exact okN16C8Leaf409
theorem rootN16C8Z7A1 : Ticket 16 8 ([0, 1, 2],1) := by
  unfold Ticket
  exact okN16C8Leaf409
theorem rootN16C8Z7A2 : Ticket 16 8 ([0, 1, 2],2) := by
  unfold Ticket
  exact okN16C8Leaf409
theorem rootN16C8Z8198A13 : Ticket 16 8 ([1, 2, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf413
theorem rootN16C8Z8198A1 : Ticket 16 8 ([1, 2, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf413
theorem rootN16C8Z8198A2 : Ticket 16 8 ([1, 2, 13],2) := by
  unfold Ticket
  exact okN16C8Leaf413
theorem rootN16C8Z8199A0 : Ticket 16 8 ([0, 1, 2, 13],0) := by
  unfold Ticket
  exact okN16C8Leaf415
theorem rootN16C8Z8199A13 : Ticket 16 8 ([0, 1, 2, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf415
theorem rootN16C8Z8199A1 : Ticket 16 8 ([0, 1, 2, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf415
theorem rootN16C8Z8199A2 : Ticket 16 8 ([0, 1, 2, 13],2) := by
  unfold Ticket
  exact okN16C8Leaf415
theorem rootN16C8Z8202A13 : Ticket 16 8 ([1, 3, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf420
theorem rootN16C8Z8202A1 : Ticket 16 8 ([1, 3, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf420
theorem rootN16C8Z8202A3 : Ticket 16 8 ([1, 3, 13],3) := by
  unfold Ticket
  exact okN16C8Leaf420
theorem rootN16C8Z8203A0 : Ticket 16 8 ([0, 1, 3, 13],0) := by
  unfold Ticket
  exact okN16C8Leaf422
theorem rootN16C8Z8203A13 : Ticket 16 8 ([0, 1, 3, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf422
theorem rootN16C8Z8203A1 : Ticket 16 8 ([0, 1, 3, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf422
theorem rootN16C8Z8203A3 : Ticket 16 8 ([0, 1, 3, 13],3) := by
  unfold Ticket
  exact okN16C8Leaf422
theorem rootN16C8Z8714A13 : Ticket 16 8 ([1, 3, 9, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf427
theorem rootN16C8Z8714A1 : Ticket 16 8 ([1, 3, 9, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf427
theorem rootN16C8Z8714A3 : Ticket 16 8 ([1, 3, 9, 13],3) := by
  unfold Ticket
  exact okN16C8Leaf427
theorem rootN16C8Z8714A9 : Ticket 16 8 ([1, 3, 9, 13],9) := by
  unfold Ticket
  exact okN16C8Leaf427
theorem rootN16C8Z8715A0 : Ticket 16 8 ([0, 1, 3, 9, 13],0) := by
  unfold Ticket
  exact okN16C8Leaf430
theorem rootN16C8Z8715A13 : Ticket 16 8 ([0, 1, 3, 9, 13],13) := by
  unfold Ticket
  exact okN16C8Leaf430
theorem rootN16C8Z8715A1 : Ticket 16 8 ([0, 1, 3, 9, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf430
theorem rootN16C8Z8715A3 : Ticket 16 8 ([0, 1, 3, 9, 13],3) := by
  unfold Ticket
  exact okN16C8Leaf430
theorem rootN16C8Z8715A9 : Ticket 16 8 ([0, 1, 3, 9, 13],9) := by
  unfold Ticket
  exact okN16C8Leaf430
theorem rootN16C8Z8738A1 : Ticket 16 8 ([1, 5, 9, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf435
theorem rootN16C8Z8739A0 : Ticket 16 8 ([0, 1, 5, 9, 13],0) := by
  unfold Ticket
  exact okN16C8Leaf436
theorem rootN16C8Z8739A1 : Ticket 16 8 ([0, 1, 5, 9, 13],1) := by
  unfold Ticket
  exact okN16C8Leaf436
theorem allN16C8 : ∀ p ∈ repsN16C8, Ticket 16 8 p := by
  unfold repsN16C8
  refine nextTicket rootN16C8Z1026A10 ?_
  refine nextTicket rootN16C8Z1026A1 ?_
  refine nextTicket rootN16C8Z1027A0 ?_
  refine nextTicket rootN16C8Z1027A10 ?_
  refine nextTicket rootN16C8Z1027A1 ?_
  refine nextTicket rootN16C8Z1028A2 ?_
  refine nextTicket rootN16C8Z1029A0 ?_
  refine nextTicket rootN16C8Z1029A2 ?_
  refine nextTicket rootN16C8Z1030A10 ?_
  refine nextTicket rootN16C8Z1030A1 ?_
  refine nextTicket rootN16C8Z1030A2 ?_
  refine nextTicket rootN16C8Z1031A0 ?_
  refine nextTicket rootN16C8Z1031A10 ?_
  refine nextTicket rootN16C8Z1031A1 ?_
  refine nextTicket rootN16C8Z1031A2 ?_
  refine nextTicket rootN16C8Z1034A10 ?_
  refine nextTicket rootN16C8Z1034A1 ?_
  refine nextTicket rootN16C8Z1034A3 ?_
  refine nextTicket rootN16C8Z1035A0 ?_
  refine nextTicket rootN16C8Z1035A10 ?_
  refine nextTicket rootN16C8Z1035A1 ?_
  refine nextTicket rootN16C8Z1035A3 ?_
  refine nextTicket rootN16C8Z10A1 ?_
  refine nextTicket rootN16C8Z10A3 ?_
  refine nextTicket rootN16C8Z11A0 ?_
  refine nextTicket rootN16C8Z11A1 ?_
  refine nextTicket rootN16C8Z11A3 ?_
  refine nextTicket rootN16C8Z1538A10 ?_
  refine nextTicket rootN16C8Z1538A1 ?_
  refine nextTicket rootN16C8Z1539A0 ?_
  refine nextTicket rootN16C8Z1539A10 ?_
  refine nextTicket rootN16C8Z1539A1 ?_
  refine nextTicket rootN16C8Z1542A10 ?_
  refine nextTicket rootN16C8Z1542A1 ?_
  refine nextTicket rootN16C8Z1542A2 ?_
  refine nextTicket rootN16C8Z1543A0 ?_
  refine nextTicket rootN16C8Z1543A10 ?_
  refine nextTicket rootN16C8Z1543A1 ?_
  refine nextTicket rootN16C8Z1543A2 ?_
  refine nextTicket rootN16C8Z1546A10 ?_
  refine nextTicket rootN16C8Z1546A1 ?_
  refine nextTicket rootN16C8Z1546A3 ?_
  refine nextTicket rootN16C8Z1546A9 ?_
  refine nextTicket rootN16C8Z1547A0 ?_
  refine nextTicket rootN16C8Z1547A10 ?_
  refine nextTicket rootN16C8Z1547A1 ?_
  refine nextTicket rootN16C8Z1547A3 ?_
  refine nextTicket rootN16C8Z1547A9 ?_
  refine nextTicket rootN16C8Z16386A14 ?_
  refine nextTicket rootN16C8Z16386A1 ?_
  refine nextTicket rootN16C8Z16387A0 ?_
  refine nextTicket rootN16C8Z16387A14 ?_
  refine nextTicket rootN16C8Z16387A1 ?_
  refine nextTicket rootN16C8Z16388A2 ?_
  refine nextTicket rootN16C8Z16389A0 ?_
  refine nextTicket rootN16C8Z16389A2 ?_
  refine nextTicket rootN16C8Z16390A14 ?_
  refine nextTicket rootN16C8Z16390A1 ?_
  refine nextTicket rootN16C8Z16390A2 ?_
  refine nextTicket rootN16C8Z16391A0 ?_
  refine nextTicket rootN16C8Z16391A14 ?_
  refine nextTicket rootN16C8Z16391A1 ?_
  refine nextTicket rootN16C8Z16391A2 ?_
  refine nextTicket rootN16C8Z16394A14 ?_
  refine nextTicket rootN16C8Z16394A1 ?_
  refine nextTicket rootN16C8Z16394A3 ?_
  refine nextTicket rootN16C8Z16395A0 ?_
  refine nextTicket rootN16C8Z16395A14 ?_
  refine nextTicket rootN16C8Z16395A1 ?_
  refine nextTicket rootN16C8Z16395A3 ?_
  refine nextTicket rootN16C8Z1A0 ?_
  refine nextTicket rootN16C8Z2570A11 ?_
  refine nextTicket rootN16C8Z2571A0 ?_
  refine nextTicket rootN16C8Z2571A1 ?_
  refine nextTicket rootN16C8Z2A1 ?_
  refine nextTicket rootN16C8Z32770A1 ?_
  refine nextTicket rootN16C8Z32771A0 ?_
  refine nextTicket rootN16C8Z32771A1 ?_
  refine nextTicket rootN16C8Z32774A15 ?_
  refine nextTicket rootN16C8Z32774A1 ?_
  refine nextTicket rootN16C8Z32774A2 ?_
  refine nextTicket rootN16C8Z32775A0 ?_
  refine nextTicket rootN16C8Z32775A15 ?_
  refine nextTicket rootN16C8Z32775A1 ?_
  refine nextTicket rootN16C8Z32775A2 ?_
  refine nextTicket rootN16C8Z32778A15 ?_
  refine nextTicket rootN16C8Z32778A1 ?_
  refine nextTicket rootN16C8Z32778A3 ?_
  refine nextTicket rootN16C8Z32779A0 ?_
  refine nextTicket rootN16C8Z32779A15 ?_
  refine nextTicket rootN16C8Z32779A1 ?_
  refine nextTicket rootN16C8Z32779A3 ?_
  refine nextTicket rootN16C8Z34A1 ?_
  refine nextTicket rootN16C8Z34A5 ?_
  refine nextTicket rootN16C8Z35A0 ?_
  refine nextTicket rootN16C8Z35A1 ?_
  refine nextTicket rootN16C8Z35A5 ?_
  refine nextTicket rootN16C8Z3A0 ?_
  refine nextTicket rootN16C8Z3A1 ?_
  refine nextTicket rootN16C8Z40966A13 ?_
  refine nextTicket rootN16C8Z40966A15 ?_
  refine nextTicket rootN16C8Z40966A1 ?_
  refine nextTicket rootN16C8Z40966A2 ?_
  refine nextTicket rootN16C8Z40967A0 ?_
  refine nextTicket rootN16C8Z40967A13 ?_
  refine nextTicket rootN16C8Z40967A15 ?_
  refine nextTicket rootN16C8Z40967A1 ?_
  refine nextTicket rootN16C8Z40967A2 ?_
  refine nextTicket rootN16C8Z40970A1 ?_
  refine nextTicket rootN16C8Z40970A3 ?_
  refine nextTicket rootN16C8Z40971A0 ?_
  refine nextTicket rootN16C8Z40971A1 ?_
  refine nextTicket rootN16C8Z40971A3 ?_
  refine nextTicket rootN16C8Z49158A1 ?_
  refine nextTicket rootN16C8Z49158A2 ?_
  refine nextTicket rootN16C8Z49159A0 ?_
  refine nextTicket rootN16C8Z49159A1 ?_
  refine nextTicket rootN16C8Z49159A2 ?_
  refine nextTicket rootN16C8Z4A2 ?_
  refine nextTicket rootN16C8Z514A1 ?_
  refine nextTicket rootN16C8Z515A0 ?_
  refine nextTicket rootN16C8Z515A1 ?_
  refine nextTicket rootN16C8Z518A1 ?_
  refine nextTicket rootN16C8Z518A2 ?_
  refine nextTicket rootN16C8Z519A0 ?_
  refine nextTicket rootN16C8Z519A1 ?_
  refine nextTicket rootN16C8Z519A2 ?_
  refine nextTicket rootN16C8Z522A1 ?_
  refine nextTicket rootN16C8Z522A3 ?_
  refine nextTicket rootN16C8Z522A9 ?_
  refine nextTicket rootN16C8Z523A0 ?_
  refine nextTicket rootN16C8Z523A1 ?_
  refine nextTicket rootN16C8Z523A3 ?_
  refine nextTicket rootN16C8Z523A9 ?_
  refine nextTicket rootN16C8Z546A1 ?_
  refine nextTicket rootN16C8Z546A5 ?_
  refine nextTicket rootN16C8Z546A9 ?_
  refine nextTicket rootN16C8Z547A0 ?_
  refine nextTicket rootN16C8Z547A1 ?_
  refine nextTicket rootN16C8Z547A5 ?_
  refine nextTicket rootN16C8Z547A9 ?_
  refine nextTicket rootN16C8Z5A0 ?_
  refine nextTicket rootN16C8Z5A2 ?_
  refine nextTicket rootN16C8Z6A1 ?_
  refine nextTicket rootN16C8Z6A2 ?_
  refine nextTicket rootN16C8Z7A0 ?_
  refine nextTicket rootN16C8Z7A1 ?_
  refine nextTicket rootN16C8Z7A2 ?_
  refine nextTicket rootN16C8Z8198A13 ?_
  refine nextTicket rootN16C8Z8198A1 ?_
  refine nextTicket rootN16C8Z8198A2 ?_
  refine nextTicket rootN16C8Z8199A0 ?_
  refine nextTicket rootN16C8Z8199A13 ?_
  refine nextTicket rootN16C8Z8199A1 ?_
  refine nextTicket rootN16C8Z8199A2 ?_
  refine nextTicket rootN16C8Z8202A13 ?_
  refine nextTicket rootN16C8Z8202A1 ?_
  refine nextTicket rootN16C8Z8202A3 ?_
  refine nextTicket rootN16C8Z8203A0 ?_
  refine nextTicket rootN16C8Z8203A13 ?_
  refine nextTicket rootN16C8Z8203A1 ?_
  refine nextTicket rootN16C8Z8203A3 ?_
  refine nextTicket rootN16C8Z8714A13 ?_
  refine nextTicket rootN16C8Z8714A1 ?_
  refine nextTicket rootN16C8Z8714A3 ?_
  refine nextTicket rootN16C8Z8714A9 ?_
  refine nextTicket rootN16C8Z8715A0 ?_
  refine nextTicket rootN16C8Z8715A13 ?_
  refine nextTicket rootN16C8Z8715A1 ?_
  refine nextTicket rootN16C8Z8715A3 ?_
  refine nextTicket rootN16C8Z8715A9 ?_
  refine nextTicket rootN16C8Z8738A1 ?_
  refine nextTicket rootN16C8Z8739A0 ?_
  refine nextTicket rootN16C8Z8739A1 ?_
  simp

end Shortcut.W8T.R8General.LB.Three
end
