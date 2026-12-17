module
public import Shortcut.W8T.R8General.Three.N16C4B0
public import Shortcut.W8T.R8General.Three.N16C4B1
public import Shortcut.W8T.R8General.Three.N16C4B2
public import Shortcut.W8T.R8General.Three.N16C4B14
public import Shortcut.W8T.R8General.Three.N16C4B15
public import Shortcut.W8T.R8General.Three.N16C4B10
public import Shortcut.W8T.R8General.Three.N16C4B13
public import Shortcut.W8T.R8General.Three.N16C4B11
@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB.Three
def repsN16C4 : List (List ℕ × ℕ) := [([1, 4, 5, 6], 1), ([1, 4, 5, 6], 4), ([1, 4, 5, 6], 5), ([1, 4, 5, 6], 6), ([1, 7], 1), ([1, 7], 7), ([0, 1, 7], 0), ([0, 1, 7], 1), ([0, 1, 7], 7), ([3, 7], 3), ([3, 7], 7), ([0, 3, 7], 0), ([0, 3, 7], 3), ([0, 3, 7], 7), ([1, 4, 7], 1), ([1, 4, 7], 4), ([1, 4, 7], 7), ([3, 4, 7], 3), ([3, 4, 7], 4), ([3, 4, 7], 7), ([1, 5, 7], 1), ([1, 5, 7], 5), ([1, 5, 7], 7), ([1, 14], 14), ([1, 14], 1), ([0, 1, 14], 0), ([0, 1, 14], 14), ([0, 1, 14], 1), ([0, 1, 5, 7], 0), ([0, 1, 5, 7], 1), ([0, 1, 5, 7], 5), ([0, 1, 5, 7], 7), ([1, 4, 14], 14), ([1, 4, 14], 1), ([1, 4, 14], 4), ([1, 7, 14], 14), ([1, 7, 14], 1), ([1, 7, 14], 7), ([0, 1, 7, 14], 0), ([0, 1, 7, 14], 14), ([0, 1, 7, 14], 1), ([0, 1, 7, 14], 7), ([1, 4, 7, 14], 14), ([1, 4, 7, 14], 1), ([1, 4, 7, 14], 4), ([1, 4, 7, 14], 7), ([4], 4), ([1, 4, 5, 7], 1), ([1, 4, 5, 7], 4), ([1, 4, 5, 7], 5), ([1, 4, 5, 7], 7), ([1, 4], 1), ([1, 4], 4), ([0], 0), ([1, 11], 11), ([1, 11], 1), ([0, 1, 11], 0), ([0, 1, 11], 11), ([0, 1, 11], 1), ([1, 4, 11], 11), ([1, 4, 11], 1), ([1, 4, 11], 4), ([1, 5, 11], 11), ([1, 5, 11], 1), ([1, 5, 11], 5), ([0, 1, 5, 11], 0), ([0, 1, 5, 11], 11), ([0, 1, 5, 11], 1), ([0, 1, 5, 11], 5), ([1, 6, 11], 11), ([1, 6, 11], 1), ([1, 6, 11], 6), ([0, 1, 6, 11], 0), ([0, 1, 6, 11], 11), ([0, 1, 6, 11], 1), ([0, 1, 6, 11], 6), ([1, 4, 6, 11], 11), ([1, 4, 6, 11], 1), ([1, 4, 6, 11], 4), ([1, 4, 6, 11], 6), ([1, 5, 6, 11], 11), ([1, 5, 6, 11], 1), ([1, 5, 6, 11], 5), ([1, 5, 6, 11], 6), ([0, 1, 5, 6, 11], 0), ([0, 1, 5, 6, 11], 11), ([0, 1, 5, 6, 11], 1), ([0, 1, 5, 6, 11], 5), ([0, 1, 5, 6, 11], 6), ([1, 7, 11], 11), ([1, 7, 11], 1), ([1, 7, 11], 7), ([0, 1, 7, 11], 0), ([0, 1, 7, 11], 11), ([0, 1, 7, 11], 1), ([0, 1, 7, 11], 7), ([1, 4, 7, 11], 11), ([1, 4, 7, 11], 1), ([1, 4, 7, 11], 4), ([1, 4, 7, 11], 7), ([1, 5, 7, 11], 11), ([1, 5, 7, 11], 1), ([1, 5, 7, 11], 5), ([1, 5, 7, 11], 7), ([0, 1, 5, 7, 11], 0), ([0, 1, 5, 7, 11], 11), ([0, 1, 5, 7, 11], 1), ([0, 1, 5, 7, 11], 5), ([0, 1, 5, 7, 11], 7), ([3, 4], 3), ([3, 4], 4), ([8], 8), ([1, 8], 1), ([1, 8], 8), ([3, 8], 3), ([3, 8], 8), ([1, 5, 8], 1), ([1, 5, 8], 5), ([1, 5, 8], 8), ([1], 1), ([1, 15], 15), ([1, 15], 1), ([0, 1, 15], 0), ([0, 1, 15], 15), ([0, 1, 15], 1), ([1, 8, 15], 15), ([1, 8, 15], 1), ([1, 8, 15], 8), ([1, 11, 15], 11), ([1, 11, 15], 15), ([1, 11, 15], 1), ([0, 1, 11, 15], 0), ([0, 1, 11, 15], 11), ([0, 1, 11, 15], 15), ([0, 1, 11, 15], 1), ([1, 5], 1), ([1, 5], 5), ([0, 1, 5], 0), ([0, 1, 5], 1), ([0, 1, 5], 5), ([1, 7, 8], 1), ([1, 7, 8], 7), ([1, 7, 8], 8), ([3, 7, 8], 3), ([3, 7, 8], 7), ([3, 7, 8], 8), ([0, 1], 0), ([0, 1], 1), ([1, 14, 15], 14), ([1, 14, 15], 15), ([1, 14, 15], 1), ([0, 1, 14, 15], 0), ([0, 1, 14, 15], 14), ([0, 1, 14, 15], 15), ([0, 1, 14, 15], 1), ([1, 4, 5], 1), ([1, 4, 5], 4), ([1, 4, 5], 5), ([6], 6), ([0, 6], 0), ([0, 6], 6), ([1, 6], 1), ([1, 6], 6), ([0, 1, 6], 0), ([0, 1, 6], 1), ([0, 1, 6], 6), ([3, 6], 3), ([3, 6], 6), ([0, 3, 6], 0), ([0, 3, 6], 3), ([0, 3, 6], 6), ([4, 6], 4), ([4, 6], 6), ([1, 4, 6], 1), ([1, 4, 6], 4), ([1, 4, 6], 6), ([3, 4, 6], 3), ([3, 4, 6], 4), ([3, 4, 6], 6), ([3], 3), ([1, 5, 6], 1), ([1, 5, 6], 5), ([1, 5, 6], 6), ([0, 1, 5, 6], 0), ([0, 1, 5, 6], 1), ([0, 1, 5, 6], 5), ([0, 1, 5, 6], 6), ([0, 3], 0), ([0, 3], 3)]
theorem rootN16C4Z114A1 : Ticket 16 4 ([1, 4, 5, 6],1) := by
  unfold Ticket
  exact okN16C4Leaf1
theorem rootN16C4Z114A4 : Ticket 16 4 ([1, 4, 5, 6],4) := by
  unfold Ticket
  exact okN16C4Leaf1
theorem rootN16C4Z114A5 : Ticket 16 4 ([1, 4, 5, 6],5) := by
  unfold Ticket
  exact okN16C4Leaf1
theorem rootN16C4Z114A6 : Ticket 16 4 ([1, 4, 5, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf1
theorem rootN16C4Z130A1 : Ticket 16 4 ([1, 7],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf7 okN16C4Leaf8)
theorem rootN16C4Z130A7 : Ticket 16 4 ([1, 7],7) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf7 okN16C4Leaf8)
theorem rootN16C4Z131A0 : Ticket 16 4 ([0, 1, 7],0) := by
  unfold Ticket
  exact okN16C4Leaf9
theorem rootN16C4Z131A1 : Ticket 16 4 ([0, 1, 7],1) := by
  unfold Ticket
  exact okN16C4Leaf9
theorem rootN16C4Z131A7 : Ticket 16 4 ([0, 1, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf9
theorem rootN16C4Z136A3 : Ticket 16 4 ([3, 7],3) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf12 (.left 1 okN16C4Leaf13 okN16C4Leaf14))
theorem rootN16C4Z136A7 : Ticket 16 4 ([3, 7],7) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf12 (.left 1 okN16C4Leaf13 okN16C4Leaf14))
theorem rootN16C4Z137A0 : Ticket 16 4 ([0, 3, 7],0) := by
  unfold Ticket
  exact okN16C4Leaf18
theorem rootN16C4Z137A3 : Ticket 16 4 ([0, 3, 7],3) := by
  unfold Ticket
  exact okN16C4Leaf18
theorem rootN16C4Z137A7 : Ticket 16 4 ([0, 3, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf18
theorem rootN16C4Z146A1 : Ticket 16 4 ([1, 4, 7],1) := by
  unfold Ticket
  exact okN16C4Leaf23
theorem rootN16C4Z146A4 : Ticket 16 4 ([1, 4, 7],4) := by
  unfold Ticket
  exact okN16C4Leaf23
theorem rootN16C4Z146A7 : Ticket 16 4 ([1, 4, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf23
theorem rootN16C4Z152A3 : Ticket 16 4 ([3, 4, 7],3) := by
  unfold Ticket
  exact okN16C4Leaf24
theorem rootN16C4Z152A4 : Ticket 16 4 ([3, 4, 7],4) := by
  unfold Ticket
  exact okN16C4Leaf24
theorem rootN16C4Z152A7 : Ticket 16 4 ([3, 4, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf24
theorem rootN16C4Z162A1 : Ticket 16 4 ([1, 5, 7],1) := by
  unfold Ticket
  exact okN16C4Leaf27
theorem rootN16C4Z162A5 : Ticket 16 4 ([1, 5, 7],5) := by
  unfold Ticket
  exact okN16C4Leaf27
theorem rootN16C4Z162A7 : Ticket 16 4 ([1, 5, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf27
theorem rootN16C4Z16386A14 : Ticket 16 4 ([1, 14],14) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf30 okN16C4Leaf31)
theorem rootN16C4Z16386A1 : Ticket 16 4 ([1, 14],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf30 okN16C4Leaf31)
theorem rootN16C4Z16387A0 : Ticket 16 4 ([0, 1, 14],0) := by
  unfold Ticket
  exact okN16C4Leaf34
theorem rootN16C4Z16387A14 : Ticket 16 4 ([0, 1, 14],14) := by
  unfold Ticket
  exact okN16C4Leaf34
theorem rootN16C4Z16387A1 : Ticket 16 4 ([0, 1, 14],1) := by
  unfold Ticket
  exact okN16C4Leaf34
theorem rootN16C4Z163A0 : Ticket 16 4 ([0, 1, 5, 7],0) := by
  unfold Ticket
  exact okN16C4Leaf37
theorem rootN16C4Z163A1 : Ticket 16 4 ([0, 1, 5, 7],1) := by
  unfold Ticket
  exact okN16C4Leaf37
theorem rootN16C4Z163A5 : Ticket 16 4 ([0, 1, 5, 7],5) := by
  unfold Ticket
  exact okN16C4Leaf37
theorem rootN16C4Z163A7 : Ticket 16 4 ([0, 1, 5, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf37
theorem rootN16C4Z16402A14 : Ticket 16 4 ([1, 4, 14],14) := by
  unfold Ticket
  exact okN16C4Leaf42
theorem rootN16C4Z16402A1 : Ticket 16 4 ([1, 4, 14],1) := by
  unfold Ticket
  exact okN16C4Leaf42
theorem rootN16C4Z16402A4 : Ticket 16 4 ([1, 4, 14],4) := by
  unfold Ticket
  exact okN16C4Leaf42
theorem rootN16C4Z16514A14 : Ticket 16 4 ([1, 7, 14],14) := by
  unfold Ticket
  exact okN16C4Leaf45
theorem rootN16C4Z16514A1 : Ticket 16 4 ([1, 7, 14],1) := by
  unfold Ticket
  exact okN16C4Leaf45
theorem rootN16C4Z16514A7 : Ticket 16 4 ([1, 7, 14],7) := by
  unfold Ticket
  exact okN16C4Leaf45
theorem rootN16C4Z16515A0 : Ticket 16 4 ([0, 1, 7, 14],0) := by
  unfold Ticket
  exact okN16C4Leaf47
theorem rootN16C4Z16515A14 : Ticket 16 4 ([0, 1, 7, 14],14) := by
  unfold Ticket
  exact okN16C4Leaf47
theorem rootN16C4Z16515A1 : Ticket 16 4 ([0, 1, 7, 14],1) := by
  unfold Ticket
  exact okN16C4Leaf47
theorem rootN16C4Z16515A7 : Ticket 16 4 ([0, 1, 7, 14],7) := by
  unfold Ticket
  exact okN16C4Leaf47
theorem rootN16C4Z16530A14 : Ticket 16 4 ([1, 4, 7, 14],14) := by
  unfold Ticket
  exact okN16C4Leaf53
theorem rootN16C4Z16530A1 : Ticket 16 4 ([1, 4, 7, 14],1) := by
  unfold Ticket
  exact okN16C4Leaf53
theorem rootN16C4Z16530A4 : Ticket 16 4 ([1, 4, 7, 14],4) := by
  unfold Ticket
  exact okN16C4Leaf53
theorem rootN16C4Z16530A7 : Ticket 16 4 ([1, 4, 7, 14],7) := by
  unfold Ticket
  exact okN16C4Leaf53
theorem rootN16C4Z16A4 : Ticket 16 4 ([4],4) := by
  unfold Ticket
  exact (.left 8 (.left 0 okN16C4S4B44 (.left 1 okN16C4S4B45 okN16C4S4B46)) (.left 0 okN16C4S4B47 (.left 1 okN16C4S4B48 okN16C4S4B49)))
theorem rootN16C4Z178A1 : Ticket 16 4 ([1, 4, 5, 7],1) := by
  unfold Ticket
  exact okN16C4Leaf115
theorem rootN16C4Z178A4 : Ticket 16 4 ([1, 4, 5, 7],4) := by
  unfold Ticket
  exact okN16C4Leaf115
theorem rootN16C4Z178A5 : Ticket 16 4 ([1, 4, 5, 7],5) := by
  unfold Ticket
  exact okN16C4Leaf115
theorem rootN16C4Z178A7 : Ticket 16 4 ([1, 4, 5, 7],7) := by
  unfold Ticket
  exact okN16C4Leaf115
theorem rootN16C4Z18A1 : Ticket 16 4 ([1, 4],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf122 (.left 3 okN16C4Leaf123 okN16C4Leaf124))
theorem rootN16C4Z18A4 : Ticket 16 4 ([1, 4],4) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf122 (.left 3 okN16C4Leaf123 okN16C4Leaf124))
theorem rootN16C4Z1A0 : Ticket 16 4 ([0],0) := by
  unfold Ticket
  exact (.left 1 (.left 3 okN16C4S0B0 (.left 14 (.left 6 okN16C4S0B1 (.left 11 okN16C4S0B2 (.left 9 okN16C4S0B3 okN16C4S0B4))) (.left 6 (.left 8 okN16C4S0B5 (.left 12 okN16C4S0B6 okN16C4S0B7)) (.left 8 okN16C4S0B8 (.left 12 okN16C4S0B9 okN16C4S0B10))))) (.left 3 (.left 2 (.left 5 okN16C4S0B11 okN16C4S0B12) (.left 5 (.left 15 okN16C4S0B13 (.left 6 okN16C4S0B14 (.left 14 okN16C4S0B15 okN16C4S0B16))) (.left 15 (.left 13 okN16C4S0B17 okN16C4S0B18) (.left 13 okN16C4S0B19 okN16C4S0B20)))) (.left 2 okN16C4S0B21 (.left 15 (.left 5 okN16C4S0B22 (.left 14 okN16C4S0B23 okN16C4S0B24)) (.left 5 (.left 6 okN16C4S0B25 okN16C4S0B26) okN16C4S0B27)))))
theorem rootN16C4Z2050A11 : Ticket 16 4 ([1, 11],11) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf211 (.left 3 okN16C4Leaf212 okN16C4Leaf213))
theorem rootN16C4Z2050A1 : Ticket 16 4 ([1, 11],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf211 (.left 3 okN16C4Leaf212 okN16C4Leaf213))
theorem rootN16C4Z2051A0 : Ticket 16 4 ([0, 1, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf217
theorem rootN16C4Z2051A11 : Ticket 16 4 ([0, 1, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf217
theorem rootN16C4Z2051A1 : Ticket 16 4 ([0, 1, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf217
theorem rootN16C4Z2066A11 : Ticket 16 4 ([1, 4, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf220
theorem rootN16C4Z2066A1 : Ticket 16 4 ([1, 4, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf220
theorem rootN16C4Z2066A4 : Ticket 16 4 ([1, 4, 11],4) := by
  unfold Ticket
  exact okN16C4Leaf220
theorem rootN16C4Z2082A11 : Ticket 16 4 ([1, 5, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf223
theorem rootN16C4Z2082A1 : Ticket 16 4 ([1, 5, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf223
theorem rootN16C4Z2082A5 : Ticket 16 4 ([1, 5, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf223
theorem rootN16C4Z2083A0 : Ticket 16 4 ([0, 1, 5, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf226
theorem rootN16C4Z2083A11 : Ticket 16 4 ([0, 1, 5, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf226
theorem rootN16C4Z2083A1 : Ticket 16 4 ([0, 1, 5, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf226
theorem rootN16C4Z2083A5 : Ticket 16 4 ([0, 1, 5, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf226
theorem rootN16C4Z2114A11 : Ticket 16 4 ([1, 6, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf230
theorem rootN16C4Z2114A1 : Ticket 16 4 ([1, 6, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf230
theorem rootN16C4Z2114A6 : Ticket 16 4 ([1, 6, 11],6) := by
  unfold Ticket
  exact okN16C4Leaf230
theorem rootN16C4Z2115A0 : Ticket 16 4 ([0, 1, 6, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf234
theorem rootN16C4Z2115A11 : Ticket 16 4 ([0, 1, 6, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf234
theorem rootN16C4Z2115A1 : Ticket 16 4 ([0, 1, 6, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf234
theorem rootN16C4Z2115A6 : Ticket 16 4 ([0, 1, 6, 11],6) := by
  unfold Ticket
  exact okN16C4Leaf234
theorem rootN16C4Z2130A11 : Ticket 16 4 ([1, 4, 6, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf238
theorem rootN16C4Z2130A1 : Ticket 16 4 ([1, 4, 6, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf238
theorem rootN16C4Z2130A4 : Ticket 16 4 ([1, 4, 6, 11],4) := by
  unfold Ticket
  exact okN16C4Leaf238
theorem rootN16C4Z2130A6 : Ticket 16 4 ([1, 4, 6, 11],6) := by
  unfold Ticket
  exact okN16C4Leaf238
theorem rootN16C4Z2146A11 : Ticket 16 4 ([1, 5, 6, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf244
theorem rootN16C4Z2146A1 : Ticket 16 4 ([1, 5, 6, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf244
theorem rootN16C4Z2146A5 : Ticket 16 4 ([1, 5, 6, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf244
theorem rootN16C4Z2146A6 : Ticket 16 4 ([1, 5, 6, 11],6) := by
  unfold Ticket
  exact okN16C4Leaf244
theorem rootN16C4Z2147A0 : Ticket 16 4 ([0, 1, 5, 6, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf245
theorem rootN16C4Z2147A11 : Ticket 16 4 ([0, 1, 5, 6, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf245
theorem rootN16C4Z2147A1 : Ticket 16 4 ([0, 1, 5, 6, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf245
theorem rootN16C4Z2147A5 : Ticket 16 4 ([0, 1, 5, 6, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf245
theorem rootN16C4Z2147A6 : Ticket 16 4 ([0, 1, 5, 6, 11],6) := by
  unfold Ticket
  exact okN16C4Leaf245
theorem rootN16C4Z2178A11 : Ticket 16 4 ([1, 7, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf251
theorem rootN16C4Z2178A1 : Ticket 16 4 ([1, 7, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf251
theorem rootN16C4Z2178A7 : Ticket 16 4 ([1, 7, 11],7) := by
  unfold Ticket
  exact okN16C4Leaf251
theorem rootN16C4Z2179A0 : Ticket 16 4 ([0, 1, 7, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf253
theorem rootN16C4Z2179A11 : Ticket 16 4 ([0, 1, 7, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf253
theorem rootN16C4Z2179A1 : Ticket 16 4 ([0, 1, 7, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf253
theorem rootN16C4Z2179A7 : Ticket 16 4 ([0, 1, 7, 11],7) := by
  unfold Ticket
  exact okN16C4Leaf253
theorem rootN16C4Z2194A11 : Ticket 16 4 ([1, 4, 7, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf258
theorem rootN16C4Z2194A1 : Ticket 16 4 ([1, 4, 7, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf258
theorem rootN16C4Z2194A4 : Ticket 16 4 ([1, 4, 7, 11],4) := by
  unfold Ticket
  exact okN16C4Leaf258
theorem rootN16C4Z2194A7 : Ticket 16 4 ([1, 4, 7, 11],7) := by
  unfold Ticket
  exact okN16C4Leaf258
theorem rootN16C4Z2210A11 : Ticket 16 4 ([1, 5, 7, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf262
theorem rootN16C4Z2210A1 : Ticket 16 4 ([1, 5, 7, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf262
theorem rootN16C4Z2210A5 : Ticket 16 4 ([1, 5, 7, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf262
theorem rootN16C4Z2210A7 : Ticket 16 4 ([1, 5, 7, 11],7) := by
  unfold Ticket
  exact okN16C4Leaf262
theorem rootN16C4Z2211A0 : Ticket 16 4 ([0, 1, 5, 7, 11],0) := by
  unfold Ticket
  exact okN16C4Leaf265
theorem rootN16C4Z2211A11 : Ticket 16 4 ([0, 1, 5, 7, 11],11) := by
  unfold Ticket
  exact okN16C4Leaf265
theorem rootN16C4Z2211A1 : Ticket 16 4 ([0, 1, 5, 7, 11],1) := by
  unfold Ticket
  exact okN16C4Leaf265
theorem rootN16C4Z2211A5 : Ticket 16 4 ([0, 1, 5, 7, 11],5) := by
  unfold Ticket
  exact okN16C4Leaf265
theorem rootN16C4Z2211A7 : Ticket 16 4 ([0, 1, 5, 7, 11],7) := by
  unfold Ticket
  exact okN16C4Leaf265
theorem rootN16C4Z24A3 : Ticket 16 4 ([3, 4],3) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf270 (.left 1 okN16C4Leaf271 okN16C4Leaf272))
theorem rootN16C4Z24A4 : Ticket 16 4 ([3, 4],4) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf270 (.left 1 okN16C4Leaf271 okN16C4Leaf272))
theorem rootN16C4Z256A8 : Ticket 16 4 ([8],8) := by
  unfold Ticket
  exact (.left 12 (.left 0 okN16C4S8B57 (.left 1 (.left 3 okN16C4S8B58 (.left 11 okN16C4S8B59 (.left 9 (.left 2 okN16C4S8B60 okN16C4S8B61) okN16C4S8B62))) (.left 3 (.left 9 okN16C4S8B63 (.left 11 (.left 5 okN16C4S8B64 okN16C4S8B65) okN16C4S8B66)) (.left 5 okN16C4S8B67 okN16C4S8B68)))) (.left 0 okN16C4S8B69 (.left 1 okN16C4S8B70 okN16C4S8B71)))
theorem rootN16C4Z258A1 : Ticket 16 4 ([1, 8],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf353 okN16C4Leaf354)
theorem rootN16C4Z258A8 : Ticket 16 4 ([1, 8],8) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf353 okN16C4Leaf354)
theorem rootN16C4Z264A3 : Ticket 16 4 ([3, 8],3) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf357 okN16C4Leaf358)
theorem rootN16C4Z264A8 : Ticket 16 4 ([3, 8],8) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf357 okN16C4Leaf358)
theorem rootN16C4Z290A1 : Ticket 16 4 ([1, 5, 8],1) := by
  unfold Ticket
  exact okN16C4Leaf361
theorem rootN16C4Z290A5 : Ticket 16 4 ([1, 5, 8],5) := by
  unfold Ticket
  exact okN16C4Leaf361
theorem rootN16C4Z290A8 : Ticket 16 4 ([1, 5, 8],8) := by
  unfold Ticket
  exact okN16C4Leaf361
theorem rootN16C4Z2A1 : Ticket 16 4 ([1],1) := by
  unfold Ticket
  exact (.left 0 okN16C4S1B28 (.left 3 (.left 15 okN16C4S1B29 (.left 5 (.left 13 okN16C4S1B30 okN16C4S1B31) okN16C4S1B32)) (.left 15 okN16C4S1B33 okN16C4S1B34)))
theorem rootN16C4Z32770A15 : Ticket 16 4 ([1, 15],15) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf438 okN16C4Leaf439)
theorem rootN16C4Z32770A1 : Ticket 16 4 ([1, 15],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf438 okN16C4Leaf439)
theorem rootN16C4Z32771A0 : Ticket 16 4 ([0, 1, 15],0) := by
  unfold Ticket
  exact okN16C4Leaf442
theorem rootN16C4Z32771A15 : Ticket 16 4 ([0, 1, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf442
theorem rootN16C4Z32771A1 : Ticket 16 4 ([0, 1, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf442
theorem rootN16C4Z33026A15 : Ticket 16 4 ([1, 8, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf447
theorem rootN16C4Z33026A1 : Ticket 16 4 ([1, 8, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf447
theorem rootN16C4Z33026A8 : Ticket 16 4 ([1, 8, 15],8) := by
  unfold Ticket
  exact okN16C4Leaf447
theorem rootN16C4Z34818A11 : Ticket 16 4 ([1, 11, 15],11) := by
  unfold Ticket
  exact okN16C4Leaf450
theorem rootN16C4Z34818A15 : Ticket 16 4 ([1, 11, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf450
theorem rootN16C4Z34818A1 : Ticket 16 4 ([1, 11, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf450
theorem rootN16C4Z34819A0 : Ticket 16 4 ([0, 1, 11, 15],0) := by
  unfold Ticket
  exact okN16C4Leaf451
theorem rootN16C4Z34819A11 : Ticket 16 4 ([0, 1, 11, 15],11) := by
  unfold Ticket
  exact okN16C4Leaf451
theorem rootN16C4Z34819A15 : Ticket 16 4 ([0, 1, 11, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf451
theorem rootN16C4Z34819A1 : Ticket 16 4 ([0, 1, 11, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf451
theorem rootN16C4Z34A1 : Ticket 16 4 ([1, 5],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf455 (.left 3 okN16C4Leaf456 okN16C4Leaf457))
theorem rootN16C4Z34A5 : Ticket 16 4 ([1, 5],5) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf455 (.left 3 okN16C4Leaf456 okN16C4Leaf457))
theorem rootN16C4Z35A0 : Ticket 16 4 ([0, 1, 5],0) := by
  unfold Ticket
  exact okN16C4Leaf461
theorem rootN16C4Z35A1 : Ticket 16 4 ([0, 1, 5],1) := by
  unfold Ticket
  exact okN16C4Leaf461
theorem rootN16C4Z35A5 : Ticket 16 4 ([0, 1, 5],5) := by
  unfold Ticket
  exact okN16C4Leaf461
theorem rootN16C4Z386A1 : Ticket 16 4 ([1, 7, 8],1) := by
  unfold Ticket
  exact okN16C4Leaf464
theorem rootN16C4Z386A7 : Ticket 16 4 ([1, 7, 8],7) := by
  unfold Ticket
  exact okN16C4Leaf464
theorem rootN16C4Z386A8 : Ticket 16 4 ([1, 7, 8],8) := by
  unfold Ticket
  exact okN16C4Leaf464
theorem rootN16C4Z392A3 : Ticket 16 4 ([3, 7, 8],3) := by
  unfold Ticket
  exact okN16C4Leaf469
theorem rootN16C4Z392A7 : Ticket 16 4 ([3, 7, 8],7) := by
  unfold Ticket
  exact okN16C4Leaf469
theorem rootN16C4Z392A8 : Ticket 16 4 ([3, 7, 8],8) := by
  unfold Ticket
  exact okN16C4Leaf469
theorem rootN16C4Z3A0 : Ticket 16 4 ([0, 1],0) := by
  unfold Ticket
  exact (.left 5 (.left 6 okN16C4Leaf470 okN16C4Leaf471) okN16C4Leaf472)
theorem rootN16C4Z3A1 : Ticket 16 4 ([0, 1],1) := by
  unfold Ticket
  exact (.left 5 (.left 6 okN16C4Leaf470 okN16C4Leaf471) okN16C4Leaf472)
theorem rootN16C4Z49154A14 : Ticket 16 4 ([1, 14, 15],14) := by
  unfold Ticket
  exact okN16C4Leaf476
theorem rootN16C4Z49154A15 : Ticket 16 4 ([1, 14, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf476
theorem rootN16C4Z49154A1 : Ticket 16 4 ([1, 14, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf476
theorem rootN16C4Z49155A0 : Ticket 16 4 ([0, 1, 14, 15],0) := by
  unfold Ticket
  exact okN16C4Leaf479
theorem rootN16C4Z49155A14 : Ticket 16 4 ([0, 1, 14, 15],14) := by
  unfold Ticket
  exact okN16C4Leaf479
theorem rootN16C4Z49155A15 : Ticket 16 4 ([0, 1, 14, 15],15) := by
  unfold Ticket
  exact okN16C4Leaf479
theorem rootN16C4Z49155A1 : Ticket 16 4 ([0, 1, 14, 15],1) := by
  unfold Ticket
  exact okN16C4Leaf479
theorem rootN16C4Z50A1 : Ticket 16 4 ([1, 4, 5],1) := by
  unfold Ticket
  exact okN16C4Leaf483
theorem rootN16C4Z50A4 : Ticket 16 4 ([1, 4, 5],4) := by
  unfold Ticket
  exact okN16C4Leaf483
theorem rootN16C4Z50A5 : Ticket 16 4 ([1, 4, 5],5) := by
  unfold Ticket
  exact okN16C4Leaf483
theorem rootN16C4Z64A6 : Ticket 16 4 ([6],6) := by
  unfold Ticket
  exact (.left 2 (.left 0 okN16C4S6B50 (.left 12 okN16C4S6B51 (.left 1 okN16C4S6B52 okN16C4S6B53))) (.left 0 okN16C4S6B54 (.left 1 okN16C4S6B55 okN16C4S6B56)))
theorem rootN16C4Z65A0 : Ticket 16 4 ([0, 6],0) := by
  unfold Ticket
  exact (.left 1 (.left 2 okN16C4Leaf549 okN16C4Leaf550) (.left 2 okN16C4Leaf551 okN16C4Leaf552))
theorem rootN16C4Z65A6 : Ticket 16 4 ([0, 6],6) := by
  unfold Ticket
  exact (.left 1 (.left 2 okN16C4Leaf549 okN16C4Leaf550) (.left 2 okN16C4Leaf551 okN16C4Leaf552))
theorem rootN16C4Z66A1 : Ticket 16 4 ([1, 6],1) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf559 (.left 3 okN16C4Leaf560 okN16C4Leaf561))
theorem rootN16C4Z66A6 : Ticket 16 4 ([1, 6],6) := by
  unfold Ticket
  exact (.left 0 okN16C4Leaf559 (.left 3 okN16C4Leaf560 okN16C4Leaf561))
theorem rootN16C4Z67A0 : Ticket 16 4 ([0, 1, 6],0) := by
  unfold Ticket
  exact okN16C4Leaf562
theorem rootN16C4Z67A1 : Ticket 16 4 ([0, 1, 6],1) := by
  unfold Ticket
  exact okN16C4Leaf562
theorem rootN16C4Z67A6 : Ticket 16 4 ([0, 1, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf562
theorem rootN16C4Z72A3 : Ticket 16 4 ([3, 6],3) := by
  unfold Ticket
  exact (.left 1 (.left 2 okN16C4Leaf565 okN16C4Leaf566) okN16C4Leaf567)
theorem rootN16C4Z72A6 : Ticket 16 4 ([3, 6],6) := by
  unfold Ticket
  exact (.left 1 (.left 2 okN16C4Leaf565 okN16C4Leaf566) okN16C4Leaf567)
theorem rootN16C4Z73A0 : Ticket 16 4 ([0, 3, 6],0) := by
  unfold Ticket
  exact okN16C4Leaf570
theorem rootN16C4Z73A3 : Ticket 16 4 ([0, 3, 6],3) := by
  unfold Ticket
  exact okN16C4Leaf570
theorem rootN16C4Z73A6 : Ticket 16 4 ([0, 3, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf570
theorem rootN16C4Z80A4 : Ticket 16 4 ([4, 6],4) := by
  unfold Ticket
  exact okN16C4Leaf573
theorem rootN16C4Z80A6 : Ticket 16 4 ([4, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf573
theorem rootN16C4Z82A1 : Ticket 16 4 ([1, 4, 6],1) := by
  unfold Ticket
  exact okN16C4Leaf575
theorem rootN16C4Z82A4 : Ticket 16 4 ([1, 4, 6],4) := by
  unfold Ticket
  exact okN16C4Leaf575
theorem rootN16C4Z82A6 : Ticket 16 4 ([1, 4, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf575
theorem rootN16C4Z88A3 : Ticket 16 4 ([3, 4, 6],3) := by
  unfold Ticket
  exact okN16C4Leaf578
theorem rootN16C4Z88A4 : Ticket 16 4 ([3, 4, 6],4) := by
  unfold Ticket
  exact okN16C4Leaf578
theorem rootN16C4Z88A6 : Ticket 16 4 ([3, 4, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf578
theorem rootN16C4Z8A3 : Ticket 16 4 ([3],3) := by
  unfold Ticket
  exact (.left 11 (.left 0 okN16C4S3B35 (.left 6 okN16C4S3B36 (.left 8 (.left 9 okN16C4S3B37 okN16C4S3B38) okN16C4S3B39))) (.left 0 okN16C4S3B40 (.left 1 (.left 13 okN16C4S3B41 okN16C4S3B42) okN16C4S3B43)))
theorem rootN16C4Z98A1 : Ticket 16 4 ([1, 5, 6],1) := by
  unfold Ticket
  exact okN16C4Leaf659
theorem rootN16C4Z98A5 : Ticket 16 4 ([1, 5, 6],5) := by
  unfold Ticket
  exact okN16C4Leaf659
theorem rootN16C4Z98A6 : Ticket 16 4 ([1, 5, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf659
theorem rootN16C4Z99A0 : Ticket 16 4 ([0, 1, 5, 6],0) := by
  unfold Ticket
  exact okN16C4Leaf662
theorem rootN16C4Z99A1 : Ticket 16 4 ([0, 1, 5, 6],1) := by
  unfold Ticket
  exact okN16C4Leaf662
theorem rootN16C4Z99A5 : Ticket 16 4 ([0, 1, 5, 6],5) := by
  unfold Ticket
  exact okN16C4Leaf662
theorem rootN16C4Z99A6 : Ticket 16 4 ([0, 1, 5, 6],6) := by
  unfold Ticket
  exact okN16C4Leaf662
theorem rootN16C4Z9A0 : Ticket 16 4 ([0, 3],0) := by
  unfold Ticket
  exact (.left 2 (.left 5 okN16C4Leaf666 okN16C4Leaf667) (.left 5 okN16C4Leaf668 okN16C4Leaf669))
theorem rootN16C4Z9A3 : Ticket 16 4 ([0, 3],3) := by
  unfold Ticket
  exact (.left 2 (.left 5 okN16C4Leaf666 okN16C4Leaf667) (.left 5 okN16C4Leaf668 okN16C4Leaf669))
theorem allN16C4 : ∀ p ∈ repsN16C4, Ticket 16 4 p := by
  unfold repsN16C4
  refine nextTicket rootN16C4Z114A1 ?_
  refine nextTicket rootN16C4Z114A4 ?_
  refine nextTicket rootN16C4Z114A5 ?_
  refine nextTicket rootN16C4Z114A6 ?_
  refine nextTicket rootN16C4Z130A1 ?_
  refine nextTicket rootN16C4Z130A7 ?_
  refine nextTicket rootN16C4Z131A0 ?_
  refine nextTicket rootN16C4Z131A1 ?_
  refine nextTicket rootN16C4Z131A7 ?_
  refine nextTicket rootN16C4Z136A3 ?_
  refine nextTicket rootN16C4Z136A7 ?_
  refine nextTicket rootN16C4Z137A0 ?_
  refine nextTicket rootN16C4Z137A3 ?_
  refine nextTicket rootN16C4Z137A7 ?_
  refine nextTicket rootN16C4Z146A1 ?_
  refine nextTicket rootN16C4Z146A4 ?_
  refine nextTicket rootN16C4Z146A7 ?_
  refine nextTicket rootN16C4Z152A3 ?_
  refine nextTicket rootN16C4Z152A4 ?_
  refine nextTicket rootN16C4Z152A7 ?_
  refine nextTicket rootN16C4Z162A1 ?_
  refine nextTicket rootN16C4Z162A5 ?_
  refine nextTicket rootN16C4Z162A7 ?_
  refine nextTicket rootN16C4Z16386A14 ?_
  refine nextTicket rootN16C4Z16386A1 ?_
  refine nextTicket rootN16C4Z16387A0 ?_
  refine nextTicket rootN16C4Z16387A14 ?_
  refine nextTicket rootN16C4Z16387A1 ?_
  refine nextTicket rootN16C4Z163A0 ?_
  refine nextTicket rootN16C4Z163A1 ?_
  refine nextTicket rootN16C4Z163A5 ?_
  refine nextTicket rootN16C4Z163A7 ?_
  refine nextTicket rootN16C4Z16402A14 ?_
  refine nextTicket rootN16C4Z16402A1 ?_
  refine nextTicket rootN16C4Z16402A4 ?_
  refine nextTicket rootN16C4Z16514A14 ?_
  refine nextTicket rootN16C4Z16514A1 ?_
  refine nextTicket rootN16C4Z16514A7 ?_
  refine nextTicket rootN16C4Z16515A0 ?_
  refine nextTicket rootN16C4Z16515A14 ?_
  refine nextTicket rootN16C4Z16515A1 ?_
  refine nextTicket rootN16C4Z16515A7 ?_
  refine nextTicket rootN16C4Z16530A14 ?_
  refine nextTicket rootN16C4Z16530A1 ?_
  refine nextTicket rootN16C4Z16530A4 ?_
  refine nextTicket rootN16C4Z16530A7 ?_
  refine nextTicket rootN16C4Z16A4 ?_
  refine nextTicket rootN16C4Z178A1 ?_
  refine nextTicket rootN16C4Z178A4 ?_
  refine nextTicket rootN16C4Z178A5 ?_
  refine nextTicket rootN16C4Z178A7 ?_
  refine nextTicket rootN16C4Z18A1 ?_
  refine nextTicket rootN16C4Z18A4 ?_
  refine nextTicket rootN16C4Z1A0 ?_
  refine nextTicket rootN16C4Z2050A11 ?_
  refine nextTicket rootN16C4Z2050A1 ?_
  refine nextTicket rootN16C4Z2051A0 ?_
  refine nextTicket rootN16C4Z2051A11 ?_
  refine nextTicket rootN16C4Z2051A1 ?_
  refine nextTicket rootN16C4Z2066A11 ?_
  refine nextTicket rootN16C4Z2066A1 ?_
  refine nextTicket rootN16C4Z2066A4 ?_
  refine nextTicket rootN16C4Z2082A11 ?_
  refine nextTicket rootN16C4Z2082A1 ?_
  refine nextTicket rootN16C4Z2082A5 ?_
  refine nextTicket rootN16C4Z2083A0 ?_
  refine nextTicket rootN16C4Z2083A11 ?_
  refine nextTicket rootN16C4Z2083A1 ?_
  refine nextTicket rootN16C4Z2083A5 ?_
  refine nextTicket rootN16C4Z2114A11 ?_
  refine nextTicket rootN16C4Z2114A1 ?_
  refine nextTicket rootN16C4Z2114A6 ?_
  refine nextTicket rootN16C4Z2115A0 ?_
  refine nextTicket rootN16C4Z2115A11 ?_
  refine nextTicket rootN16C4Z2115A1 ?_
  refine nextTicket rootN16C4Z2115A6 ?_
  refine nextTicket rootN16C4Z2130A11 ?_
  refine nextTicket rootN16C4Z2130A1 ?_
  refine nextTicket rootN16C4Z2130A4 ?_
  refine nextTicket rootN16C4Z2130A6 ?_
  refine nextTicket rootN16C4Z2146A11 ?_
  refine nextTicket rootN16C4Z2146A1 ?_
  refine nextTicket rootN16C4Z2146A5 ?_
  refine nextTicket rootN16C4Z2146A6 ?_
  refine nextTicket rootN16C4Z2147A0 ?_
  refine nextTicket rootN16C4Z2147A11 ?_
  refine nextTicket rootN16C4Z2147A1 ?_
  refine nextTicket rootN16C4Z2147A5 ?_
  refine nextTicket rootN16C4Z2147A6 ?_
  refine nextTicket rootN16C4Z2178A11 ?_
  refine nextTicket rootN16C4Z2178A1 ?_
  refine nextTicket rootN16C4Z2178A7 ?_
  refine nextTicket rootN16C4Z2179A0 ?_
  refine nextTicket rootN16C4Z2179A11 ?_
  refine nextTicket rootN16C4Z2179A1 ?_
  refine nextTicket rootN16C4Z2179A7 ?_
  refine nextTicket rootN16C4Z2194A11 ?_
  refine nextTicket rootN16C4Z2194A1 ?_
  refine nextTicket rootN16C4Z2194A4 ?_
  refine nextTicket rootN16C4Z2194A7 ?_
  refine nextTicket rootN16C4Z2210A11 ?_
  refine nextTicket rootN16C4Z2210A1 ?_
  refine nextTicket rootN16C4Z2210A5 ?_
  refine nextTicket rootN16C4Z2210A7 ?_
  refine nextTicket rootN16C4Z2211A0 ?_
  refine nextTicket rootN16C4Z2211A11 ?_
  refine nextTicket rootN16C4Z2211A1 ?_
  refine nextTicket rootN16C4Z2211A5 ?_
  refine nextTicket rootN16C4Z2211A7 ?_
  refine nextTicket rootN16C4Z24A3 ?_
  refine nextTicket rootN16C4Z24A4 ?_
  refine nextTicket rootN16C4Z256A8 ?_
  refine nextTicket rootN16C4Z258A1 ?_
  refine nextTicket rootN16C4Z258A8 ?_
  refine nextTicket rootN16C4Z264A3 ?_
  refine nextTicket rootN16C4Z264A8 ?_
  refine nextTicket rootN16C4Z290A1 ?_
  refine nextTicket rootN16C4Z290A5 ?_
  refine nextTicket rootN16C4Z290A8 ?_
  refine nextTicket rootN16C4Z2A1 ?_
  refine nextTicket rootN16C4Z32770A15 ?_
  refine nextTicket rootN16C4Z32770A1 ?_
  refine nextTicket rootN16C4Z32771A0 ?_
  refine nextTicket rootN16C4Z32771A15 ?_
  refine nextTicket rootN16C4Z32771A1 ?_
  refine nextTicket rootN16C4Z33026A15 ?_
  refine nextTicket rootN16C4Z33026A1 ?_
  refine nextTicket rootN16C4Z33026A8 ?_
  refine nextTicket rootN16C4Z34818A11 ?_
  refine nextTicket rootN16C4Z34818A15 ?_
  refine nextTicket rootN16C4Z34818A1 ?_
  refine nextTicket rootN16C4Z34819A0 ?_
  refine nextTicket rootN16C4Z34819A11 ?_
  refine nextTicket rootN16C4Z34819A15 ?_
  refine nextTicket rootN16C4Z34819A1 ?_
  refine nextTicket rootN16C4Z34A1 ?_
  refine nextTicket rootN16C4Z34A5 ?_
  refine nextTicket rootN16C4Z35A0 ?_
  refine nextTicket rootN16C4Z35A1 ?_
  refine nextTicket rootN16C4Z35A5 ?_
  refine nextTicket rootN16C4Z386A1 ?_
  refine nextTicket rootN16C4Z386A7 ?_
  refine nextTicket rootN16C4Z386A8 ?_
  refine nextTicket rootN16C4Z392A3 ?_
  refine nextTicket rootN16C4Z392A7 ?_
  refine nextTicket rootN16C4Z392A8 ?_
  refine nextTicket rootN16C4Z3A0 ?_
  refine nextTicket rootN16C4Z3A1 ?_
  refine nextTicket rootN16C4Z49154A14 ?_
  refine nextTicket rootN16C4Z49154A15 ?_
  refine nextTicket rootN16C4Z49154A1 ?_
  refine nextTicket rootN16C4Z49155A0 ?_
  refine nextTicket rootN16C4Z49155A14 ?_
  refine nextTicket rootN16C4Z49155A15 ?_
  refine nextTicket rootN16C4Z49155A1 ?_
  refine nextTicket rootN16C4Z50A1 ?_
  refine nextTicket rootN16C4Z50A4 ?_
  refine nextTicket rootN16C4Z50A5 ?_
  refine nextTicket rootN16C4Z64A6 ?_
  refine nextTicket rootN16C4Z65A0 ?_
  refine nextTicket rootN16C4Z65A6 ?_
  refine nextTicket rootN16C4Z66A1 ?_
  refine nextTicket rootN16C4Z66A6 ?_
  refine nextTicket rootN16C4Z67A0 ?_
  refine nextTicket rootN16C4Z67A1 ?_
  refine nextTicket rootN16C4Z67A6 ?_
  refine nextTicket rootN16C4Z72A3 ?_
  refine nextTicket rootN16C4Z72A6 ?_
  refine nextTicket rootN16C4Z73A0 ?_
  refine nextTicket rootN16C4Z73A3 ?_
  refine nextTicket rootN16C4Z73A6 ?_
  refine nextTicket rootN16C4Z80A4 ?_
  refine nextTicket rootN16C4Z80A6 ?_
  refine nextTicket rootN16C4Z82A1 ?_
  refine nextTicket rootN16C4Z82A4 ?_
  refine nextTicket rootN16C4Z82A6 ?_
  refine nextTicket rootN16C4Z88A3 ?_
  refine nextTicket rootN16C4Z88A4 ?_
  refine nextTicket rootN16C4Z88A6 ?_
  refine nextTicket rootN16C4Z8A3 ?_
  refine nextTicket rootN16C4Z98A1 ?_
  refine nextTicket rootN16C4Z98A5 ?_
  refine nextTicket rootN16C4Z98A6 ?_
  refine nextTicket rootN16C4Z99A0 ?_
  refine nextTicket rootN16C4Z99A1 ?_
  refine nextTicket rootN16C4Z99A5 ?_
  refine nextTicket rootN16C4Z99A6 ?_
  refine nextTicket rootN16C4Z9A0 ?_
  refine nextTicket rootN16C4Z9A3 ?_
  simp

end Shortcut.W8T.R8General.LB.Three
