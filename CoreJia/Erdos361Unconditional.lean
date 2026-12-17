module
public import Shortcut.WIN.Close
public import CJNativeAxioms

@[expose] public section


/-! The unconditional Erdős #361 theorem (main agent, 2026-12-13; WIN cut 2026-12-16).
`Shortcut.WIN.erdos361_window` = `Shortcut.WIN.Summit.finish Shortcut.W8ASM.original Summit.upper radical`:
the unit-prime branch 5.5(ii) uses `Shortcut.W8ASM.original : Erdos361.Final.CoreJia` (the short proof of §8),
the upper window `Summit.upper` comes from W8UP's `upper_window`, and the ordinary §8 window for radical
targets (`Summit.Radical`) is the E361_Window route (`Shortcut.WIN.radical`). It replaces
`Shortcut.N4W.erdos361_final_of_groups180_short Shortcut.W8ASM.original` (the E361 §5–7 assembly). -/

theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic :=
  Shortcut.WIN.erdos361_window

run_cmd Erdos361.Final.requireOnlyStandard ``Shortcut.W8ASM.original
run_cmd Erdos361.Final.requireOnlyStandard ``Erdos361.Final.erdos361_unconditional
#print axioms Shortcut.W8ASM.original
#print axioms Erdos361.Final.erdos361_unconditional
