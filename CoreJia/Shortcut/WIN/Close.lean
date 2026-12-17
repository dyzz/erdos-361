module
public import Shortcut.WIN.RootLow
public import Shortcut.WIN.LowCutWin

@[expose] public section


/-! # The WIN root without hypotheses

`Summit.finish Shortcut.W8ASM.original Summit.upper radical`:
* `Shortcut.W8ASM.original : Erdos361.Final.CoreJia` (integrated short §8) — used only by the unit-prime branch 5.5(ii);
* `Summit.upper` (8.72 upper window, W8UP `upper_window`);
* `radical` = the ordinary §8 window (E361_Window), endpoint `d = 1/3` by W8UP `upper_window`. -/

set_option autoImplicit false
namespace Shortcut.WIN
open Erdos361.Final

theorem radical : Summit.Radical := radical_of_third thirdEndpoint

theorem erdos361_window : Erdos361Asymptotic := erdos361_of_radical radical

end Shortcut.WIN

#print axioms Shortcut.WIN.radical
#print axioms Shortcut.WIN.erdos361_window
