module
public import Shortcut.WIN.SummitFinish
public import Shortcut.WIN.UpperGlue
public import Shortcut.W8ASM.Assembly

@[expose] public section


/-! # P10: the WIN root, conditional only on `Radical` (the ordinary §8 window for radical targets)

`Shortcut.W8ASM.original : Erdos361.Final.CoreJia` (the integrated short §8, for the unit-prime branch 5.5(ii)), `Upper` from W8UP (P1). -/

set_option autoImplicit false
namespace Shortcut.WIN
open Erdos361.Final

theorem erdos361_of_radical (hr : Summit.Radical) : Erdos361Asymptotic :=
  Summit.finish Shortcut.W8ASM.original Summit.upper hr

end Shortcut.WIN

#print axioms Shortcut.WIN.erdos361_of_radical
