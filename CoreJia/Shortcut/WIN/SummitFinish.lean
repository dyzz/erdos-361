module
public import Shortcut.WIN.SummitRoot
public import Skeleton
public import Erdos361Unified.LowerBound
public import Erdos361Unified.Bridges

@[expose] public section


/-! The last composition is isolated because the source bundle contains
the call site in Close361, not the full namespace headers of its bridges. -/
set_option autoImplicit false
namespace Shortcut.WIN.Summit
open Erdos361.Final

open Erdos361.Closure Erdos361.Unified in
theorem finish (hc : CoreJia) (hu : Upper) (hr : Radical) : Erdos361Asymptotic :=
  original_asymptotic_of_cyclic (cyclic hc hu hr)
    Erdos361.Closure.discreteModelBridge candidateLowerBound distinctSumBridge reflectionBridge largeCutoffBridge

end Shortcut.WIN.Summit

#print axioms Shortcut.WIN.Summit.finish
#print axioms Shortcut.WIN.Summit.cyclic
