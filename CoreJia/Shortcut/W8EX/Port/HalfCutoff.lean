module
-- W8EX port: verbatim copy of `CoreJia.HalfCutoff` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PaperInterfaces
public import CoreJia.HalfPeriod

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-!
WORK IN PROGRESS. This module does not prove CoreJia.HalfCutoff.
It is not imported by Assembly and is not counted in the main project's
48-root verification report. The ordinary lower bound and exact grade lift
below are proved; the upper-bound sumset/period argument is still absent.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace Shortcut.W8EX.CoreJia.Half
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract









end Shortcut.W8EX.CoreJia.Half

