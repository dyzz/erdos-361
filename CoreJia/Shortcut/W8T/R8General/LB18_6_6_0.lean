module
public import Shortcut.W8T.R8General.Envelope
public import Shortcut.W8T.R8General.Cut

@[expose] public section

-- Shortcut.W8T.R8General.Cut18_6_6Part0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

private def cs18_6_6_131072 : List Envelope := [
⟨[], [], 3, 3, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 17, 63)]⟩⟩,
⟨[16], [16], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 12 14, 81), (.sub 14 16, 81), (.sub 16 16, 162), (.xw 17, 112), (.vb 17, 171), (.vpair 17 17, 81)]⟩⟩,
⟨[12], [], 3, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 12 14, 81), (.sub 16 16, 81), (.xw 17, 18), (.sub 17 17, 162), (.vb 17, 171), (.vpair 17 17, 81)]⟩⟩]
theorem ok18_6_6_131072 : Settled (fiber 18 6 6 [17]) :=
  capFiber (ds := cs18_6_6_131072) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1, 1024, 1026, 1024, 1]) (by decide +kernel)
private def cs18_6_6_2048 : List Envelope := [
⟨[], [], 3, 3, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 11, 63)]⟩⟩,
⟨[4], [4], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 4 4, 162), (.sub 4 16, 81), (.sub 8 8, 81), (.vb 11, 171), (.vpair 11 11, 81)]⟩⟩,
⟨[12], [], 3, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 5 11, 81), (.sub 9 11, 81), (.sub 11 12, 81), (.sub 11 16, 81), (.vb 11, 171), (.vpair 11 11, 81)]⟩⟩]
theorem ok18_6_6_2048 : Settled (fiber 18 6 6 [11]) :=
  capFiber (ds := cs18_6_6_2048) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1026, 1024, 1, 1]) (by decide +kernel)
private def cs18_6_6_512 : List Envelope := [
⟨[], [], 3, 3, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 9, 63)]⟩⟩,
⟨[7, 16], [], 2, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 1 7, 81), (.sub 5 7, 81), (.xw 7, 12), (.sub 7 12, 81), (.sub 7 16, 81), (.sub 8 16, 81), (.xw 16, 174), (.vb 9, 171), (.vpair 9 9, 81)]⟩⟩,
⟨[4], [4], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 4 4, 243), (.sub 8 8, 81), (.sub 8 16, 81), (.vb 9, 171), (.vpair 9 9, 81)]⟩⟩,
⟨[1], [1], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.xw 1, 18), (.sub 1 1, 243), (.sub 2 2, 81), (.sub 2 4, 81), (.vb 9, 171), (.vpair 9 9, 81)]⟩⟩]
theorem ok18_6_6_512 : Settled (fiber 18 6 6 [9]) :=
  capFiber (ds := cs18_6_6_512) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1025, 1024, 2, 1024, 3]) (by decide +kernel)
private def cs18_6_6_32 : List Envelope := [
⟨[], [], 3, 3, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 5, 63)]⟩⟩,
⟨[10], [10], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 2 10, 81), (.sub 2 12, 81), (.xw 5, 13), (.xw 10, 99), (.sub 10 10, 162), (.vb 5, 171), (.vpair 5 5, 81)]⟩⟩,
⟨[12], [], 3, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 5 5, 81), (.sub 5 9, 81), (.sub 5 10, 81), (.sub 12 15, 81), (.vb 5, 171), (.vpair 5 5, 81)]⟩⟩]
theorem ok18_6_6_32 : Settled (fiber 18 6 6 [5]) :=
  capFiber (ds := cs18_6_6_32) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1, 1024, 1026, 1024, 1]) (by decide +kernel)
private def cs18_6_6_1 : List Envelope := [
⟨[], [], 3, 3, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 0, 63)]⟩⟩,
⟨[13], [13], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 8 8, 81), (.sub 8 16, 81), (.xw 13, 18), (.sub 13 13, 243), (.vb 0, 171), (.vpair 0 0, 81)]⟩⟩,
⟨[1], [1], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.xw 1, 18), (.sub 1 1, 243), (.sub 2 2, 81), (.sub 2 4, 81), (.vb 0, 171), (.vpair 0 0, 81)]⟩⟩,
⟨[7, 16], [], 2, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 1 7, 81), (.sub 5 7, 81), (.sub 7 12, 81), (.sub 7 16, 81), (.sub 8 16, 81), (.xw 16, 106), (.vb 0, 171), (.vpair 0 0, 81)]⟩⟩,
⟨[5, 11, 17], [], 1, 4, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 5 11, 162), (.sub 8 16, 81), (.sub 9 17, 81), (.sub 11 16, 81), (.xw 17, 106), (.vb 0, 171), (.vpair 0 0, 81)]⟩⟩,
⟨[7], [7], 3, 3, ⟨28, [(.bm1, 279), (.bm2, 360), (.xw 7, 18), (.sub 7 7, 162), (.sub 7 10, 81), (.sub 7 17, 81), (.sub 14 14, 81), (.vb 0, 171), (.vpair 0 0, 81)]⟩⟩]
theorem ok18_6_6_1 : Settled (fiber 18 6 6 [0]) :=
  capFiber (ds := cs18_6_6_1) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1027, 1024, 1027, 1024, 1024, 1024, 1024, 1028, 1024, 1, 1024, 1024, 1024, 1024, 1, 1024, 5, 1024, 1, 1024, 1024, 1024, 2, 1024, 1024, 2, 1024, 2, 1024, 1]) (by decide +kernel)
private def cs18_6_6_131073 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 0, 63), (.vb 17, 63)]⟩⟩,
⟨[16], [16], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 10 16, 81), (.sub 12 16, 81), (.sub 14 16, 81), (.sub 16 16, 81), (.vb 0, 252), (.vb 17, 171), (.vpair 17 17, 81)]⟩⟩,
⟨[1], [1], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 1 1, 162), (.sub 1 2, 81), (.sub 1 3, 81), (.sub 2 4, 81), (.vb 0, 171), (.vpair 0 0, 81), (.vb 17, 252)]⟩⟩,
⟨[1, 16], [1, 16], 2, 2, ⟨70, [(.bm1, 675), (.bm2, 1080), (.sub 1 1, 459), (.sub 2 2, 153), (.sub 2 4, 153), (.sub 10 16, 252), (.sub 14 14, 252), (.sub 16 16, 504), (.vb 0, 477), (.vpair 0 0, 153), (.vb 17, 378), (.vpair 17 17, 252)]⟩⟩]
theorem ok18_6_6_131073 : Settled (fiber 18 6 6 [0, 17]) :=
  capFiber (ds := cs18_6_6_131073) (ids := [1024, 1, 2, 3]) (by decide +kernel)
private def cs18_6_6_2049 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 0, 63), (.vb 11, 63)]⟩⟩,
⟨[7], [7], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 3 3, 81), (.sub 7 7, 162), (.sub 7 14, 162), (.vb 0, 171), (.vpair 0 0, 81), (.vb 11, 252)]⟩⟩,
⟨[4], [4], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 4 4, 162), (.sub 4 16, 81), (.sub 8 8, 81), (.vb 0, 252), (.vb 11, 171), (.vpair 11 11, 81)]⟩⟩,
⟨[4, 7], [4, 7], 2, 2, ⟨70, [(.bm1, 675), (.bm2, 1080), (.sub 3 3, 153), (.sub 4 4, 252), (.sub 4 8, 252), (.sub 4 12, 252), (.sub 4 16, 252), (.sub 7 7, 306), (.sub 7 14, 306), (.vb 0, 477), (.vpair 0 0, 153), (.vb 11, 378), (.vpair 11 11, 252)]⟩⟩]
theorem ok18_6_6_2049 : Settled (fiber 18 6 6 [0, 11]) :=
  capFiber (ds := cs18_6_6_2049) (ids := [1024, 1, 2, 3]) (by decide +kernel)
private def cs18_6_6_33 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 72), (.bm2, 72), (.vb 0, 63), (.vb 5, 63)]⟩⟩,
⟨[13], [13], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 3 3, 81), (.sub 8 13, 162), (.sub 13 13, 162), (.vb 0, 171), (.vpair 0 0, 81), (.vb 5, 252)]⟩⟩,
⟨[10], [10], 2, 2, ⟨28, [(.bm1, 279), (.bm2, 360), (.sub 2 10, 81), (.sub 2 12, 81), (.sub 10 10, 162), (.vb 0, 252), (.vb 5, 171), (.vpair 5 5, 81)]⟩⟩,
⟨[10, 13], [10, 13], 2, 2, ⟨70, [(.bm1, 675), (.bm2, 1080), (.sub 2 10, 252), (.sub 3 13, 153), (.sub 4 10, 252), (.sub 8 13, 153), (.sub 10 10, 252), (.sub 10 12, 252), (.sub 11 13, 153), (.sub 13 13, 153), (.sub 13 16, 153), (.vb 0, 477), (.vpair 0 0, 153), (.vb 5, 378), (.vpair 5 5, 252)]⟩⟩]
theorem ok18_6_6_33 : Settled (fiber 18 6 6 [0, 5]) :=
  capFiber (ds := cs18_6_6_33) (ids := [1024, 1, 2, 3]) (by decide +kernel)

end Shortcut.W8T.R8General.LB
end

-- Shortcut.W8T.R8General.LB18_6_6_0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

theorem fronts18_6_6 : fronts 18 6 6 = [[17], [11], [9], [5], [0], [0, 17], [0, 11], [0, 5]] := by
  rw [frontReduction (by decide) (by decide)]
  decide +kernel
theorem cover18_6_6 : ∀ Z ∈ fronts 18 6 6, Settled (fiber 18 6 6 Z) := by
  rw [fronts18_6_6]
  refine allCons ok18_6_6_131072 ?_
  refine allCons ok18_6_6_2048 ?_
  refine allCons ok18_6_6_512 ?_
  refine allCons ok18_6_6_32 ?_
  refine allCons ok18_6_6_1 ?_
  refine allCons ok18_6_6_131073 ?_
  refine allCons ok18_6_6_2049 ?_
  refine allCons ok18_6_6_33 ?_
  exact allNil

end Shortcut.W8T.R8General.LB
end
