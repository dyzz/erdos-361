module
public import Shortcut.W8T.R8General.Envelope
public import Shortcut.W8T.R8General.Cut

@[expose] public section

-- Shortcut.W8T.R8General.Cut16_4_6Part0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

private def cs16_4_6_32768 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 15, 63)]⟩⟩,
⟨[10], [], 3, 2, ⟨28, [(.bm1, 249), (.bm2, 312), (.sub 8 14, 63), (.sub 9 15, 63), (.xw 10, 273), (.sub 10 15, 63), (.sub 15 15, 63), (.vb 15, 189), (.vpair 15 15, 63)]⟩⟩,
⟨[1], [], 2, 2, ⟨28, [(.bm1, 255), (.bm2, 264), (.xw 1, 282), (.sub 1 1, 18), (.sub 1 2, 9), (.sub 1 3, 9), (.sub 2 4, 9), (.vb 15, 243), (.vpair 15 15, 9)]⟩⟩,
⟨[14], [14], 3, 2, ⟨14, [(.bm1, 123), (.bm2, 168), (.sub 8 14, 45), (.sub 12 12, 45), (.xw 14, 27), (.sub 14 14, 90), (.vb 15, 81), (.vpair 15 15, 45)]⟩⟩]
theorem ok16_4_6_32768 : Settled (fiber 16 4 6 [15]) :=
  capFiber (ds := cs16_4_6_32768) (ids := [1024, 1024, 1024, 1024, 1025, 1024, 1635272706, 1024, 3, 1025, 8334928776192, 8334928776193, 1635272706, 3]) (by decide +kernel)
private def cs16_4_6_2048 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 11, 63)]⟩⟩,
⟨[2], [], 3, 2, ⟨28, [(.bm1, 249), (.bm2, 312), (.sub 2 11, 63), (.sub 6 8, 63), (.xw 11, 126), (.sub 11 11, 63), (.sub 11 13, 63), (.vb 11, 189), (.vpair 11 11, 63)]⟩⟩,
⟨[5], [], 2, 2, ⟨28, [(.bm1, 255), (.bm2, 264), (.sub 5 5, 18), (.sub 5 9, 9), (.sub 5 10, 9), (.sub 10 15, 9), (.vb 11, 243), (.vpair 11 11, 9)]⟩⟩,
⟨[6], [6], 3, 2, ⟨14, [(.bm1, 123), (.bm2, 168), (.sub 2 12, 45), (.xw 6, 27), (.sub 6 6, 90), (.sub 6 12, 45), (.vb 11, 81), (.vpair 11 11, 45)]⟩⟩]
theorem ok16_4_6_2048 : Settled (fiber 16 4 6 [11]) :=
  capFiber (ds := cs16_4_6_2048) (ids := [1024, 1024, 1024, 1024, 8142800898, 1024, 1025, 1024, 6206770383872, 3, 8142800898, 3, 1025, 6206770383873]) (by decide +kernel)
private def cs16_4_6_256 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 8, 63)]⟩⟩]
theorem ok16_4_6_256 : Settled (fiber 16 4 6 [8]) :=
  capFiber (ds := cs16_4_6_256) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 7323012374203392, 567537704111104, 2819270878694400, 5071004053277696]) (by decide +kernel)
private def cs16_4_6_128 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 7, 63)]⟩⟩,
⟨[10], [], 3, 2, ⟨28, [(.bm1, 249), (.bm2, 312), (.sub 1 7, 63), (.sub 7 7, 63), (.sub 7 10, 63), (.sub 8 14, 63), (.xw 10, 273), (.vb 7, 189), (.vpair 7 7, 63)]⟩⟩,
⟨[9], [], 2, 2, ⟨28, [(.bm1, 255), (.bm2, 264), (.sub 2 9, 18), (.sub 9 9, 18), (.sub 11 11, 9), (.vb 7, 243), (.vpair 7 7, 9)]⟩⟩,
⟨[14], [14], 3, 2, ⟨14, [(.bm1, 123), (.bm2, 168), (.xw 7, 28), (.sub 8 14, 45), (.sub 12 12, 45), (.sub 14 14, 90), (.vb 7, 81), (.vpair 7 7, 45)]⟩⟩]
theorem ok16_4_6_128 : Settled (fiber 16 4 6 [7]) :=
  capFiber (ds := cs16_4_6_128) (ids := [1024, 1024, 1024, 1024, 1025, 1024, 6060394498, 1024, 3, 4078611991552, 1025, 4078611991553, 6060394498, 3]) (by decide +kernel)
private def cs16_4_6_8 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 3, 63)]⟩⟩,
⟨[2], [], 3, 2, ⟨28, [(.bm1, 249), (.bm2, 312), (.sub 2 3, 63), (.sub 3 5, 63), (.sub 3 8, 63), (.sub 3 11, 63), (.vb 3, 189), (.vpair 3 3, 63)]⟩⟩,
⟨[13], [], 2, 2, ⟨28, [(.bm1, 255), (.bm2, 264), (.sub 1 13, 9), (.sub 4 13, 9), (.sub 10 10, 9), (.xw 13, 282), (.sub 13 13, 18), (.vb 3, 243), (.vpair 3 3, 9)]⟩⟩,
⟨[6], [6], 3, 2, ⟨14, [(.bm1, 123), (.bm2, 168), (.sub 2 12, 45), (.xw 3, 1), (.xw 6, 27), (.sub 6 6, 90), (.sub 6 12, 45), (.vb 3, 81), (.vpair 3 3, 45)]⟩⟩]
theorem ok16_4_6_8 : Settled (fiber 16 4 6 [3]) :=
  capFiber (ds := cs16_4_6_8) (ids := [1024, 1024, 1024, 3977988098, 1024, 1024, 1025, 1024, 3977988098, 3, 3, 1025, 1666985757696, 1666985757697]) (by decide +kernel)
private def cs16_4_6_1 : List Envelope := [
⟨[], [], 3, 1, ⟨7, [(.bm1, 60), (.bm2, 60), (.vb 0, 63)]⟩⟩,
⟨[14], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 8 12, 9), (.sub 12 12, 9), (.sub 14 14, 27), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[6], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 2 6, 9), (.sub 6 6, 9), (.sub 6 8, 9), (.sub 6 12, 9), (.sub 6 14, 9), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩]
theorem ok16_4_6_1 : Settled (fiber 16 4 6 [0]) :=
  capFiber (ds := cs16_4_6_1) (ids := [1024, 1024, 1024, 1025, 1024, 1024, 7459351811984384, 703877141892096, 1024, 1025, 2938035847154688, 1024, 1026, 1024, 5119471144455168, 1026]) (by decide +kernel)
private def cs16_4_6_32769 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 7 15, 9), (.sub 8 15, 9), (.sub 9 15, 9), (.sub 11 14, 9), (.sub 12 15, 9), (.sub 13 15, 9), (.sub 14 15, 9), (.sub 15 15, 18), (.vb 0, 63), (.vb 15, 54), (.vpair 15 15, 9)]⟩⟩,
⟨[14], [14], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 8 14, 117), (.sub 9 15, 81), (.sub 12 12, 36), (.sub 12 13, 81), (.sub 14 14, 153), (.sub 14 15, 81), (.vb 0, 252), (.vb 15, 135), (.vpair 15 15, 117)]⟩⟩]
theorem ok16_4_6_32769 : Settled (fiber 16 4 6 [0, 15]) :=
  capFiber (ds := cs16_4_6_32769) (ids := [1024, 1]) (by decide +kernel)
private def cs16_4_6_2049 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 1 1, 9), (.sub 2 11, 9), (.sub 3 11, 9), (.sub 6 11, 18), (.sub 8 11, 9), (.sub 11 11, 18), (.sub 11 13, 9), (.vb 0, 63), (.vb 11, 54), (.vpair 11 11, 9)]⟩⟩,
⟨[6], [6], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 11, 81), (.sub 2 6, 117), (.sub 6 6, 36), (.sub 6 8, 117), (.sub 6 11, 81), (.sub 6 12, 117), (.vb 0, 252), (.vb 11, 135), (.vpair 11 11, 117)]⟩⟩]
theorem ok16_4_6_2049 : Settled (fiber 16 4 6 [0, 11]) :=
  capFiber (ds := cs16_4_6_2049) (ids := [1024, 1]) (by decide +kernel)
private def cs16_4_6_129 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 3 7, 9), (.sub 5 7, 9), (.sub 5 14, 9), (.sub 7 7, 27), (.sub 7 14, 18), (.sub 10 12, 9), (.vb 0, 63), (.vb 7, 54), (.vpair 7 7, 9)]⟩⟩,
⟨[14], [14], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 3 12, 81), (.sub 7 12, 81), (.sub 7 15, 81), (.sub 8 14, 36), (.sub 12 12, 36), (.sub 14 14, 234), (.vb 0, 252), (.vb 7, 135), (.vpair 7 7, 117)]⟩⟩]
theorem ok16_4_6_129 : Settled (fiber 16 4 6 [0, 7]) :=
  capFiber (ds := cs16_4_6_129) (ids := [1024, 1]) (by decide +kernel)
private def cs16_4_6_9 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 3 3, 18), (.sub 3 6, 18), (.sub 3 9, 18), (.sub 3 11, 9), (.sub 3 12, 9), (.sub 12 15, 9), (.vb 0, 63), (.vb 3, 54), (.vpair 3 3, 9)]⟩⟩,
⟨[6], [6], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 2 12, 81), (.sub 3 6, 162), (.sub 6 6, 153), (.sub 6 8, 36), (.sub 9 9, 81), (.sub 12 12, 36), (.vb 0, 252), (.vb 3, 135), (.vpair 3 3, 117)]⟩⟩]
theorem ok16_4_6_9 : Settled (fiber 16 4 6 [0, 3]) :=
  capFiber (ds := cs16_4_6_9) (ids := [1024, 1]) (by decide +kernel)

end Shortcut.W8T.R8General.LB
end

-- Shortcut.W8T.R8General.LB16_4_6_0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

theorem fronts16_4_6 : fronts 16 4 6 = [[15], [11], [8], [7], [3], [0], [0, 15], [0, 11], [0, 7], [0, 3]] := by
  rw [frontReduction (by decide) (by decide)]
  decide +kernel
theorem cover16_4_6 : ∀ Z ∈ fronts 16 4 6, Settled (fiber 16 4 6 Z) := by
  rw [fronts16_4_6]
  refine allCons ok16_4_6_32768 ?_
  refine allCons ok16_4_6_2048 ?_
  refine allCons ok16_4_6_256 ?_
  refine allCons ok16_4_6_128 ?_
  refine allCons ok16_4_6_8 ?_
  refine allCons ok16_4_6_1 ?_
  refine allCons ok16_4_6_32769 ?_
  refine allCons ok16_4_6_2049 ?_
  refine allCons ok16_4_6_129 ?_
  refine allCons ok16_4_6_9 ?_
  exact allNil

end Shortcut.W8T.R8General.LB
end
