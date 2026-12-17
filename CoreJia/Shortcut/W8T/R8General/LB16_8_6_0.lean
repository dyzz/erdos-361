module
public import Shortcut.W8T.R8General.Envelope
public import Shortcut.W8T.R8General.Cut

@[expose] public section

-- Shortcut.W8T.R8General.Cut16_8_6Part0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

private def cs16_8_6_32768 : List Envelope := [
⟨[15], [15], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 13 13, 117), (.sub 14 15, 234), (.xw 15, 56), (.sub 15 15, 234), (.vb 15, 135), (.vpair 15 15, 117)]⟩⟩]
theorem ok16_8_6_32768 : Settled (fiber 16 8 6 [15]) :=
  capFiber (ds := cs16_8_6_32768) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8192 : List Envelope := [
⟨[13], [13], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 13, 117), (.sub 4 13, 117), (.sub 10 10, 117), (.sub 13 13, 234), (.vb 13, 135), (.vpair 13 13, 117)]⟩⟩]
theorem ok16_8_6_8192 : Settled (fiber 16 8 6 [13]) :=
  capFiber (ds := cs16_8_6_8192) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_2048 : List Envelope := [
⟨[11], [11], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 6 6, 117), (.sub 6 12, 117), (.xw 11, 56), (.sub 11 11, 351), (.vb 11, 135), (.vpair 11 11, 117)]⟩⟩]
theorem ok16_8_6_2048 : Settled (fiber 16 8 6 [11]) :=
  capFiber (ds := cs16_8_6_2048) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_512 : List Envelope := [
⟨[9], [9], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 2 9, 117), (.sub 2 11, 117), (.xw 9, 56), (.sub 9 9, 234), (.sub 9 13, 117), (.vb 9, 135), (.vpair 9 9, 117)]⟩⟩]
theorem ok16_8_6_512 : Settled (fiber 16 8 6 [9]) :=
  capFiber (ds := cs16_8_6_512) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_128 : List Envelope := [
⟨[7], [7], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 3 7, 117), (.sub 5 14, 117), (.xw 7, 72), (.sub 7 7, 234), (.sub 7 14, 117), (.vb 7, 135), (.vpair 7 7, 117)]⟩⟩]
theorem ok16_8_6_128 : Settled (fiber 16 8 6 [7]) :=
  capFiber (ds := cs16_8_6_128) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_32896 : List Envelope := [
⟨[7, 15], [], 2, 4, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 3 7, 99), (.sub 6 13, 99), (.sub 7 15, 99), (.sub 14 15, 99), (.xw 15, 24), (.sub 15 15, 99), (.vb 15, 126), (.vb 7, 27), (.vpair 7 7, 99)]⟩⟩]
theorem ok16_8_6_32896 : Settled (fiber 16 8 6 [7, 15]) :=
  capFiber (ds := cs16_8_6_32896) (ids := [1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_640 : List Envelope := [
⟨[7], [7], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 3 7, 117), (.sub 5 14, 117), (.sub 7 7, 234), (.sub 7 14, 117), (.vb 9, 252), (.vb 7, 135), (.vpair 7 7, 117)]⟩⟩]
theorem ok16_8_6_640 : Settled (fiber 16 8 6 [7, 9]) :=
  capFiber (ds := cs16_8_6_640) (ids := [1024, 1024]) (by decide +kernel)
private def cs16_8_6_32 : List Envelope := [
⟨[5], [5], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 4 5, 117), (.xw 5, 72), (.sub 5 5, 117), (.sub 5 9, 117), (.sub 5 10, 117), (.sub 5 15, 117), (.vb 5, 135), (.vpair 5 5, 117)]⟩⟩]
theorem ok16_8_6_32 : Settled (fiber 16 8 6 [5]) :=
  capFiber (ds := cs16_8_6_32) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8224 : List Envelope := [
⟨[5, 13], [5], 2, 3, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 4 10, 99), (.sub 5 5, 252), (.sub 10 10, 99), (.sub 13 13, 45), (.vb 13, 27), (.vpair 13 13, 99), (.vb 5, 126)]⟩⟩]
theorem ok16_8_6_8224 : Settled (fiber 16 8 6 [5, 13]) :=
  capFiber (ds := cs16_8_6_8224) (ids := [1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_2080 : List Envelope := [
⟨[5], [5], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 4 5, 117), (.sub 5 5, 117), (.sub 5 9, 117), (.sub 5 10, 117), (.sub 5 15, 117), (.vb 11, 252), (.vb 5, 135), (.vpair 5 5, 117)]⟩⟩]
theorem ok16_8_6_2080 : Settled (fiber 16 8 6 [5, 11]) :=
  capFiber (ds := cs16_8_6_2080) (ids := [1024, 1024]) (by decide +kernel)
private def cs16_8_6_8 : List Envelope := [
⟨[3], [3], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 3 3, 234), (.sub 3 6, 234), (.sub 9 9, 117), (.vb 3, 135), (.vpair 3 3, 117)]⟩⟩]
theorem ok16_8_6_8 : Settled (fiber 16 8 6 [3]) :=
  capFiber (ds := cs16_8_6_8) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8200 : List Envelope := [
⟨[13], [13], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 13, 117), (.sub 7 10, 117), (.sub 10 13, 117), (.xw 13, 28), (.sub 13 13, 234), (.vb 3, 252), (.vb 13, 135), (.vpair 13 13, 117)]⟩⟩]
theorem ok16_8_6_8200 : Settled (fiber 16 8 6 [3, 13]) :=
  capFiber (ds := cs16_8_6_8200) (ids := [1024, 1024]) (by decide +kernel)
private def cs16_8_6_2056 : List Envelope := [
⟨[3, 11], [3], 2, 3, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 3 3, 99), (.sub 3 4, 99), (.sub 3 6, 99), (.sub 7 11, 99), (.sub 9 11, 99), (.vb 11, 81), (.vpair 11 11, 45), (.vb 3, 72), (.vpair 3 3, 54)]⟩⟩]
theorem ok16_8_6_2056 : Settled (fiber 16 8 6 [3, 11]) :=
  capFiber (ds := cs16_8_6_2056) (ids := [1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_2 : List Envelope := [
⟨[1], [1], 3, 3, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 1, 117), (.sub 1 2, 117), (.sub 1 3, 117), (.sub 1 4, 117), (.sub 1 5, 117), (.vb 1, 135), (.vpair 1 1, 117)]⟩⟩]
theorem ok16_8_6_2 : Settled (fiber 16 8 6 [1]) :=
  capFiber (ds := cs16_8_6_2) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_32770 : List Envelope := [
⟨[15], [15], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 11 15, 117), (.sub 12 15, 117), (.sub 13 15, 117), (.sub 14 15, 117), (.sub 15 15, 117), (.vb 1, 252), (.vb 15, 135), (.vpair 15 15, 117)]⟩⟩]
theorem ok16_8_6_32770 : Settled (fiber 16 8 6 [1, 15]) :=
  capFiber (ds := cs16_8_6_32770) (ids := [1024, 1024]) (by decide +kernel)
private def cs16_8_6_514 : List Envelope := [
⟨[1, 9], [9], 2, 3, ⟨14, [(.bm1, 117), (.bm2, 216), (.xw 1, 56), (.sub 1 9, 99), (.sub 1 10, 99), (.sub 2 4, 99), (.sub 9 9, 99), (.sub 9 11, 99), (.vb 1, 81), (.vpair 1 1, 45), (.vb 9, 72), (.vpair 9 9, 54)]⟩⟩]
theorem ok16_8_6_514 : Settled (fiber 16 8 6 [1, 9]) :=
  capFiber (ds := cs16_8_6_514) (ids := [1024, 1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_1 : List Envelope := [
⟨[], [], 2, 2, ⟨7, [(.bm1, 54), (.bm2, 54), (.vb 0, 63)]⟩⟩,
⟨[7], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 7 7, 36), (.sub 10 14, 9), (.sub 12 14, 9), (.sub 14 14, 9), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[5], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 5 5, 27), (.sub 5 10, 18), (.sub 9 15, 9), (.sub 10 15, 9), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[13], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 1 10, 9), (.sub 7 10, 9), (.sub 10 13, 9), (.sub 11 13, 9), (.sub 13 13, 27), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[3, 11], [], 1, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 2 6, 9), (.sub 3 11, 18), (.sub 6 12, 9), (.sub 11 11, 18), (.sub 14 14, 9), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[15], [], 2, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 11 13, 9), (.sub 12 15, 9), (.sub 13 15, 9), (.sub 14 15, 18), (.sub 15 15, 18), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩,
⟨[1, 9], [], 1, 3, ⟨7, [(.bm1, 63), (.bm2, 72), (.sub 1 2, 9), (.sub 1 9, 9), (.sub 1 10, 9), (.sub 1 14, 9), (.sub 3 11, 9), (.sub 9 9, 9), (.sub 9 15, 9), (.vb 0, 54), (.vpair 0 0, 9)]⟩⟩]
theorem ok16_8_6_1 : Settled (fiber 16 8 6 [0]) :=
  capFiber (ds := cs16_8_6_1) (ids := [1024, 1024, 1024, 1024, 1024, 1024, 1025, 1025, 1024, 1026, 1026, 1024, 1027, 1028, 1024, 1029, 1030]) (by decide +kernel)
private def cs16_8_6_32769 : List Envelope := [
⟨[15], [15], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 11 15, 117), (.sub 12 15, 117), (.sub 13 15, 117), (.sub 14 15, 117), (.sub 15 15, 117), (.vb 0, 252), (.vb 15, 135), (.vpair 15 15, 117)]⟩⟩]
theorem ok16_8_6_32769 : Settled (fiber 16 8 6 [0, 15]) :=
  capFiber (ds := cs16_8_6_32769) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8193 : List Envelope := [
⟨[13], [13], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 4 10, 117), (.sub 7 13, 117), (.sub 10 13, 117), (.sub 13 13, 234), (.vb 0, 252), (.vb 13, 135), (.vpair 13 13, 117)]⟩⟩]
theorem ok16_8_6_8193 : Settled (fiber 16 8 6 [0, 13]) :=
  capFiber (ds := cs16_8_6_8193) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_2049 : List Envelope := [
⟨[11], [11], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 11, 117), (.sub 6 11, 117), (.sub 7 11, 117), (.sub 11 11, 117), (.sub 11 12, 117), (.vb 0, 252), (.vb 11, 135), (.vpair 11 11, 117)]⟩⟩]
theorem ok16_8_6_2049 : Settled (fiber 16 8 6 [0, 11]) :=
  capFiber (ds := cs16_8_6_2049) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_513 : List Envelope := [
⟨[9], [9], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 2 9, 117), (.sub 2 11, 117), (.sub 9 9, 234), (.sub 9 13, 117), (.vb 0, 252), (.vb 9, 135), (.vpair 9 9, 117)]⟩⟩]
theorem ok16_8_6_513 : Settled (fiber 16 8 6 [0, 9]) :=
  capFiber (ds := cs16_8_6_513) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_129 : List Envelope := [
⟨[7], [7], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 5 5, 117), (.sub 7 7, 234), (.sub 7 14, 234), (.vb 0, 252), (.vb 7, 135), (.vpair 7 7, 117)]⟩⟩]
theorem ok16_8_6_129 : Settled (fiber 16 8 6 [0, 7]) :=
  capFiber (ds := cs16_8_6_129) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_32897 : List Envelope := [
⟨[7, 15], [], 1, 3, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 3 7, 99), (.sub 5 14, 99), (.sub 7 14, 99), (.sub 15 15, 198), (.vb 0, 126), (.vb 15, 126), (.vb 7, 27), (.vpair 7 7, 99)]⟩⟩]
theorem ok16_8_6_32897 : Settled (fiber 16 8 6 [0, 7, 15]) :=
  capFiber (ds := cs16_8_6_32897) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_641 : List Envelope := [
⟨[7, 9], [9], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 2 9, 63), (.sub 2 11, 63), (.sub 3 7, 36), (.sub 5 14, 36), (.sub 7 7, 72), (.sub 7 14, 36), (.sub 9 9, 126), (.sub 9 13, 63), (.vb 0, 126), (.vb 9, 63), (.vpair 9 9, 63), (.vb 7, 90), (.vpair 7 7, 36)]⟩⟩]
theorem ok16_8_6_641 : Settled (fiber 16 8 6 [0, 7, 9]) :=
  capFiber (ds := cs16_8_6_641) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_33 : List Envelope := [
⟨[5], [5], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 4 5, 117), (.sub 5 5, 117), (.sub 5 9, 117), (.sub 5 10, 117), (.sub 5 15, 117), (.vb 0, 252), (.vb 5, 135), (.vpair 5 5, 117)]⟩⟩]
theorem ok16_8_6_33 : Settled (fiber 16 8 6 [0, 5]) :=
  capFiber (ds := cs16_8_6_33) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8225 : List Envelope := [
⟨[5, 13], [5], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 2 5, 99), (.sub 2 7, 99), (.sub 5 9, 99), (.sub 5 13, 198), (.vb 0, 126), (.vb 13, 81), (.vpair 13 13, 45), (.vb 5, 72), (.vpair 5 5, 54)]⟩⟩]
theorem ok16_8_6_8225 : Settled (fiber 16 8 6 [0, 5, 13]) :=
  capFiber (ds := cs16_8_6_8225) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_2081 : List Envelope := [
⟨[5, 11], [5], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 1 11, 36), (.sub 5 5, 126), (.sub 5 10, 126), (.sub 6 11, 36), (.sub 7 11, 36), (.sub 11 11, 36), (.sub 11 12, 36), (.sub 15 15, 63), (.vb 0, 126), (.vb 11, 90), (.vpair 11 11, 36), (.vb 5, 63), (.vpair 5 5, 63)]⟩⟩]
theorem ok16_8_6_2081 : Settled (fiber 16 8 6 [0, 5, 11]) :=
  capFiber (ds := cs16_8_6_2081) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_9 : List Envelope := [
⟨[3], [3], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 3 3, 234), (.sub 3 6, 234), (.sub 9 9, 117), (.vb 0, 252), (.vb 3, 135), (.vpair 3 3, 117)]⟩⟩]
theorem ok16_8_6_9 : Settled (fiber 16 8 6 [0, 3]) :=
  capFiber (ds := cs16_8_6_9) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_8201 : List Envelope := [
⟨[3, 13], [13], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 1 13, 63), (.sub 3 3, 72), (.sub 3 6, 36), (.sub 3 15, 36), (.sub 6 9, 36), (.sub 7 10, 63), (.sub 10 13, 63), (.sub 13 13, 126), (.vb 0, 126), (.vb 3, 90), (.vpair 3 3, 36), (.vb 13, 63), (.vpair 13 13, 63)]⟩⟩]
theorem ok16_8_6_8201 : Settled (fiber 16 8 6 [0, 3, 13]) :=
  capFiber (ds := cs16_8_6_8201) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_2057 : List Envelope := [
⟨[3, 11], [], 1, 3, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 1 11, 99), (.sub 3 3, 99), (.sub 6 11, 99), (.sub 7 11, 99), (.sub 11 12, 99), (.vb 0, 126), (.vb 11, 126), (.vb 3, 27), (.vpair 3 3, 99)]⟩⟩]
theorem ok16_8_6_2057 : Settled (fiber 16 8 6 [0, 3, 11]) :=
  capFiber (ds := cs16_8_6_2057) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_3 : List Envelope := [
⟨[1], [1], 2, 2, ⟨28, [(.bm1, 243), (.bm2, 360), (.sub 1 1, 234), (.sub 1 2, 234), (.sub 3 3, 117), (.vb 0, 252), (.vb 1, 135), (.vpair 1 1, 117)]⟩⟩]
theorem ok16_8_6_3 : Settled (fiber 16 8 6 [0, 1]) :=
  capFiber (ds := cs16_8_6_3) (ids := [1024, 1024, 1024]) (by decide +kernel)
private def cs16_8_6_32771 : List Envelope := [
⟨[1, 15], [15], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 1 1, 108), (.sub 2 2, 36), (.sub 2 4, 36), (.sub 13 13, 63), (.sub 14 15, 126), (.sub 15 15, 126), (.vb 0, 126), (.vb 1, 90), (.vpair 1 1, 36), (.vb 15, 63), (.vpair 15 15, 63)]⟩⟩]
theorem ok16_8_6_32771 : Settled (fiber 16 8 6 [0, 1, 15]) :=
  capFiber (ds := cs16_8_6_32771) (ids := [1024]) (by decide +kernel)
private def cs16_8_6_515 : List Envelope := [
⟨[1, 9], [1], 1, 2, ⟨14, [(.bm1, 117), (.bm2, 216), (.sub 1 1, 252), (.sub 2 2, 54), (.sub 2 4, 54), (.sub 2 9, 45), (.sub 2 11, 45), (.sub 9 13, 45), (.vb 0, 126), (.vb 1, 126), (.vb 9, 27), (.vpair 9 9, 99)]⟩⟩]
theorem ok16_8_6_515 : Settled (fiber 16 8 6 [0, 1, 9]) :=
  capFiber (ds := cs16_8_6_515) (ids := [1024]) (by decide +kernel)

end Shortcut.W8T.R8General.LB
end

-- Shortcut.W8T.R8General.LB16_8_6_0
section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

theorem fronts16_8_6 : fronts 16 8 6 = [[15], [13], [11], [9], [7], [7, 15], [7, 9], [5], [5, 13], [5, 11], [3], [3, 13], [3, 11], [1], [1, 15], [1, 9], [0], [0, 15], [0, 13], [0, 11], [0, 9], [0, 7], [0, 7, 15], [0, 7, 9], [0, 5], [0, 5, 13], [0, 5, 11], [0, 3], [0, 3, 13], [0, 3, 11], [0, 1], [0, 1, 15], [0, 1, 9]] := by
  rw [frontReduction (by decide) (by decide)]
  decide +kernel
theorem cover16_8_6 : ∀ Z ∈ fronts 16 8 6, Settled (fiber 16 8 6 Z) := by
  rw [fronts16_8_6]
  refine allCons ok16_8_6_32768 ?_
  refine allCons ok16_8_6_8192 ?_
  refine allCons ok16_8_6_2048 ?_
  refine allCons ok16_8_6_512 ?_
  refine allCons ok16_8_6_128 ?_
  refine allCons ok16_8_6_32896 ?_
  refine allCons ok16_8_6_640 ?_
  refine allCons ok16_8_6_32 ?_
  refine allCons ok16_8_6_8224 ?_
  refine allCons ok16_8_6_2080 ?_
  refine allCons ok16_8_6_8 ?_
  refine allCons ok16_8_6_8200 ?_
  refine allCons ok16_8_6_2056 ?_
  refine allCons ok16_8_6_2 ?_
  refine allCons ok16_8_6_32770 ?_
  refine allCons ok16_8_6_514 ?_
  refine allCons ok16_8_6_1 ?_
  refine allCons ok16_8_6_32769 ?_
  refine allCons ok16_8_6_8193 ?_
  refine allCons ok16_8_6_2049 ?_
  refine allCons ok16_8_6_513 ?_
  refine allCons ok16_8_6_129 ?_
  refine allCons ok16_8_6_32897 ?_
  refine allCons ok16_8_6_641 ?_
  refine allCons ok16_8_6_33 ?_
  refine allCons ok16_8_6_8225 ?_
  refine allCons ok16_8_6_2081 ?_
  refine allCons ok16_8_6_9 ?_
  refine allCons ok16_8_6_8201 ?_
  refine allCons ok16_8_6_2057 ?_
  refine allCons ok16_8_6_3 ?_
  refine allCons ok16_8_6_32771 ?_
  refine allCons ok16_8_6_515 ?_
  exact allNil

end Shortcut.W8T.R8General.LB
end
