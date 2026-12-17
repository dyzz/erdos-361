module
public import Shortcut.W8LOW.W8.Data25_5
public import Shortcut.W8LOW.W8.Anchor
public import Shortcut.W8LOW.W8.Verify25_5P0
public import Shortcut.W8LOW.W8.Verify25_5P10
public import Shortcut.W8LOW.W8.Verify25_5P12

@[expose] public section

-- Shortcut.W8LOW.W8.Verify25_5P11
section
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.W8.Cut
private def w25_5A194B0 : List Anchor := [
⟨4, [0, 1, 6, 7], 3, 12, [(1, .bud 4), (5, .bud 6), (2, .sub 1 1), (2, .sub 1 2), (2, .sub 6 6), (2, .sub 6 12), (2, .uz 1 1), (2, .uz 6 6), (3, .f2 0), (3, .f2 1), (3, .f2 6), (3, .f2 7)]⟩]
theorem p25_5A194B0 : paid 25 5 [1, 6, 7] (grow (safe 25 5 [1, 6, 7]) [0, 1, 6, 7] [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A194B0) (ids := [0, 0, 0]) (by decide +kernel)
private def w25_5A8386B0 : List Anchor := [
⟨4, [0, 1, 6, 7, 13], 2, 120, [(1, .bud 4), (55, .bud 6), (20, .sub 1 1), (20, .sub 1 2), (24, .sub 6 6), (24, .sub 6 12), (10, .sub 7 7), (10, .sub 7 14), (10, .sub 7 21), (30, .uz 1 1), (6, .ub 6), (24, .uz 6 6), (30, .f2 0), (30, .f2 1), (30, .f2 6), (30, .f2 7), (30, .f2 13)]⟩]
theorem p25_5A8386B0 : paid 25 5 [1, 6, 7, 13] (grow (safe 25 5 [1, 6, 7, 13]) [0, 1, 6, 7, 13] [2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A8386B0) (ids := [0]) (by decide +kernel)
private def w25_5A532674B0 : List Anchor := [
⟨4, [0, 1, 6, 7, 13, 19], 1, 1620, [(750, .bud 6), (426, .sub 1 1), (256, .sub 1 2), (170, .sub 2 14), (324, .sub 6 6), (324, .sub 6 12), (170, .sub 7 7), (149, .ub 1), (256, .uz 1 1), (81, .ub 6), (324, .uz 6 6), (170, .uz 7 7), (220, .ua 7 7), (250, .ua 7 13), (250, .ua 13 7), (405, .f2 0), (405, .f2 1), (405, .f2 19), (405, .f2 6), (405, .f2 7), (235, .ba 13), (405, .f2 13)]⟩]
theorem p25_5A532674B0 : paid 25 5 [1, 6, 7, 13, 19] (grow (safe 25 5 [1, 6, 7, 13, 19]) [0, 1, 6, 7, 13, 19] [2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A532674B0) (ids := [0]) (by decide +kernel)
private def w25_5A524482B0 : List Anchor := [
⟨4, [0, 1, 6, 7, 19], 2, 120, [(1, .bud 4), (55, .bud 6), (20, .sub 1 1), (20, .sub 1 2), (24, .sub 6 6), (24, .sub 6 12), (20, .sub 7 7), (10, .sub 14 14), (30, .uz 1 1), (6, .ub 6), (24, .uz 6 6), (30, .f2 0), (30, .f2 1), (30, .f2 19), (30, .f2 6), (30, .f2 7)]⟩]
theorem p25_5A524482B0 : paid 25 5 [1, 6, 7, 19] (grow (safe 25 5 [1, 6, 7, 19]) [0, 1, 6, 7, 19] [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A524482B0) (ids := [0]) (by decide +kernel)
private def w25_5A2114B0 : List Anchor := [
⟨4, [0, 1, 6, 11, 21], 5, 840, [(204, .bud 3), (370, .bud 6), (84, .sub 1 1), (154, .sub 1 7), (98, .sub 1 17), (140, .sub 2 21), (280, .sub 6 11), (182, .sub 6 17), (56, .sub 6 21), (154, .sub 11 21), (98, .uz 1 11), (322, .uz 1 6), (7, .ub 11), (154, .uz 11 11), (49, .ub 6), (210, .f2 0), (210, .f2 1), (210, .f2 6), (210, .f2 11), (210, .f2 21), (70, .ba 21)]⟩,
⟨4, [0, 1, 6, 11], 5, 420, [(48, .bud 3), (190, .bud 6), (210, .sub 1 11), (28, .sub 6 6), (238, .sub 6 12), (210, .uz 1 11), (42, .ub 6), (28, .uz 6 6), (105, .f2 0), (105, .f2 1), (105, .f2 6), (105, .f2 11)]⟩]
theorem p25_5A2114B0 : paid 25 5 [1, 6, 11] (grow (safe 25 5 [1, 6, 11]) [0, 1, 6, 11] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A2114B0) (ids := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]) (by decide +kernel)
private def w25_5A67650B0 : List Anchor := [
⟨4, [0, 1, 6, 11, 16], 5, 560, [(208, .bud 3), (240, .bud 6), (14, .sub 1 1), (14, .sub 1 2), (196, .sub 1 6), (84, .sub 1 16), (84, .sub 6 17), (350, .sub 7 11), (154, .sub 16 16), (56, .ub 16), (84, .uz 16 16), (21, .ub 1), (14, .uz 1 1), (210, .uz 1 11), (35, .ub 11), (140, .uz 6 6), (140, .f2 0), (140, .f2 1), (140, .f2 6), (140, .f2 11), (140, .f2 16)]⟩]
theorem p25_5A67650B0 : paid 25 5 [1, 6, 11, 16] (grow (safe 25 5 [1, 6, 11, 16]) [0, 1, 6, 11, 16] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(16, 11, 1, 1)]) (ws := w25_5A67650B0) (ids := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)
private def w25_5A2164802B0 : List Anchor := [
⟨4, [0, 1, 6, 11, 16, 21], 4, 48, [(24, .bud 3), (20, .bud 6), (6, .sub 1 2), (7, .sub 1 12), (11, .sub 1 16), (9, .sub 6 6), (6, .sub 6 21), (18, .sub 7 11), (18, .sub 11 21), (2, .sub 12 16), (11, .sub 16 17), (12, .uz 1 11), (7, .uz 1 16), (11, .uz 6 16), (8, .uz 6 21), (6, .ub 11), (6, .uz 16 21), (12, .f2 0), (12, .f2 1), (12, .f2 6), (12, .f2 11), (12, .f2 16), (12, .f2 21)]⟩]
theorem p25_5A2164802B0 : paid 25 5 [1, 6, 11, 16, 21] (grow (safe 25 5 [1, 6, 11, 16, 21]) [0, 1, 6, 11, 16, 21] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24]) :=
  quickAnchor (qs := [(21, 6, 1, 1)]) (ws := w25_5A2164802B0) (ids := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)
private def w25_5A8258B0 : List Anchor := [
⟨4, [0, 1, 6, 13], 3, 12, [(1, .bud 4), (5, .bud 6), (2, .sub 1 1), (2, .sub 1 2), (2, .sub 6 6), (2, .sub 6 12), (2, .uz 1 1), (2, .uz 6 6), (3, .f2 0), (3, .f2 1), (3, .f2 6), (3, .f2 13)]⟩]
theorem p25_5A8258B0 : paid 25 5 [1, 6, 13] (grow (safe 25 5 [1, 6, 13]) [0, 1, 6, 13] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A8258B0) (ids := [0]) (by decide +kernel)
private def w25_5A532546B0 : List Anchor := [
⟨4, [0, 1, 6, 13, 19], 2, 420, [(17, .bud 4), (185, .bud 6), (84, .sub 1 1), (84, .sub 1 2), (84, .sub 6 6), (84, .sub 6 12), (21, .ub 1), (84, .uz 1 1), (90, .ua 19 13), (21, .ub 6), (84, .uz 6 6), (105, .f2 0), (105, .f2 1), (105, .f2 19), (105, .f2 6), (105, .f2 13)]⟩]
theorem p25_5A532546B0 : paid 25 5 [1, 6, 13, 19] (grow (safe 25 5 [1, 6, 13, 19]) [0, 1, 6, 13, 19] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A532546B0) (ids := [0]) (by decide +kernel)
private def w25_5A65602B0 : List Anchor := [
⟨4, [0, 1, 6, 11, 16, 21], 4, 840, [(204, .bud 3), (370, .bud 6), (35, .sub 1 1), (350, .sub 1 16), (35, .sub 2 21), (119, .sub 6 11), (413, .sub 6 17), (70, .sub 11 12), (56, .sub 11 17), (70, .sub 16 21), (210, .uz 16 16), (56, .uz 1 1), (308, .uz 1 6), (56, .ub 6), (210, .f2 0), (210, .f2 1), (210, .f2 6), (210, .f2 11), (175, .ba 11), (210, .f2 16), (210, .f2 21), (315, .ba 21)]⟩,
⟨4, [0, 1, 6, 16], 5, 420, [(48, .bud 3), (190, .bud 6), (238, .sub 1 22), (238, .sub 6 16), (14, .ub 16), (91, .uz 16 16), (14, .ub 1), (147, .uz 1 6), (14, .ub 6), (105, .f2 0), (105, .f2 1), (105, .f2 6), (105, .f2 16)]⟩]
theorem p25_5A65602B0 : paid 25 5 [1, 6, 16] (grow (safe 25 5 [1, 6, 16]) [0, 1, 6, 16] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A65602B0) (ids := [1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0]) (by decide +kernel)
private def w25_5A524354B0 : List Anchor := [
⟨4, [0, 1, 6, 19], 3, 12, [(1, .bud 4), (5, .bud 6), (2, .sub 1 1), (2, .sub 1 2), (2, .sub 6 6), (2, .sub 6 12), (2, .uz 1 1), (2, .uz 6 6), (3, .f2 0), (3, .f2 1), (3, .f2 19), (3, .f2 6)]⟩]
theorem p25_5A524354B0 : paid 25 5 [1, 6, 19] (grow (safe 25 5 [1, 6, 19]) [0, 1, 6, 19] [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A524354B0) (ids := [0, 0]) (by decide +kernel)
private def w25_5A4226B0 : List Witness := [
]
theorem p25_5A4226B0 : paid 25 5 [1, 7, 12] (grow (safe 25 5 [1, 7, 12]) [0, 1, 7, 12] [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  pay (ws := w25_5A4226B0) (by decide +kernel)
private def w25_5A12418B0 : List Witness := [
]
theorem p25_5A12418B0 : paid 25 5 [1, 7, 12, 13] (grow (safe 25 5 [1, 7, 12, 13]) [0, 1, 7, 12, 13] [2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  pay (ws := w25_5A12418B0) (by decide +kernel)
private def w25_5A8322B0 : List Anchor := [
⟨4, [0, 1, 6, 7, 13, 20, 24], 3, 280, [(50, .bud 3), (125, .bud 6), (35, .sub 1 2), (49, .sub 1 13), (56, .sub 1 14), (70, .sub 5 24), (70, .sub 6 24), (28, .sub 7 7), (70, .sub 7 15), (14, .sub 7 20), (21, .sub 13 14), (14, .sub 20 20), (35, .uz 1 1), (70, .uz 1 7), (70, .uz 13 13), (70, .ua 7 13), (70, .f2 0), (70, .f2 1), (70, .f2 6), (70, .ba 6), (70, .f2 7), (70, .f2 13), (70, .f2 20), (98, .ba 20), (70, .f2 24)]⟩,
⟨4, [0, 1, 7, 12, 13, 18, 24], 2, 1500, [(53, .bud 4), (665, .bud 6), (252, .sub 1 1), (252, .sub 1 2), (240, .sub 7 7), (240, .sub 12 17), (120, .sub 14 14), (240, .sub 18 24), (3, .ub 1), (372, .uz 1 1), (240, .uz 13 13), (270, .ua 13 7), (750, .ua 7 13), (375, .f2 0), (375, .f2 1), (375, .f2 7), (375, .f2 12), (510, .ba 12), (375, .f2 13), (375, .f2 18), (510, .ba 18), (375, .f2 24), (510, .ba 24)]⟩,
⟨4, [0, 1, 7, 13, 18], 4, 1500, [(53, .bud 4), (665, .bud 6), (252, .sub 1 1), (252, .sub 1 2), (120, .sub 7 7), (120, .sub 7 14), (120, .sub 7 21), (240, .sub 11 18), (240, .sub 18 18), (3, .ub 1), (372, .uz 1 1), (240, .uz 13 13), (270, .ua 13 7), (750, .ua 7 13), (375, .f2 0), (375, .f2 1), (375, .f2 7), (375, .f2 13), (375, .f2 18), (30, .ba 18)]⟩,
⟨4, [0, 1, 7, 13, 17], 3, 1020, [(157, .bud 4), (385, .bud 6), (198, .sub 1 1), (198, .sub 1 2), (30, .sub 7 17), (30, .sub 17 24), (42, .ub 1), (198, .uz 1 1), (30, .uz 1 13), (480, .ua 13 7), (510, .ua 7 13), (255, .f2 0), (255, .f2 1), (255, .f2 17), (450, .ba 17), (255, .f2 7), (255, .f2 13)]⟩,
⟨4, [0, 1, 7, 12, 13, 20, 24], 1, 1380, [(214, .bud 4), (520, .bud 6), (261, .sub 1 1), (276, .sub 1 2), (15, .sub 7 20), (15, .sub 12 23), (15, .sub 13 15), (15, .sub 20 20), (15, .sub 24 24), (54, .ub 1), (291, .uz 1 1), (675, .ua 13 7), (15, .uz 7 13), (675, .ua 7 13), (345, .f2 0), (345, .f2 1), (345, .f2 20), (645, .ba 20), (345, .f2 7), (345, .f2 24), (660, .ba 24), (345, .f2 12), (675, .ba 12), (345, .f2 13)]⟩,
⟨4, [0, 1, 6, 7, 13, 24], 2, 3000, [(457, .bud 4), (1135, .bud 6), (588, .sub 1 1), (588, .sub 1 2), (60, .sub 5 24), (60, .sub 6 24), (60, .sub 7 7), (30, .sub 14 14), (132, .ub 1), (618, .uz 1 1), (60, .uz 13 13), (1380, .ua 13 7), (1500, .ua 7 13), (750, .f2 0), (750, .f2 1), (750, .f2 6), (1440, .ba 6), (750, .f2 7), (750, .f2 24), (1380, .ba 24), (750, .f2 13)]⟩,
⟨4, [0, 1, 7, 13, 20], 3, 1380, [(214, .bud 4), (520, .bud 6), (246, .sub 1 1), (276, .sub 1 2), (30, .sub 7 20), (30, .sub 8 20), (30, .sub 13 20), (39, .ub 1), (306, .uz 1 1), (690, .ua 13 7), (15, .ub 7), (660, .ua 7 13), (345, .f2 0), (345, .f2 1), (345, .f2 20), (600, .ba 20), (345, .f2 7), (345, .f2 13)]⟩,
⟨4, [0, 1, 7, 13], 3, 168, [(23, .bud 4), (65, .bud 6), (28, .sub 1 1), (28, .sub 1 2), (28, .sub 7 7), (14, .sub 14 14), (42, .uz 1 1), (28, .ua 7 7), (32, .ua 7 13), (42, .f2 0), (42, .f2 1), (42, .f2 7), (42, .f2 13)]⟩]
theorem p25_5A8322B0 : paid 25 5 [1, 7, 13] (grow (safe 25 5 [1, 7, 13]) [0, 1, 7, 13] [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A8322B0) (ids := [6, 6, 2, 2, 2, 2, 3, 3, 3, 3, 4, 7, 6, 4, 1, 2, 1, 2, 1, 2, 1, 0, 5, 6, 0, 2, 2, 0, 2, 2, 2, 0, 3, 3, 3, 5, 6, 0, 7, 5, 6, 0, 2, 1, 2, 0, 2, 1, 2, 0]) (by decide +kernel)
private def w25_5A532610B0 : List Anchor := [
⟨4, [0, 1, 7, 12, 13, 18, 19], 2, 1200, [(37, .bud 4), (535, .bud 6), (264, .sub 1 1), (72, .sub 1 15), (48, .sub 2 2), (108, .sub 2 19), (60, .sub 2 21), (72, .sub 7 8), (72, .sub 7 13), (48, .sub 7 21), (270, .sub 12 12), (72, .sub 13 20), (270, .sub 18 24), (48, .uz 1 1), (12, .uz 1 13), (492, .ua 1 19), (270, .uz 19 19), (12, .ub 13), (60, .uz 13 19), (48, .uz 13 13), (408, .ua 13 7), (60, .uz 7 7), (480, .ua 7 13), (300, .f2 0), (300, .f2 1), (300, .f2 7), (300, .f2 12), (60, .ba 12), (300, .f2 13), (300, .f2 18), (330, .ba 18), (300, .f2 19)]⟩,
⟨4, [0, 1, 6, 7, 13, 18, 19], 1, 300, [(43, .bud 4), (115, .bud 6), (42, .sub 1 13), (42, .sub 1 14), (30, .sub 6 11), (42, .sub 7 15), (18, .sub 7 19), (30, .sub 13 19), (30, .sub 18 18), (3, .ub 1), (42, .uz 1 7), (102, .ua 1 19), (30, .uz 19 19), (90, .ua 19 1), (15, .ub 13), (120, .ua 13 7), (108, .ua 7 13), (75, .f2 0), (75, .f2 1), (75, .f2 18), (90, .ba 18), (75, .f2 19), (75, .f2 6), (120, .ba 6), (75, .f2 7), (75, .f2 13)]⟩,
⟨4, [0, 1, 7, 13, 19, 20], 2, 204, [(26, .bud 4), (80, .bud 6), (33, .sub 2 2), (36, .sub 7 13), (66, .sub 7 20), (21, .sub 8 8), (42, .sub 13 20), (102, .ua 1 19), (102, .ua 19 1), (18, .ub 13), (33, .uz 13 13), (21, .uz 7 7), (60, .ua 7 13), (51, .f2 0), (51, .f2 1), (51, .f2 19), (51, .f2 20), (30, .ba 20), (51, .f2 7), (51, .f2 13)]⟩,
⟨4, [0, 1, 7, 13, 19], 2, 120, [(19, .bud 4), (45, .bud 6), (2, .sub 1 1), (22, .sub 1 2), (2, .sub 1 3), (8, .sub 1 13), (4, .sub 1 14), (20, .sub 1 19), (20, .sub 7 20), (4, .sub 14 15), (20, .uz 1 1), (20, .ua 1 19), (6, .uz 13 13), (48, .ua 13 7), (4, .ub 7), (52, .ua 7 13), (30, .f2 0), (30, .f2 1), (30, .f2 19), (30, .f2 7), (30, .f2 13)]⟩]
theorem p25_5A532610B0 : paid 25 5 [1, 7, 13, 19] (grow (safe 25 5 [1, 7, 13, 19]) [0, 1, 7, 13, 19] [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A532610B0) (ids := [2, 2, 0, 0, 2, 1, 1, 3, 2, 0, 0]) (by decide +kernel)
private def w25_5A131202B0 : List Anchor := [
⟨4, [0, 1, 7, 17], 3, 12, [(1, .bud 4), (5, .bud 6), (1, .sub 7 7), (1, .sub 7 14), (3, .sub 7 17), (3, .sub 17 24), (1, .uz 17 17), (3, .uz 7 7), (3, .f2 0), (3, .f2 1), (3, .f2 17), (3, .f2 7)]⟩]
theorem p25_5A131202B0 : paid 25 5 [1, 7, 17] (grow (safe 25 5 [1, 7, 17]) [0, 1, 7, 17] [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A131202B0) (ids := [0]) (by decide +kernel)
private def w25_5A524418B0 : List Anchor := [
⟨4, [0, 1, 7, 19, 24], 4, 2380, [(74, .bud 3), (1095, .bud 6), (154, .sub 1 1), (154, .sub 1 2), (1190, .sub 1 7), (595, .sub 8 8), (420, .sub 19 23), (420, .sub 24 24), (231, .ub 1), (154, .uz 1 1), (420, .ua 1 19), (420, .uz 19 19), (350, .ua 19 19), (595, .uz 7 7), (595, .f2 0), (595, .f2 1), (595, .f2 7), (595, .f2 19), (595, .f2 24), (350, .ba 24)]⟩,
⟨4, [0, 1, 7, 19, 20], 4, 120, [(1, .bud 4), (55, .bud 6), (18, .sub 1 1), (12, .sub 1 2), (24, .sub 1 20), (6, .sub 2 14), (30, .sub 7 7), (12, .sub 14 14), (24, .sub 20 21), (6, .ub 1), (24, .uz 1 1), (60, .ua 19 19), (30, .uz 7 7), (30, .f2 0), (30, .f2 1), (30, .f2 7), (30, .f2 19), (30, .f2 20), (12, .ba 20)]⟩,
⟨4, [0, 1, 7, 19], 4, 240, [(29, .bud 4), (95, .bud 6), (42, .sub 1 1), (36, .sub 1 2), (6, .sub 2 14), (30, .sub 7 7), (24, .sub 7 14), (24, .sub 7 21), (60, .uz 1 1), (120, .ua 19 19), (24, .ub 7), (6, .uz 7 7), (60, .ua 7 7), (60, .f2 0), (60, .f2 1), (60, .f2 19), (60, .f2 7)]⟩]
theorem p25_5A524418B0 : paid 25 5 [1, 7, 19] (grow (safe 25 5 [1, 7, 19]) [0, 1, 7, 19] [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]) :=
  quickAnchor (qs := [(1, 1, 1, 1)]) (ws := w25_5A524418B0) (ids := [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1]) (by decide +kernel)

end Shortcut.W8LOW.W8.Cut
end

-- Shortcut.W8LOW.W8.Check25_5
section
set_option Elab.async false
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.W8.Cut
theorem hits25_5 : coveredBy 25 5 reps25_5 (fronts 25 5 [] (List.range 25)) :=
  (both (i := 0) (both (i := 1) (both (i := 2) (both (i := 3) (both (i := 4) (both (i := 5) (both (i := 6) (both (i := 7) sel25_5A0 sel25_5A1) sel25_5A2) (both (i := 6) sel25_5A3 sel25_5A4)) sel25_5A5) sel25_5A6) sel25_5A7) sel25_5A8) (both (i := 1) (both (i := 2) (both (i := 3) (both (i := 4) (both (i := 5) (both (i := 6) (both (i := 7) (both (i := 8) (both (i := 9) sel25_5A9 sel25_5A10) sel25_5A11) sel25_5A12) sel25_5A13) sel25_5A14) sel25_5A15) sel25_5A16) sel25_5A17) sel25_5A18))
theorem sp25_5A67 : spec 25 5 (toFin 25 [0, 1, 6]) :=
  from_check (Zs := [0, 1, 6]) (by decide +kernel) (by decide +kernel) p25_5A67B0
theorem sp25_5A195 : spec 25 5 (toFin 25 [0, 1, 6, 7]) :=
  from_check (Zs := [0, 1, 6, 7]) (by decide +kernel) (by decide +kernel) p25_5A195B0
theorem sp25_5A8387 : spec 25 5 (toFin 25 [0, 1, 6, 7, 13]) :=
  from_check (Zs := [0, 1, 6, 7, 13]) (by decide +kernel) (by decide +kernel) p25_5A8387B0
theorem sp25_5A532675 : spec 25 5 (toFin 25 [0, 1, 6, 7, 13, 19]) :=
  from_check (Zs := [0, 1, 6, 7, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532675B0
theorem sp25_5A524483 : spec 25 5 (toFin 25 [0, 1, 6, 7, 19]) :=
  from_check (Zs := [0, 1, 6, 7, 19]) (by decide +kernel) (by decide +kernel) p25_5A524483B0
theorem sp25_5A2115 : spec 25 5 (toFin 25 [0, 1, 6, 11]) :=
  from_check (Zs := [0, 1, 6, 11]) (by decide +kernel) (by decide +kernel) p25_5A2115B0
theorem sp25_5A67651 : spec 25 5 (toFin 25 [0, 1, 6, 11, 16]) :=
  from_check (Zs := [0, 1, 6, 11, 16]) (by decide +kernel) (by decide +kernel) p25_5A67651B0
theorem sp25_5A2164803 : spec 25 5 (toFin 25 [0, 1, 6, 11, 16, 21]) :=
  from_check (Zs := [0, 1, 6, 11, 16, 21]) (by decide +kernel) (by decide +kernel) p25_5A2164803B0
theorem sp25_5A8259 : spec 25 5 (toFin 25 [0, 1, 6, 13]) :=
  from_check (Zs := [0, 1, 6, 13]) (by decide +kernel) (by decide +kernel) p25_5A8259B0
theorem sp25_5A532547 : spec 25 5 (toFin 25 [0, 1, 6, 13, 19]) :=
  from_check (Zs := [0, 1, 6, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532547B0
theorem sp25_5A65603 : spec 25 5 (toFin 25 [0, 1, 6, 16]) :=
  from_check (Zs := [0, 1, 6, 16]) (by decide +kernel) (by decide +kernel) p25_5A65603B0
theorem sp25_5A524355 : spec 25 5 (toFin 25 [0, 1, 6, 19]) :=
  from_check (Zs := [0, 1, 6, 19]) (by decide +kernel) (by decide +kernel) p25_5A524355B0
theorem sp25_5A131 : spec 25 5 (toFin 25 [0, 1, 7]) :=
  from_check (Zs := [0, 1, 7]) (by decide +kernel) (by decide +kernel) p25_5A131B0
theorem sp25_5A4227 : spec 25 5 (toFin 25 [0, 1, 7, 12]) :=
  from_check (Zs := [0, 1, 7, 12]) (by decide +kernel) (by decide +kernel) p25_5A4227B0
theorem sp25_5A12419 : spec 25 5 (toFin 25 [0, 1, 7, 12, 13]) :=
  from_check (Zs := [0, 1, 7, 12, 13]) (by decide +kernel) (by decide +kernel) p25_5A12419B0
theorem sp25_5A8323 : spec 25 5 (toFin 25 [0, 1, 7, 13]) :=
  from_check (Zs := [0, 1, 7, 13]) (by decide +kernel) (by decide +kernel) p25_5A8323B0
theorem sp25_5A532611 : spec 25 5 (toFin 25 [0, 1, 7, 13, 19]) :=
  from_check (Zs := [0, 1, 7, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532611B0
theorem sp25_5A131203 : spec 25 5 (toFin 25 [0, 1, 7, 17]) :=
  from_check (Zs := [0, 1, 7, 17]) (by decide +kernel) (by decide +kernel) p25_5A131203B0
theorem sp25_5A524419 : spec 25 5 (toFin 25 [0, 1, 7, 19]) :=
  from_check (Zs := [0, 1, 7, 19]) (by decide +kernel) (by decide +kernel) p25_5A524419B0
theorem sp25_5A259 : spec 25 5 (toFin 25 [0, 1, 8]) :=
  from_check (Zs := [0, 1, 8]) (by decide +kernel) (by decide +kernel) p25_5A259B0
theorem sp25_5A771 : spec 25 5 (toFin 25 [0, 1, 8, 9]) :=
  from_check (Zs := [0, 1, 8, 9]) (by decide +kernel) (by decide +kernel) p25_5A771B0
theorem sp25_5A66307 : spec 25 5 (toFin 25 [0, 1, 8, 9, 16]) :=
  from_check (Zs := [0, 1, 8, 9, 16]) (by decide +kernel) (by decide +kernel) p25_5A66307B0
theorem sp25_5A197379 : spec 25 5 (toFin 25 [0, 1, 8, 9, 16, 17]) :=
  from_check (Zs := [0, 1, 8, 9, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A197379B0
theorem sp25_5A131843 : spec 25 5 (toFin 25 [0, 1, 8, 9, 17]) :=
  from_check (Zs := [0, 1, 8, 9, 17]) (by decide +kernel) (by decide +kernel) p25_5A131843B0
theorem sp25_5A4355 : spec 25 5 (toFin 25 [0, 1, 8, 12]) :=
  from_check (Zs := [0, 1, 8, 12]) (by decide +kernel) (by decide +kernel) p25_5A4355B0
theorem sp25_5A65795 : spec 25 5 (toFin 25 [0, 1, 8, 16]) :=
  from_check (Zs := [0, 1, 8, 16]) (by decide +kernel) (by decide +kernel) p25_5A65795B0
theorem sp25_5A196867 : spec 25 5 (toFin 25 [0, 1, 8, 16, 17]) :=
  from_check (Zs := [0, 1, 8, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A196867B0
theorem sp25_5A131331 : spec 25 5 (toFin 25 [0, 1, 8, 17]) :=
  from_check (Zs := [0, 1, 8, 17]) (by decide +kernel) (by decide +kernel) p25_5A131331B0
theorem sp25_5A524547 : spec 25 5 (toFin 25 [0, 1, 8, 19]) :=
  from_check (Zs := [0, 1, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524547B0
theorem sp25_5A515 : spec 25 5 (toFin 25 [0, 1, 9]) :=
  from_check (Zs := [0, 1, 9]) (by decide +kernel) (by decide +kernel) p25_5A515B0
theorem sp25_5A8707 : spec 25 5 (toFin 25 [0, 1, 9, 13]) :=
  from_check (Zs := [0, 1, 9, 13]) (by decide +kernel) (by decide +kernel) p25_5A8707B0
theorem sp25_5A4203011 : spec 25 5 (toFin 25 [0, 1, 9, 13, 22]) :=
  from_check (Zs := [0, 1, 9, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4203011B0
theorem sp25_5A66051 : spec 25 5 (toFin 25 [0, 1, 9, 16]) :=
  from_check (Zs := [0, 1, 9, 16]) (by decide +kernel) (by decide +kernel) p25_5A66051B0
theorem sp25_5A197123 : spec 25 5 (toFin 25 [0, 1, 9, 16, 17]) :=
  from_check (Zs := [0, 1, 9, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A197123B0
theorem sp25_5A131587 : spec 25 5 (toFin 25 [0, 1, 9, 17]) :=
  from_check (Zs := [0, 1, 9, 17]) (by decide +kernel) (by decide +kernel) p25_5A131587B0
theorem sp25_5A4325891 : spec 25 5 (toFin 25 [0, 1, 9, 17, 22]) :=
  from_check (Zs := [0, 1, 9, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325891B0
theorem sp25_5A16908803 : spec 25 5 (toFin 25 [0, 1, 9, 17, 24]) :=
  from_check (Zs := [0, 1, 9, 17, 24]) (by decide +kernel) (by decide +kernel) p25_5A16908803B0
theorem sp25_5A4194819 : spec 25 5 (toFin 25 [0, 1, 9, 22]) :=
  from_check (Zs := [0, 1, 9, 22]) (by decide +kernel) (by decide +kernel) p25_5A4194819B0
theorem sp25_5A16777731 : spec 25 5 (toFin 25 [0, 1, 9, 24]) :=
  from_check (Zs := [0, 1, 9, 24]) (by decide +kernel) (by decide +kernel) p25_5A16777731B0
theorem sp25_5A2051 : spec 25 5 (toFin 25 [0, 1, 11]) :=
  from_check (Zs := [0, 1, 11]) (by decide +kernel) (by decide +kernel) p25_5A2051B0
theorem sp25_5A6147 : spec 25 5 (toFin 25 [0, 1, 11, 12]) :=
  from_check (Zs := [0, 1, 11, 12]) (by decide +kernel) (by decide +kernel) p25_5A6147B0
theorem sp25_5A4099 : spec 25 5 (toFin 25 [0, 1, 12]) :=
  from_check (Zs := [0, 1, 12]) (by decide +kernel) (by decide +kernel) p25_5A4099B0
theorem sp25_5A12291 : spec 25 5 (toFin 25 [0, 1, 12, 13]) :=
  from_check (Zs := [0, 1, 12, 13]) (by decide +kernel) (by decide +kernel) p25_5A12291B0
theorem sp25_5A4206595 : spec 25 5 (toFin 25 [0, 1, 12, 13, 22]) :=
  from_check (Zs := [0, 1, 12, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4206595B0
theorem sp25_5A8400899 : spec 25 5 (toFin 25 [0, 1, 12, 13, 23]) :=
  from_check (Zs := [0, 1, 12, 13, 23]) (by decide +kernel) (by decide +kernel) p25_5A8400899B0
theorem sp25_5A25178115 : spec 25 5 (toFin 25 [0, 1, 12, 13, 23, 24]) :=
  from_check (Zs := [0, 1, 12, 13, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25178115B0
theorem sp25_5A16789507 : spec 25 5 (toFin 25 [0, 1, 12, 13, 24]) :=
  from_check (Zs := [0, 1, 12, 13, 24]) (by decide +kernel) (by decide +kernel) p25_5A16789507B0
theorem sp25_5A4198403 : spec 25 5 (toFin 25 [0, 1, 12, 22]) :=
  from_check (Zs := [0, 1, 12, 22]) (by decide +kernel) (by decide +kernel) p25_5A4198403B0
theorem sp25_5A8392707 : spec 25 5 (toFin 25 [0, 1, 12, 23]) :=
  from_check (Zs := [0, 1, 12, 23]) (by decide +kernel) (by decide +kernel) p25_5A8392707B0
theorem sp25_5A25169923 : spec 25 5 (toFin 25 [0, 1, 12, 23, 24]) :=
  from_check (Zs := [0, 1, 12, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25169923B0
theorem sp25_5A16781315 : spec 25 5 (toFin 25 [0, 1, 12, 24]) :=
  from_check (Zs := [0, 1, 12, 24]) (by decide +kernel) (by decide +kernel) p25_5A16781315B0
theorem sp25_5A8195 : spec 25 5 (toFin 25 [0, 1, 13]) :=
  from_check (Zs := [0, 1, 13]) (by decide +kernel) (by decide +kernel) (paid_step (i := 2) (paid_step (i := 3) (paid_step (i := 4) (paid_step (i := 5) (paid_step (i := 6) (paid_step (i := 7) p25_5A8195B0 p25_5A8195B1) p25_5A8195B2) p25_5A8195B3) p25_5A8195B4) p25_5A8195B5) p25_5A8195B6)
theorem sp25_5A532483 : spec 25 5 (toFin 25 [0, 1, 13, 19]) :=
  from_check (Zs := [0, 1, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532483B0
theorem sp25_5A4202499 : spec 25 5 (toFin 25 [0, 1, 13, 22]) :=
  from_check (Zs := [0, 1, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4202499B0
theorem sp25_5A20979715 : spec 25 5 (toFin 25 [0, 1, 13, 22, 24]) :=
  from_check (Zs := [0, 1, 13, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A20979715B0
theorem sp25_5A8396803 : spec 25 5 (toFin 25 [0, 1, 13, 23]) :=
  from_check (Zs := [0, 1, 13, 23]) (by decide +kernel) (by decide +kernel) p25_5A8396803B0
theorem sp25_5A25174019 : spec 25 5 (toFin 25 [0, 1, 13, 23, 24]) :=
  from_check (Zs := [0, 1, 13, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25174019B0
theorem sp25_5A16785411 : spec 25 5 (toFin 25 [0, 1, 13, 24]) :=
  from_check (Zs := [0, 1, 13, 24]) (by decide +kernel) (by decide +kernel) p25_5A16785411B0
theorem sp25_5A131075 : spec 25 5 (toFin 25 [0, 1, 17]) :=
  from_check (Zs := [0, 1, 17]) (by decide +kernel) (by decide +kernel) p25_5A131075B0
theorem sp25_5A4325379 : spec 25 5 (toFin 25 [0, 1, 17, 22]) :=
  from_check (Zs := [0, 1, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325379B0
theorem sp25_5A16908291 : spec 25 5 (toFin 25 [0, 1, 17, 24]) :=
  from_check (Zs := [0, 1, 17, 24]) (by decide +kernel) (by decide +kernel) p25_5A16908291B0
theorem sp25_5A524291 : spec 25 5 (toFin 25 [0, 1, 19]) :=
  from_check (Zs := [0, 1, 19]) (by decide +kernel) (by decide +kernel) p25_5A524291B0
theorem sp25_5A4718595 : spec 25 5 (toFin 25 [0, 1, 19, 22]) :=
  from_check (Zs := [0, 1, 19, 22]) (by decide +kernel) (by decide +kernel) p25_5A4718595B0
theorem sp25_5A21495811 : spec 25 5 (toFin 25 [0, 1, 19, 22, 24]) :=
  from_check (Zs := [0, 1, 19, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A21495811B0
theorem sp25_5A17301507 : spec 25 5 (toFin 25 [0, 1, 19, 24]) :=
  from_check (Zs := [0, 1, 19, 24]) (by decide +kernel) (by decide +kernel) p25_5A17301507B0
theorem sp25_5A4194307 : spec 25 5 (toFin 25 [0, 1, 22]) :=
  from_check (Zs := [0, 1, 22]) (by decide +kernel) (by decide +kernel) p25_5A4194307B0
theorem sp25_5A12582915 : spec 25 5 (toFin 25 [0, 1, 22, 23]) :=
  from_check (Zs := [0, 1, 22, 23]) (by decide +kernel) (by decide +kernel) p25_5A12582915B0
theorem sp25_5A29360131 : spec 25 5 (toFin 25 [0, 1, 22, 23, 24]) :=
  from_check (Zs := [0, 1, 22, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A29360131B0
theorem sp25_5A20971523 : spec 25 5 (toFin 25 [0, 1, 22, 24]) :=
  from_check (Zs := [0, 1, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A20971523B0
theorem sp25_5A8388611 : spec 25 5 (toFin 25 [0, 1, 23]) :=
  from_check (Zs := [0, 1, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388611B0
theorem sp25_5A25165827 : spec 25 5 (toFin 25 [0, 1, 23, 24]) :=
  from_check (Zs := [0, 1, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25165827B0
theorem sp25_5A16777219 : spec 25 5 (toFin 25 [0, 1, 24]) :=
  from_check (Zs := [0, 1, 24]) (by decide +kernel) (by decide +kernel) (paid_step (i := 2) (paid_step (i := 3) (paid_step (i := 4) (paid_step (i := 5) (paid_step (i := 6) (paid_step (i := 7) (paid_step (i := 8) (paid_step (i := 9) (paid_step (i := 10) (paid_step (i := 11) p25_5A16777219B0 p25_5A16777219B1) p25_5A16777219B2) p25_5A16777219B3) p25_5A16777219B4) p25_5A16777219B5) p25_5A16777219B6) p25_5A16777219B7) p25_5A16777219B8) p25_5A16777219B9) p25_5A16777219B10)
theorem sp25_5A21 : spec 25 5 (toFin 25 [0, 2, 4]) :=
  from_check (Zs := [0, 2, 4]) (by decide +kernel) (by decide +kernel) (paid_step (i := 1) (paid_step (i := 3) (paid_step (i := 5) (paid_step (i := 6) p25_5A21B0 p25_5A21B1) p25_5A21B2) p25_5A21B3) p25_5A21B4)
theorem sp25_5A149 : spec 25 5 (toFin 25 [0, 2, 4, 7]) :=
  from_check (Zs := [0, 2, 4, 7]) (by decide +kernel) (by decide +kernel) p25_5A149B0
theorem sp25_5A277 : spec 25 5 (toFin 25 [0, 2, 4, 8]) :=
  from_check (Zs := [0, 2, 4, 8]) (by decide +kernel) (by decide +kernel) p25_5A277B0
theorem sp25_5A524565 : spec 25 5 (toFin 25 [0, 2, 4, 8, 19]) :=
  from_check (Zs := [0, 2, 4, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524565B0
theorem sp25_5A8388885 : spec 25 5 (toFin 25 [0, 2, 4, 8, 23]) :=
  from_check (Zs := [0, 2, 4, 8, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388885B0
theorem sp25_5A533 : spec 25 5 (toFin 25 [0, 2, 4, 9]) :=
  from_check (Zs := [0, 2, 4, 9]) (by decide +kernel) (by decide +kernel) p25_5A533B0
theorem sp25_5A524309 : spec 25 5 (toFin 25 [0, 2, 4, 19]) :=
  from_check (Zs := [0, 2, 4, 19]) (by decide +kernel) (by decide +kernel) p25_5A524309B0
theorem sp25_5A8388629 : spec 25 5 (toFin 25 [0, 2, 4, 23]) :=
  from_check (Zs := [0, 2, 4, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388629B0
theorem sp25_5A133 : spec 25 5 (toFin 25 [0, 2, 7]) :=
  from_check (Zs := [0, 2, 7]) (by decide +kernel) (by decide +kernel) p25_5A133B0
theorem sp25_5A4229 : spec 25 5 (toFin 25 [0, 2, 7, 12]) :=
  from_check (Zs := [0, 2, 7, 12]) (by decide +kernel) (by decide +kernel) p25_5A4229B0
theorem sp25_5A135301 : spec 25 5 (toFin 25 [0, 2, 7, 12, 17]) :=
  from_check (Zs := [0, 2, 7, 12, 17]) (by decide +kernel) (by decide +kernel) p25_5A135301B0
theorem sp25_5A4329605 : spec 25 5 (toFin 25 [0, 2, 7, 12, 17, 22]) :=
  from_check (Zs := [0, 2, 7, 12, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4329605B0
theorem sp25_5A131205 : spec 25 5 (toFin 25 [0, 2, 7, 17]) :=
  from_check (Zs := [0, 2, 7, 17]) (by decide +kernel) (by decide +kernel) p25_5A131205B0
theorem sp25_5A262277 : spec 25 5 (toFin 25 [0, 2, 7, 18]) :=
  from_check (Zs := [0, 2, 7, 18]) (by decide +kernel) (by decide +kernel) p25_5A262277B0
theorem sp25_5A261 : spec 25 5 (toFin 25 [0, 2, 8]) :=
  from_check (Zs := [0, 2, 8]) (by decide +kernel) (by decide +kernel) p25_5A261B0
theorem sp25_5A773 : spec 25 5 (toFin 25 [0, 2, 8, 9]) :=
  from_check (Zs := [0, 2, 8, 9]) (by decide +kernel) (by decide +kernel) p25_5A773B0
theorem sp25_5A131333 : spec 25 5 (toFin 25 [0, 2, 8, 17]) :=
  from_check (Zs := [0, 2, 8, 17]) (by decide +kernel) (by decide +kernel) p25_5A131333B0
theorem sp25_5A524549 : spec 25 5 (toFin 25 [0, 2, 8, 19]) :=
  from_check (Zs := [0, 2, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524549B0
theorem sp25_5A8388869 : spec 25 5 (toFin 25 [0, 2, 8, 23]) :=
  from_check (Zs := [0, 2, 8, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388869B0
theorem sp25_5A517 : spec 25 5 (toFin 25 [0, 2, 9]) :=
  from_check (Zs := [0, 2, 9]) (by decide +kernel) (by decide +kernel) p25_5A517B0
theorem sp25_5A262661 : spec 25 5 (toFin 25 [0, 2, 9, 18]) :=
  from_check (Zs := [0, 2, 9, 18]) (by decide +kernel) (by decide +kernel) p25_5A262661B0
theorem sp25_5A4101 : spec 25 5 (toFin 25 [0, 2, 12]) :=
  from_check (Zs := [0, 2, 12]) (by decide +kernel) (by decide +kernel) p25_5A4101B0
theorem sp25_5A262149 : spec 25 5 (toFin 25 [0, 2, 18]) :=
  from_check (Zs := [0, 2, 18]) (by decide +kernel) (by decide +kernel) p25_5A262149B0
theorem sp25_5A8650757 : spec 25 5 (toFin 25 [0, 2, 18, 23]) :=
  from_check (Zs := [0, 2, 18, 23]) (by decide +kernel) (by decide +kernel) p25_5A8650757B0
theorem sp25_5A524293 : spec 25 5 (toFin 25 [0, 2, 19]) :=
  from_check (Zs := [0, 2, 19]) (by decide +kernel) (by decide +kernel) p25_5A524293B0
theorem sp25_5A8388613 : spec 25 5 (toFin 25 [0, 2, 23]) :=
  from_check (Zs := [0, 2, 23]) (by decide +kernel) (by decide +kernel) (paid_step (i := 1) (paid_step (i := 3) (paid_step (i := 4) p25_5A8388613B0 p25_5A8388613B1) p25_5A8388613B2) p25_5A8388613B3)
theorem sp25_5A25 : spec 25 5 (toFin 25 [0, 3, 4]) :=
  from_check (Zs := [0, 3, 4]) (by decide +kernel) (by decide +kernel) p25_5A25B0
theorem sp25_5A281 : spec 25 5 (toFin 25 [0, 3, 4, 8]) :=
  from_check (Zs := [0, 3, 4, 8]) (by decide +kernel) (by decide +kernel) p25_5A281B0
theorem sp25_5A16409 : spec 25 5 (toFin 25 [0, 3, 4, 14]) :=
  from_check (Zs := [0, 3, 4, 14]) (by decide +kernel) (by decide +kernel) p25_5A16409B0
theorem sp25_5A265 : spec 25 5 (toFin 25 [0, 3, 8]) :=
  from_check (Zs := [0, 3, 8]) (by decide +kernel) (by decide +kernel) p25_5A265B0
theorem sp25_5A8457 : spec 25 5 (toFin 25 [0, 3, 8, 13]) :=
  from_check (Zs := [0, 3, 8, 13]) (by decide +kernel) (by decide +kernel) p25_5A8457B0
theorem sp25_5A270601 : spec 25 5 (toFin 25 [0, 3, 8, 13, 18]) :=
  from_check (Zs := [0, 3, 8, 13, 18]) (by decide +kernel) (by decide +kernel) p25_5A270601B0
theorem sp25_5A8659209 : spec 25 5 (toFin 25 [0, 3, 8, 13, 18, 23]) :=
  from_check (Zs := [0, 3, 8, 13, 18, 23]) (by decide +kernel) (by decide +kernel) p25_5A8659209B0
theorem sp25_5A262409 : spec 25 5 (toFin 25 [0, 3, 8, 18]) :=
  from_check (Zs := [0, 3, 8, 18]) (by decide +kernel) (by decide +kernel) p25_5A262409B0
theorem sp25_5A8201 : spec 25 5 (toFin 25 [0, 3, 13]) :=
  from_check (Zs := [0, 3, 13]) (by decide +kernel) (by decide +kernel) p25_5A8201B0
theorem sp25_5A532489 : spec 25 5 (toFin 25 [0, 3, 13, 19]) :=
  from_check (Zs := [0, 3, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532489B0
theorem sp25_5A16393 : spec 25 5 (toFin 25 [0, 3, 14]) :=
  from_check (Zs := [0, 3, 14]) (by decide +kernel) (by decide +kernel) (paid_step (i := 1) (paid_step (i := 2) (paid_step (i := 4) p25_5A16393B0 p25_5A16393B1) p25_5A16393B2) p25_5A16393B3)
theorem sp25_5A524297 : spec 25 5 (toFin 25 [0, 3, 19]) :=
  from_check (Zs := [0, 3, 19]) (by decide +kernel) (by decide +kernel) p25_5A524297B0
theorem sp25_5A529 : spec 25 5 (toFin 25 [0, 4, 9]) :=
  from_check (Zs := [0, 4, 9]) (by decide +kernel) (by decide +kernel) p25_5A529B0
theorem sp25_5A16913 : spec 25 5 (toFin 25 [0, 4, 9, 14]) :=
  from_check (Zs := [0, 4, 9, 14]) (by decide +kernel) (by decide +kernel) p25_5A16913B0
theorem sp25_5A541201 : spec 25 5 (toFin 25 [0, 4, 9, 14, 19]) :=
  from_check (Zs := [0, 4, 9, 14, 19]) (by decide +kernel) (by decide +kernel) p25_5A541201B0
theorem sp25_5A17318417 : spec 25 5 (toFin 25 [0, 4, 9, 14, 19, 24]) :=
  from_check (Zs := [0, 4, 9, 14, 19, 24]) (by decide +kernel) (by decide +kernel) p25_5A17318417B0
theorem sp25_5A524817 : spec 25 5 (toFin 25 [0, 4, 9, 19]) :=
  from_check (Zs := [0, 4, 9, 19]) (by decide +kernel) (by decide +kernel) p25_5A524817B0
theorem sp25_5A16401 : spec 25 5 (toFin 25 [0, 4, 14]) :=
  from_check (Zs := [0, 4, 14]) (by decide +kernel) (by decide +kernel) p25_5A16401B0
theorem sp25_5A98 : spec 25 5 (toFin 25 [1, 5, 6]) :=
  from_check (Zs := [1, 5, 6]) (by decide +kernel) (by decide +kernel) p25_5A98B0
theorem sp25_5A226 : spec 25 5 (toFin 25 [1, 5, 6, 7]) :=
  from_check (Zs := [1, 5, 6, 7]) (by decide +kernel) (by decide +kernel) p25_5A226B0
theorem sp25_5A2146 : spec 25 5 (toFin 25 [1, 5, 6, 11]) :=
  from_check (Zs := [1, 5, 6, 11]) (by decide +kernel) (by decide +kernel) p25_5A2146B0
theorem sp25_5A67682 : spec 25 5 (toFin 25 [1, 5, 6, 11, 16]) :=
  from_check (Zs := [1, 5, 6, 11, 16]) (by decide +kernel) (by decide +kernel) p25_5A67682B0
theorem sp25_5A2164834 : spec 25 5 (toFin 25 [1, 5, 6, 11, 16, 21]) :=
  from_check (Zs := [1, 5, 6, 11, 16, 21]) (by decide +kernel) (by decide +kernel) p25_5A2164834B0
theorem sp25_5A65634 : spec 25 5 (toFin 25 [1, 5, 6, 16]) :=
  from_check (Zs := [1, 5, 6, 16]) (by decide +kernel) (by decide +kernel) p25_5A65634B0
theorem sp25_5A162 : spec 25 5 (toFin 25 [1, 5, 7]) :=
  from_check (Zs := [1, 5, 7]) (by decide +kernel) (by decide +kernel) p25_5A162B0
theorem sp25_5A290 : spec 25 5 (toFin 25 [1, 5, 8]) :=
  from_check (Zs := [1, 5, 8]) (by decide +kernel) (by decide +kernel) p25_5A290B0
theorem sp25_5A546 : spec 25 5 (toFin 25 [1, 5, 9]) :=
  from_check (Zs := [1, 5, 9]) (by decide +kernel) (by decide +kernel) p25_5A546B0
theorem sp25_5A8738 : spec 25 5 (toFin 25 [1, 5, 9, 13]) :=
  from_check (Zs := [1, 5, 9, 13]) (by decide +kernel) (by decide +kernel) p25_5A8738B0
theorem sp25_5A4203042 : spec 25 5 (toFin 25 [1, 5, 9, 13, 22]) :=
  from_check (Zs := [1, 5, 9, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4203042B0
theorem sp25_5A131618 : spec 25 5 (toFin 25 [1, 5, 9, 17]) :=
  from_check (Zs := [1, 5, 9, 17]) (by decide +kernel) (by decide +kernel) p25_5A131618B0
theorem sp25_5A4325922 : spec 25 5 (toFin 25 [1, 5, 9, 17, 22]) :=
  from_check (Zs := [1, 5, 9, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325922B0
theorem sp25_5A4194850 : spec 25 5 (toFin 25 [1, 5, 9, 22]) :=
  from_check (Zs := [1, 5, 9, 22]) (by decide +kernel) (by decide +kernel) p25_5A4194850B0
theorem sp25_5A2082 : spec 25 5 (toFin 25 [1, 5, 11]) :=
  from_check (Zs := [1, 5, 11]) (by decide +kernel) (by decide +kernel) p25_5A2082B0
theorem sp25_5A8226 : spec 25 5 (toFin 25 [1, 5, 13]) :=
  from_check (Zs := [1, 5, 13]) (by decide +kernel) (by decide +kernel) p25_5A8226B0
theorem sp25_5A4202530 : spec 25 5 (toFin 25 [1, 5, 13, 22]) :=
  from_check (Zs := [1, 5, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4202530B0
theorem sp25_5A131106 : spec 25 5 (toFin 25 [1, 5, 17]) :=
  from_check (Zs := [1, 5, 17]) (by decide +kernel) (by decide +kernel) p25_5A131106B0
theorem sp25_5A4325410 : spec 25 5 (toFin 25 [1, 5, 17, 22]) :=
  from_check (Zs := [1, 5, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325410B0
theorem sp25_5A4194338 : spec 25 5 (toFin 25 [1, 5, 22]) :=
  from_check (Zs := [1, 5, 22]) (by decide +kernel) (by decide +kernel) p25_5A4194338B0
theorem sp25_5A194 : spec 25 5 (toFin 25 [1, 6, 7]) :=
  from_check (Zs := [1, 6, 7]) (by decide +kernel) (by decide +kernel) p25_5A194B0
theorem sp25_5A8386 : spec 25 5 (toFin 25 [1, 6, 7, 13]) :=
  from_check (Zs := [1, 6, 7, 13]) (by decide +kernel) (by decide +kernel) p25_5A8386B0
theorem sp25_5A532674 : spec 25 5 (toFin 25 [1, 6, 7, 13, 19]) :=
  from_check (Zs := [1, 6, 7, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532674B0
theorem sp25_5A524482 : spec 25 5 (toFin 25 [1, 6, 7, 19]) :=
  from_check (Zs := [1, 6, 7, 19]) (by decide +kernel) (by decide +kernel) p25_5A524482B0
theorem sp25_5A2114 : spec 25 5 (toFin 25 [1, 6, 11]) :=
  from_check (Zs := [1, 6, 11]) (by decide +kernel) (by decide +kernel) p25_5A2114B0
theorem sp25_5A67650 : spec 25 5 (toFin 25 [1, 6, 11, 16]) :=
  from_check (Zs := [1, 6, 11, 16]) (by decide +kernel) (by decide +kernel) p25_5A67650B0
theorem sp25_5A2164802 : spec 25 5 (toFin 25 [1, 6, 11, 16, 21]) :=
  from_check (Zs := [1, 6, 11, 16, 21]) (by decide +kernel) (by decide +kernel) p25_5A2164802B0
theorem sp25_5A8258 : spec 25 5 (toFin 25 [1, 6, 13]) :=
  from_check (Zs := [1, 6, 13]) (by decide +kernel) (by decide +kernel) p25_5A8258B0
theorem sp25_5A532546 : spec 25 5 (toFin 25 [1, 6, 13, 19]) :=
  from_check (Zs := [1, 6, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532546B0
theorem sp25_5A65602 : spec 25 5 (toFin 25 [1, 6, 16]) :=
  from_check (Zs := [1, 6, 16]) (by decide +kernel) (by decide +kernel) p25_5A65602B0
theorem sp25_5A524354 : spec 25 5 (toFin 25 [1, 6, 19]) :=
  from_check (Zs := [1, 6, 19]) (by decide +kernel) (by decide +kernel) p25_5A524354B0
theorem sp25_5A4226 : spec 25 5 (toFin 25 [1, 7, 12]) :=
  from_check (Zs := [1, 7, 12]) (by decide +kernel) (by decide +kernel) p25_5A4226B0
theorem sp25_5A12418 : spec 25 5 (toFin 25 [1, 7, 12, 13]) :=
  from_check (Zs := [1, 7, 12, 13]) (by decide +kernel) (by decide +kernel) p25_5A12418B0
theorem sp25_5A8322 : spec 25 5 (toFin 25 [1, 7, 13]) :=
  from_check (Zs := [1, 7, 13]) (by decide +kernel) (by decide +kernel) p25_5A8322B0
theorem sp25_5A532610 : spec 25 5 (toFin 25 [1, 7, 13, 19]) :=
  from_check (Zs := [1, 7, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532610B0
theorem sp25_5A131202 : spec 25 5 (toFin 25 [1, 7, 17]) :=
  from_check (Zs := [1, 7, 17]) (by decide +kernel) (by decide +kernel) p25_5A131202B0
theorem sp25_5A524418 : spec 25 5 (toFin 25 [1, 7, 19]) :=
  from_check (Zs := [1, 7, 19]) (by decide +kernel) (by decide +kernel) p25_5A524418B0
theorem sp25_5A770 : spec 25 5 (toFin 25 [1, 8, 9]) :=
  from_check (Zs := [1, 8, 9]) (by decide +kernel) (by decide +kernel) p25_5A770B0
theorem sp25_5A66306 : spec 25 5 (toFin 25 [1, 8, 9, 16]) :=
  from_check (Zs := [1, 8, 9, 16]) (by decide +kernel) (by decide +kernel) p25_5A66306B0
theorem sp25_5A197378 : spec 25 5 (toFin 25 [1, 8, 9, 16, 17]) :=
  from_check (Zs := [1, 8, 9, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A197378B0
theorem sp25_5A131842 : spec 25 5 (toFin 25 [1, 8, 9, 17]) :=
  from_check (Zs := [1, 8, 9, 17]) (by decide +kernel) (by decide +kernel) p25_5A131842B0
theorem sp25_5A4354 : spec 25 5 (toFin 25 [1, 8, 12]) :=
  from_check (Zs := [1, 8, 12]) (by decide +kernel) (by decide +kernel) p25_5A4354B0
theorem sp25_5A65794 : spec 25 5 (toFin 25 [1, 8, 16]) :=
  from_check (Zs := [1, 8, 16]) (by decide +kernel) (by decide +kernel) p25_5A65794B0
theorem sp25_5A196866 : spec 25 5 (toFin 25 [1, 8, 16, 17]) :=
  from_check (Zs := [1, 8, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A196866B0
theorem sp25_5A131330 : spec 25 5 (toFin 25 [1, 8, 17]) :=
  from_check (Zs := [1, 8, 17]) (by decide +kernel) (by decide +kernel) p25_5A131330B0
theorem sp25_5A524546 : spec 25 5 (toFin 25 [1, 8, 19]) :=
  from_check (Zs := [1, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524546B0
theorem sp25_5A8706 : spec 25 5 (toFin 25 [1, 9, 13]) :=
  from_check (Zs := [1, 9, 13]) (by decide +kernel) (by decide +kernel) p25_5A8706B0
theorem sp25_5A4203010 : spec 25 5 (toFin 25 [1, 9, 13, 22]) :=
  from_check (Zs := [1, 9, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4203010B0
theorem sp25_5A66050 : spec 25 5 (toFin 25 [1, 9, 16]) :=
  from_check (Zs := [1, 9, 16]) (by decide +kernel) (by decide +kernel) p25_5A66050B0
theorem sp25_5A197122 : spec 25 5 (toFin 25 [1, 9, 16, 17]) :=
  from_check (Zs := [1, 9, 16, 17]) (by decide +kernel) (by decide +kernel) p25_5A197122B0
theorem sp25_5A131586 : spec 25 5 (toFin 25 [1, 9, 17]) :=
  from_check (Zs := [1, 9, 17]) (by decide +kernel) (by decide +kernel) p25_5A131586B0
theorem sp25_5A4325890 : spec 25 5 (toFin 25 [1, 9, 17, 22]) :=
  from_check (Zs := [1, 9, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325890B0
theorem sp25_5A16908802 : spec 25 5 (toFin 25 [1, 9, 17, 24]) :=
  from_check (Zs := [1, 9, 17, 24]) (by decide +kernel) (by decide +kernel) p25_5A16908802B0
theorem sp25_5A4194818 : spec 25 5 (toFin 25 [1, 9, 22]) :=
  from_check (Zs := [1, 9, 22]) (by decide +kernel) (by decide +kernel) p25_5A4194818B0
theorem sp25_5A16777730 : spec 25 5 (toFin 25 [1, 9, 24]) :=
  from_check (Zs := [1, 9, 24]) (by decide +kernel) (by decide +kernel) p25_5A16777730B0
theorem sp25_5A6146 : spec 25 5 (toFin 25 [1, 11, 12]) :=
  from_check (Zs := [1, 11, 12]) (by decide +kernel) (by decide +kernel) p25_5A6146B0
theorem sp25_5A12290 : spec 25 5 (toFin 25 [1, 12, 13]) :=
  from_check (Zs := [1, 12, 13]) (by decide +kernel) (by decide +kernel) p25_5A12290B0
theorem sp25_5A4206594 : spec 25 5 (toFin 25 [1, 12, 13, 22]) :=
  from_check (Zs := [1, 12, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4206594B0
theorem sp25_5A8400898 : spec 25 5 (toFin 25 [1, 12, 13, 23]) :=
  from_check (Zs := [1, 12, 13, 23]) (by decide +kernel) (by decide +kernel) p25_5A8400898B0
theorem sp25_5A25178114 : spec 25 5 (toFin 25 [1, 12, 13, 23, 24]) :=
  from_check (Zs := [1, 12, 13, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25178114B0
theorem sp25_5A16789506 : spec 25 5 (toFin 25 [1, 12, 13, 24]) :=
  from_check (Zs := [1, 12, 13, 24]) (by decide +kernel) (by decide +kernel) p25_5A16789506B0
theorem sp25_5A4198402 : spec 25 5 (toFin 25 [1, 12, 22]) :=
  from_check (Zs := [1, 12, 22]) (by decide +kernel) (by decide +kernel) p25_5A4198402B0
theorem sp25_5A8392706 : spec 25 5 (toFin 25 [1, 12, 23]) :=
  from_check (Zs := [1, 12, 23]) (by decide +kernel) (by decide +kernel) p25_5A8392706B0
theorem sp25_5A25169922 : spec 25 5 (toFin 25 [1, 12, 23, 24]) :=
  from_check (Zs := [1, 12, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25169922B0
theorem sp25_5A16781314 : spec 25 5 (toFin 25 [1, 12, 24]) :=
  from_check (Zs := [1, 12, 24]) (by decide +kernel) (by decide +kernel) p25_5A16781314B0
theorem sp25_5A532482 : spec 25 5 (toFin 25 [1, 13, 19]) :=
  from_check (Zs := [1, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532482B0
theorem sp25_5A4202498 : spec 25 5 (toFin 25 [1, 13, 22]) :=
  from_check (Zs := [1, 13, 22]) (by decide +kernel) (by decide +kernel) p25_5A4202498B0
theorem sp25_5A20979714 : spec 25 5 (toFin 25 [1, 13, 22, 24]) :=
  from_check (Zs := [1, 13, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A20979714B0
theorem sp25_5A8396802 : spec 25 5 (toFin 25 [1, 13, 23]) :=
  from_check (Zs := [1, 13, 23]) (by decide +kernel) (by decide +kernel) p25_5A8396802B0
theorem sp25_5A25174018 : spec 25 5 (toFin 25 [1, 13, 23, 24]) :=
  from_check (Zs := [1, 13, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25174018B0
theorem sp25_5A16785410 : spec 25 5 (toFin 25 [1, 13, 24]) :=
  from_check (Zs := [1, 13, 24]) (by decide +kernel) (by decide +kernel) p25_5A16785410B0
theorem sp25_5A4325378 : spec 25 5 (toFin 25 [1, 17, 22]) :=
  from_check (Zs := [1, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4325378B0
theorem sp25_5A16908290 : spec 25 5 (toFin 25 [1, 17, 24]) :=
  from_check (Zs := [1, 17, 24]) (by decide +kernel) (by decide +kernel) p25_5A16908290B0
theorem sp25_5A4718594 : spec 25 5 (toFin 25 [1, 19, 22]) :=
  from_check (Zs := [1, 19, 22]) (by decide +kernel) (by decide +kernel) p25_5A4718594B0
theorem sp25_5A21495810 : spec 25 5 (toFin 25 [1, 19, 22, 24]) :=
  from_check (Zs := [1, 19, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A21495810B0
theorem sp25_5A17301506 : spec 25 5 (toFin 25 [1, 19, 24]) :=
  from_check (Zs := [1, 19, 24]) (by decide +kernel) (by decide +kernel) p25_5A17301506B0
theorem sp25_5A12582914 : spec 25 5 (toFin 25 [1, 22, 23]) :=
  from_check (Zs := [1, 22, 23]) (by decide +kernel) (by decide +kernel) p25_5A12582914B0
theorem sp25_5A29360130 : spec 25 5 (toFin 25 [1, 22, 23, 24]) :=
  from_check (Zs := [1, 22, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A29360130B0
theorem sp25_5A20971522 : spec 25 5 (toFin 25 [1, 22, 24]) :=
  from_check (Zs := [1, 22, 24]) (by decide +kernel) (by decide +kernel) p25_5A20971522B0
theorem sp25_5A25165826 : spec 25 5 (toFin 25 [1, 23, 24]) :=
  from_check (Zs := [1, 23, 24]) (by decide +kernel) (by decide +kernel) p25_5A25165826B0
theorem sp25_5A52 : spec 25 5 (toFin 25 [2, 4, 5]) :=
  from_check (Zs := [2, 4, 5]) (by decide +kernel) (by decide +kernel) p25_5A52B0
theorem sp25_5A180 : spec 25 5 (toFin 25 [2, 4, 5, 7]) :=
  from_check (Zs := [2, 4, 5, 7]) (by decide +kernel) (by decide +kernel) p25_5A180B0
theorem sp25_5A308 : spec 25 5 (toFin 25 [2, 4, 5, 8]) :=
  from_check (Zs := [2, 4, 5, 8]) (by decide +kernel) (by decide +kernel) p25_5A308B0
theorem sp25_5A564 : spec 25 5 (toFin 25 [2, 4, 5, 9]) :=
  from_check (Zs := [2, 4, 5, 9]) (by decide +kernel) (by decide +kernel) p25_5A564B0
theorem sp25_5A148 : spec 25 5 (toFin 25 [2, 4, 7]) :=
  from_check (Zs := [2, 4, 7]) (by decide +kernel) (by decide +kernel) p25_5A148B0
theorem sp25_5A276 : spec 25 5 (toFin 25 [2, 4, 8]) :=
  from_check (Zs := [2, 4, 8]) (by decide +kernel) (by decide +kernel) p25_5A276B0
theorem sp25_5A524564 : spec 25 5 (toFin 25 [2, 4, 8, 19]) :=
  from_check (Zs := [2, 4, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524564B0
theorem sp25_5A8388884 : spec 25 5 (toFin 25 [2, 4, 8, 23]) :=
  from_check (Zs := [2, 4, 8, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388884B0
theorem sp25_5A532 : spec 25 5 (toFin 25 [2, 4, 9]) :=
  from_check (Zs := [2, 4, 9]) (by decide +kernel) (by decide +kernel) p25_5A532B0
theorem sp25_5A524308 : spec 25 5 (toFin 25 [2, 4, 19]) :=
  from_check (Zs := [2, 4, 19]) (by decide +kernel) (by decide +kernel) p25_5A524308B0
theorem sp25_5A8388628 : spec 25 5 (toFin 25 [2, 4, 23]) :=
  from_check (Zs := [2, 4, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388628B0
theorem sp25_5A164 : spec 25 5 (toFin 25 [2, 5, 7]) :=
  from_check (Zs := [2, 5, 7]) (by decide +kernel) (by decide +kernel) p25_5A164B0
theorem sp25_5A4260 : spec 25 5 (toFin 25 [2, 5, 7, 12]) :=
  from_check (Zs := [2, 5, 7, 12]) (by decide +kernel) (by decide +kernel) p25_5A4260B0
theorem sp25_5A135332 : spec 25 5 (toFin 25 [2, 5, 7, 12, 17]) :=
  from_check (Zs := [2, 5, 7, 12, 17]) (by decide +kernel) (by decide +kernel) p25_5A135332B0
theorem sp25_5A4329636 : spec 25 5 (toFin 25 [2, 5, 7, 12, 17, 22]) :=
  from_check (Zs := [2, 5, 7, 12, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4329636B0
theorem sp25_5A131236 : spec 25 5 (toFin 25 [2, 5, 7, 17]) :=
  from_check (Zs := [2, 5, 7, 17]) (by decide +kernel) (by decide +kernel) p25_5A131236B0
theorem sp25_5A292 : spec 25 5 (toFin 25 [2, 5, 8]) :=
  from_check (Zs := [2, 5, 8]) (by decide +kernel) (by decide +kernel) p25_5A292B0
theorem sp25_5A524580 : spec 25 5 (toFin 25 [2, 5, 8, 19]) :=
  from_check (Zs := [2, 5, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524580B0
theorem sp25_5A548 : spec 25 5 (toFin 25 [2, 5, 9]) :=
  from_check (Zs := [2, 5, 9]) (by decide +kernel) (by decide +kernel) p25_5A548B0
theorem sp25_5A4132 : spec 25 5 (toFin 25 [2, 5, 12]) :=
  from_check (Zs := [2, 5, 12]) (by decide +kernel) (by decide +kernel) p25_5A4132B0
theorem sp25_5A524324 : spec 25 5 (toFin 25 [2, 5, 19]) :=
  from_check (Zs := [2, 5, 19]) (by decide +kernel) (by decide +kernel) p25_5A524324B0
theorem sp25_5A4228 : spec 25 5 (toFin 25 [2, 7, 12]) :=
  from_check (Zs := [2, 7, 12]) (by decide +kernel) (by decide +kernel) p25_5A4228B0
theorem sp25_5A135300 : spec 25 5 (toFin 25 [2, 7, 12, 17]) :=
  from_check (Zs := [2, 7, 12, 17]) (by decide +kernel) (by decide +kernel) p25_5A135300B0
theorem sp25_5A4329604 : spec 25 5 (toFin 25 [2, 7, 12, 17, 22]) :=
  from_check (Zs := [2, 7, 12, 17, 22]) (by decide +kernel) (by decide +kernel) p25_5A4329604B0
theorem sp25_5A131204 : spec 25 5 (toFin 25 [2, 7, 17]) :=
  from_check (Zs := [2, 7, 17]) (by decide +kernel) (by decide +kernel) p25_5A131204B0
theorem sp25_5A262276 : spec 25 5 (toFin 25 [2, 7, 18]) :=
  from_check (Zs := [2, 7, 18]) (by decide +kernel) (by decide +kernel) p25_5A262276B0
theorem sp25_5A772 : spec 25 5 (toFin 25 [2, 8, 9]) :=
  from_check (Zs := [2, 8, 9]) (by decide +kernel) (by decide +kernel) p25_5A772B0
theorem sp25_5A131332 : spec 25 5 (toFin 25 [2, 8, 17]) :=
  from_check (Zs := [2, 8, 17]) (by decide +kernel) (by decide +kernel) p25_5A131332B0
theorem sp25_5A524548 : spec 25 5 (toFin 25 [2, 8, 19]) :=
  from_check (Zs := [2, 8, 19]) (by decide +kernel) (by decide +kernel) p25_5A524548B0
theorem sp25_5A8388868 : spec 25 5 (toFin 25 [2, 8, 23]) :=
  from_check (Zs := [2, 8, 23]) (by decide +kernel) (by decide +kernel) p25_5A8388868B0
theorem sp25_5A262660 : spec 25 5 (toFin 25 [2, 9, 18]) :=
  from_check (Zs := [2, 9, 18]) (by decide +kernel) (by decide +kernel) p25_5A262660B0
theorem sp25_5A8650756 : spec 25 5 (toFin 25 [2, 18, 23]) :=
  from_check (Zs := [2, 18, 23]) (by decide +kernel) (by decide +kernel) p25_5A8650756B0
theorem sp25_5A56 : spec 25 5 (toFin 25 [3, 4, 5]) :=
  from_check (Zs := [3, 4, 5]) (by decide +kernel) (by decide +kernel) p25_5A56B0
theorem sp25_5A312 : spec 25 5 (toFin 25 [3, 4, 5, 8]) :=
  from_check (Zs := [3, 4, 5, 8]) (by decide +kernel) (by decide +kernel) p25_5A312B0
theorem sp25_5A16440 : spec 25 5 (toFin 25 [3, 4, 5, 14]) :=
  from_check (Zs := [3, 4, 5, 14]) (by decide +kernel) (by decide +kernel) p25_5A16440B0
theorem sp25_5A280 : spec 25 5 (toFin 25 [3, 4, 8]) :=
  from_check (Zs := [3, 4, 8]) (by decide +kernel) (by decide +kernel) p25_5A280B0
theorem sp25_5A16408 : spec 25 5 (toFin 25 [3, 4, 14]) :=
  from_check (Zs := [3, 4, 14]) (by decide +kernel) (by decide +kernel) p25_5A16408B0
theorem sp25_5A296 : spec 25 5 (toFin 25 [3, 5, 8]) :=
  from_check (Zs := [3, 5, 8]) (by decide +kernel) (by decide +kernel) p25_5A296B0
theorem sp25_5A8488 : spec 25 5 (toFin 25 [3, 5, 8, 13]) :=
  from_check (Zs := [3, 5, 8, 13]) (by decide +kernel) (by decide +kernel) p25_5A8488B0
theorem sp25_5A270632 : spec 25 5 (toFin 25 [3, 5, 8, 13, 18]) :=
  from_check (Zs := [3, 5, 8, 13, 18]) (by decide +kernel) (by decide +kernel) p25_5A270632B0
theorem sp25_5A8659240 : spec 25 5 (toFin 25 [3, 5, 8, 13, 18, 23]) :=
  from_check (Zs := [3, 5, 8, 13, 18, 23]) (by decide +kernel) (by decide +kernel) p25_5A8659240B0
theorem sp25_5A262440 : spec 25 5 (toFin 25 [3, 5, 8, 18]) :=
  from_check (Zs := [3, 5, 8, 18]) (by decide +kernel) (by decide +kernel) p25_5A262440B0
theorem sp25_5A8232 : spec 25 5 (toFin 25 [3, 5, 13]) :=
  from_check (Zs := [3, 5, 13]) (by decide +kernel) (by decide +kernel) p25_5A8232B0
theorem sp25_5A16424 : spec 25 5 (toFin 25 [3, 5, 14]) :=
  from_check (Zs := [3, 5, 14]) (by decide +kernel) (by decide +kernel) p25_5A16424B0
theorem sp25_5A8456 : spec 25 5 (toFin 25 [3, 8, 13]) :=
  from_check (Zs := [3, 8, 13]) (by decide +kernel) (by decide +kernel) p25_5A8456B0
theorem sp25_5A270600 : spec 25 5 (toFin 25 [3, 8, 13, 18]) :=
  from_check (Zs := [3, 8, 13, 18]) (by decide +kernel) (by decide +kernel) p25_5A270600B0
theorem sp25_5A8659208 : spec 25 5 (toFin 25 [3, 8, 13, 18, 23]) :=
  from_check (Zs := [3, 8, 13, 18, 23]) (by decide +kernel) (by decide +kernel) p25_5A8659208B0
theorem sp25_5A262408 : spec 25 5 (toFin 25 [3, 8, 18]) :=
  from_check (Zs := [3, 8, 18]) (by decide +kernel) (by decide +kernel) p25_5A262408B0
theorem sp25_5A532488 : spec 25 5 (toFin 25 [3, 13, 19]) :=
  from_check (Zs := [3, 13, 19]) (by decide +kernel) (by decide +kernel) p25_5A532488B0
theorem sp25_5A560 : spec 25 5 (toFin 25 [4, 5, 9]) :=
  from_check (Zs := [4, 5, 9]) (by decide +kernel) (by decide +kernel) p25_5A560B0
theorem sp25_5A16944 : spec 25 5 (toFin 25 [4, 5, 9, 14]) :=
  from_check (Zs := [4, 5, 9, 14]) (by decide +kernel) (by decide +kernel) p25_5A16944B0
theorem sp25_5A541232 : spec 25 5 (toFin 25 [4, 5, 9, 14, 19]) :=
  from_check (Zs := [4, 5, 9, 14, 19]) (by decide +kernel) (by decide +kernel) p25_5A541232B0
theorem sp25_5A17318448 : spec 25 5 (toFin 25 [4, 5, 9, 14, 19, 24]) :=
  from_check (Zs := [4, 5, 9, 14, 19, 24]) (by decide +kernel) (by decide +kernel) p25_5A17318448B0
theorem sp25_5A524848 : spec 25 5 (toFin 25 [4, 5, 9, 19]) :=
  from_check (Zs := [4, 5, 9, 19]) (by decide +kernel) (by decide +kernel) p25_5A524848B0
theorem sp25_5A16432 : spec 25 5 (toFin 25 [4, 5, 14]) :=
  from_check (Zs := [4, 5, 14]) (by decide +kernel) (by decide +kernel) p25_5A16432B0
theorem sp25_5A16912 : spec 25 5 (toFin 25 [4, 9, 14]) :=
  from_check (Zs := [4, 9, 14]) (by decide +kernel) (by decide +kernel) p25_5A16912B0
theorem sp25_5A541200 : spec 25 5 (toFin 25 [4, 9, 14, 19]) :=
  from_check (Zs := [4, 9, 14, 19]) (by decide +kernel) (by decide +kernel) p25_5A541200B0
theorem sp25_5A17318416 : spec 25 5 (toFin 25 [4, 9, 14, 19, 24]) :=
  from_check (Zs := [4, 9, 14, 19, 24]) (by decide +kernel) (by decide +kernel) p25_5A17318416B0
theorem sp25_5A524816 : spec 25 5 (toFin 25 [4, 9, 19]) :=
  from_check (Zs := [4, 9, 19]) (by decide +kernel) (by decide +kernel) p25_5A524816B0
theorem repOK25_5 : ∀ Z ∈ reps25_5, spec 25 5 (toFin 25 Z) := by
  unfold reps25_5
  refine cons_spec sp25_5A67 ?_
  refine cons_spec sp25_5A195 ?_
  refine cons_spec sp25_5A8387 ?_
  refine cons_spec sp25_5A532675 ?_
  refine cons_spec sp25_5A524483 ?_
  refine cons_spec sp25_5A2115 ?_
  refine cons_spec sp25_5A67651 ?_
  refine cons_spec sp25_5A2164803 ?_
  refine cons_spec sp25_5A8259 ?_
  refine cons_spec sp25_5A532547 ?_
  refine cons_spec sp25_5A65603 ?_
  refine cons_spec sp25_5A524355 ?_
  refine cons_spec sp25_5A131 ?_
  refine cons_spec sp25_5A4227 ?_
  refine cons_spec sp25_5A12419 ?_
  refine cons_spec sp25_5A8323 ?_
  refine cons_spec sp25_5A532611 ?_
  refine cons_spec sp25_5A131203 ?_
  refine cons_spec sp25_5A524419 ?_
  refine cons_spec sp25_5A259 ?_
  refine cons_spec sp25_5A771 ?_
  refine cons_spec sp25_5A66307 ?_
  refine cons_spec sp25_5A197379 ?_
  refine cons_spec sp25_5A131843 ?_
  refine cons_spec sp25_5A4355 ?_
  refine cons_spec sp25_5A65795 ?_
  refine cons_spec sp25_5A196867 ?_
  refine cons_spec sp25_5A131331 ?_
  refine cons_spec sp25_5A524547 ?_
  refine cons_spec sp25_5A515 ?_
  refine cons_spec sp25_5A8707 ?_
  refine cons_spec sp25_5A4203011 ?_
  refine cons_spec sp25_5A66051 ?_
  refine cons_spec sp25_5A197123 ?_
  refine cons_spec sp25_5A131587 ?_
  refine cons_spec sp25_5A4325891 ?_
  refine cons_spec sp25_5A16908803 ?_
  refine cons_spec sp25_5A4194819 ?_
  refine cons_spec sp25_5A16777731 ?_
  refine cons_spec sp25_5A2051 ?_
  refine cons_spec sp25_5A6147 ?_
  refine cons_spec sp25_5A4099 ?_
  refine cons_spec sp25_5A12291 ?_
  refine cons_spec sp25_5A4206595 ?_
  refine cons_spec sp25_5A8400899 ?_
  refine cons_spec sp25_5A25178115 ?_
  refine cons_spec sp25_5A16789507 ?_
  refine cons_spec sp25_5A4198403 ?_
  refine cons_spec sp25_5A8392707 ?_
  refine cons_spec sp25_5A25169923 ?_
  refine cons_spec sp25_5A16781315 ?_
  refine cons_spec sp25_5A8195 ?_
  refine cons_spec sp25_5A532483 ?_
  refine cons_spec sp25_5A4202499 ?_
  refine cons_spec sp25_5A20979715 ?_
  refine cons_spec sp25_5A8396803 ?_
  refine cons_spec sp25_5A25174019 ?_
  refine cons_spec sp25_5A16785411 ?_
  refine cons_spec sp25_5A131075 ?_
  refine cons_spec sp25_5A4325379 ?_
  refine cons_spec sp25_5A16908291 ?_
  refine cons_spec sp25_5A524291 ?_
  refine cons_spec sp25_5A4718595 ?_
  refine cons_spec sp25_5A21495811 ?_
  refine cons_spec sp25_5A17301507 ?_
  refine cons_spec sp25_5A4194307 ?_
  refine cons_spec sp25_5A12582915 ?_
  refine cons_spec sp25_5A29360131 ?_
  refine cons_spec sp25_5A20971523 ?_
  refine cons_spec sp25_5A8388611 ?_
  refine cons_spec sp25_5A25165827 ?_
  refine cons_spec sp25_5A16777219 ?_
  refine cons_spec sp25_5A21 ?_
  refine cons_spec sp25_5A149 ?_
  refine cons_spec sp25_5A277 ?_
  refine cons_spec sp25_5A524565 ?_
  refine cons_spec sp25_5A8388885 ?_
  refine cons_spec sp25_5A533 ?_
  refine cons_spec sp25_5A524309 ?_
  refine cons_spec sp25_5A8388629 ?_
  refine cons_spec sp25_5A133 ?_
  refine cons_spec sp25_5A4229 ?_
  refine cons_spec sp25_5A135301 ?_
  refine cons_spec sp25_5A4329605 ?_
  refine cons_spec sp25_5A131205 ?_
  refine cons_spec sp25_5A262277 ?_
  refine cons_spec sp25_5A261 ?_
  refine cons_spec sp25_5A773 ?_
  refine cons_spec sp25_5A131333 ?_
  refine cons_spec sp25_5A524549 ?_
  refine cons_spec sp25_5A8388869 ?_
  refine cons_spec sp25_5A517 ?_
  refine cons_spec sp25_5A262661 ?_
  refine cons_spec sp25_5A4101 ?_
  refine cons_spec sp25_5A262149 ?_
  refine cons_spec sp25_5A8650757 ?_
  refine cons_spec sp25_5A524293 ?_
  refine cons_spec sp25_5A8388613 ?_
  refine cons_spec sp25_5A25 ?_
  refine cons_spec sp25_5A281 ?_
  refine cons_spec sp25_5A16409 ?_
  refine cons_spec sp25_5A265 ?_
  refine cons_spec sp25_5A8457 ?_
  refine cons_spec sp25_5A270601 ?_
  refine cons_spec sp25_5A8659209 ?_
  refine cons_spec sp25_5A262409 ?_
  refine cons_spec sp25_5A8201 ?_
  refine cons_spec sp25_5A532489 ?_
  refine cons_spec sp25_5A16393 ?_
  refine cons_spec sp25_5A524297 ?_
  refine cons_spec sp25_5A529 ?_
  refine cons_spec sp25_5A16913 ?_
  refine cons_spec sp25_5A541201 ?_
  refine cons_spec sp25_5A17318417 ?_
  refine cons_spec sp25_5A524817 ?_
  refine cons_spec sp25_5A16401 ?_
  refine cons_spec sp25_5A98 ?_
  refine cons_spec sp25_5A226 ?_
  refine cons_spec sp25_5A2146 ?_
  refine cons_spec sp25_5A67682 ?_
  refine cons_spec sp25_5A2164834 ?_
  refine cons_spec sp25_5A65634 ?_
  refine cons_spec sp25_5A162 ?_
  refine cons_spec sp25_5A290 ?_
  refine cons_spec sp25_5A546 ?_
  refine cons_spec sp25_5A8738 ?_
  refine cons_spec sp25_5A4203042 ?_
  refine cons_spec sp25_5A131618 ?_
  refine cons_spec sp25_5A4325922 ?_
  refine cons_spec sp25_5A4194850 ?_
  refine cons_spec sp25_5A2082 ?_
  refine cons_spec sp25_5A8226 ?_
  refine cons_spec sp25_5A4202530 ?_
  refine cons_spec sp25_5A131106 ?_
  refine cons_spec sp25_5A4325410 ?_
  refine cons_spec sp25_5A4194338 ?_
  refine cons_spec sp25_5A194 ?_
  refine cons_spec sp25_5A8386 ?_
  refine cons_spec sp25_5A532674 ?_
  refine cons_spec sp25_5A524482 ?_
  refine cons_spec sp25_5A2114 ?_
  refine cons_spec sp25_5A67650 ?_
  refine cons_spec sp25_5A2164802 ?_
  refine cons_spec sp25_5A8258 ?_
  refine cons_spec sp25_5A532546 ?_
  refine cons_spec sp25_5A65602 ?_
  refine cons_spec sp25_5A524354 ?_
  refine cons_spec sp25_5A4226 ?_
  refine cons_spec sp25_5A12418 ?_
  refine cons_spec sp25_5A8322 ?_
  refine cons_spec sp25_5A532610 ?_
  refine cons_spec sp25_5A131202 ?_
  refine cons_spec sp25_5A524418 ?_
  refine cons_spec sp25_5A770 ?_
  refine cons_spec sp25_5A66306 ?_
  refine cons_spec sp25_5A197378 ?_
  refine cons_spec sp25_5A131842 ?_
  refine cons_spec sp25_5A4354 ?_
  refine cons_spec sp25_5A65794 ?_
  refine cons_spec sp25_5A196866 ?_
  refine cons_spec sp25_5A131330 ?_
  refine cons_spec sp25_5A524546 ?_
  refine cons_spec sp25_5A8706 ?_
  refine cons_spec sp25_5A4203010 ?_
  refine cons_spec sp25_5A66050 ?_
  refine cons_spec sp25_5A197122 ?_
  refine cons_spec sp25_5A131586 ?_
  refine cons_spec sp25_5A4325890 ?_
  refine cons_spec sp25_5A16908802 ?_
  refine cons_spec sp25_5A4194818 ?_
  refine cons_spec sp25_5A16777730 ?_
  refine cons_spec sp25_5A6146 ?_
  refine cons_spec sp25_5A12290 ?_
  refine cons_spec sp25_5A4206594 ?_
  refine cons_spec sp25_5A8400898 ?_
  refine cons_spec sp25_5A25178114 ?_
  refine cons_spec sp25_5A16789506 ?_
  refine cons_spec sp25_5A4198402 ?_
  refine cons_spec sp25_5A8392706 ?_
  refine cons_spec sp25_5A25169922 ?_
  refine cons_spec sp25_5A16781314 ?_
  refine cons_spec sp25_5A532482 ?_
  refine cons_spec sp25_5A4202498 ?_
  refine cons_spec sp25_5A20979714 ?_
  refine cons_spec sp25_5A8396802 ?_
  refine cons_spec sp25_5A25174018 ?_
  refine cons_spec sp25_5A16785410 ?_
  refine cons_spec sp25_5A4325378 ?_
  refine cons_spec sp25_5A16908290 ?_
  refine cons_spec sp25_5A4718594 ?_
  refine cons_spec sp25_5A21495810 ?_
  refine cons_spec sp25_5A17301506 ?_
  refine cons_spec sp25_5A12582914 ?_
  refine cons_spec sp25_5A29360130 ?_
  refine cons_spec sp25_5A20971522 ?_
  refine cons_spec sp25_5A25165826 ?_
  refine cons_spec sp25_5A52 ?_
  refine cons_spec sp25_5A180 ?_
  refine cons_spec sp25_5A308 ?_
  refine cons_spec sp25_5A564 ?_
  refine cons_spec sp25_5A148 ?_
  refine cons_spec sp25_5A276 ?_
  refine cons_spec sp25_5A524564 ?_
  refine cons_spec sp25_5A8388884 ?_
  refine cons_spec sp25_5A532 ?_
  refine cons_spec sp25_5A524308 ?_
  refine cons_spec sp25_5A8388628 ?_
  refine cons_spec sp25_5A164 ?_
  refine cons_spec sp25_5A4260 ?_
  refine cons_spec sp25_5A135332 ?_
  refine cons_spec sp25_5A4329636 ?_
  refine cons_spec sp25_5A131236 ?_
  refine cons_spec sp25_5A292 ?_
  refine cons_spec sp25_5A524580 ?_
  refine cons_spec sp25_5A548 ?_
  refine cons_spec sp25_5A4132 ?_
  refine cons_spec sp25_5A524324 ?_
  refine cons_spec sp25_5A4228 ?_
  refine cons_spec sp25_5A135300 ?_
  refine cons_spec sp25_5A4329604 ?_
  refine cons_spec sp25_5A131204 ?_
  refine cons_spec sp25_5A262276 ?_
  refine cons_spec sp25_5A772 ?_
  refine cons_spec sp25_5A131332 ?_
  refine cons_spec sp25_5A524548 ?_
  refine cons_spec sp25_5A8388868 ?_
  refine cons_spec sp25_5A262660 ?_
  refine cons_spec sp25_5A8650756 ?_
  refine cons_spec sp25_5A56 ?_
  refine cons_spec sp25_5A312 ?_
  refine cons_spec sp25_5A16440 ?_
  refine cons_spec sp25_5A280 ?_
  refine cons_spec sp25_5A16408 ?_
  refine cons_spec sp25_5A296 ?_
  refine cons_spec sp25_5A8488 ?_
  refine cons_spec sp25_5A270632 ?_
  refine cons_spec sp25_5A8659240 ?_
  refine cons_spec sp25_5A262440 ?_
  refine cons_spec sp25_5A8232 ?_
  refine cons_spec sp25_5A16424 ?_
  refine cons_spec sp25_5A8456 ?_
  refine cons_spec sp25_5A270600 ?_
  refine cons_spec sp25_5A8659208 ?_
  refine cons_spec sp25_5A262408 ?_
  refine cons_spec sp25_5A532488 ?_
  refine cons_spec sp25_5A560 ?_
  refine cons_spec sp25_5A16944 ?_
  refine cons_spec sp25_5A541232 ?_
  refine cons_spec sp25_5A17318448 ?_
  refine cons_spec sp25_5A524848 ?_
  refine cons_spec sp25_5A16432 ?_
  refine cons_spec sp25_5A16912 ?_
  refine cons_spec sp25_5A541200 ?_
  refine cons_spec sp25_5A17318416 ?_
  refine cons_spec sp25_5A524816 ?_
  simp

end Shortcut.W8LOW.W8.Cut
end
