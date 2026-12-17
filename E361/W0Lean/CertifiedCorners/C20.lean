module
public import W0Lean.CertificateGroups.C20
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_59_140_mask0 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (439/11219:ℝ)<a) (hhi : a<(59/280:ℝ))
    (hb0 : G (2/5:ℝ) = G (59/140:ℝ))
    : G (59/140:ℝ)≤(1/10:ℝ) := by
  by_cases hc0 : a≤(1/25:ℝ)
  · exact expanded_6adf62d10bafa02a p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(4291/105720:ℝ)
  · exact expanded_d42388605ed46fc5 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(1/24:ℝ)
  · exact expanded_d82168b5130a37c5 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(37/840:ℝ)
  · exact expanded_5f6369674016f440 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(2/45:ℝ)
  · exact expanded_fde8a40a8cb36a0e p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(19/420:ℝ)
  · exact expanded_d60078ce46391407 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(11/240:ℝ)
  · exact expanded_689ee3a9d01d8f48 p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(7/150:ℝ)
  · exact expanded_81be40bc7332e2d6 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(17/360:ℝ)
  · exact expanded_a98099253c70d523 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1/21:ℝ)
  · exact expanded_ae41611c535db4b6 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(1/20:ℝ)
  · exact expanded_d8800ebd9bf15065 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(11/210:ℝ)
  · exact expanded_852bdce48be9a54b p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(19/360:ℝ)
  · exact expanded_63e14d417ee60ba9 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(4/75:ℝ)
  · exact expanded_635d086cfa9ccaaa p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(23/420:ℝ)
  · exact expanded_f3dad2533b0463c4 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/18:ℝ)
  · exact expanded_2eb8046deca73f8f p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(17/300:ℝ)
  · exact expanded_c9be0df36f95aad6 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(2/35:ℝ)
  · exact expanded_a28b4c5de9702c74 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(7/120:ℝ)
  · exact expanded_1b1401c2b35b15d0 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(85079/1404690:ℝ)
  · exact expanded_7e965c7e70e92499 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(17/280:ℝ)
  · exact expanded_8196fe4afe49fc19 p (le_trans (by norm_num) (not_le.mp hc19).le) hc20
  by_cases hc21 : a≤(16/255:ℝ)
  · exact expanded_78fb3ee73039c080 p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(19/300:ℝ)
  · exact expanded_2799aa71548a6b93 p (le_trans (by norm_num) (not_le.mp hc21).le) hc22
  by_cases hc23 : a≤(23/360:ℝ)
  · exact expanded_ee84940d6287c0fa p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(9/140:ℝ)
  · exact expanded_fbc8620fa06b0998 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(1/15:ℝ)
  · exact expanded_5ed18e7f5c4fa29b p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(29/420:ℝ)
  · exact expanded_f14ec3800feacd96 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(59/840:ℝ)
  · exact expanded_35cc531dffe4e22f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27
  by_cases hc28 : a≤(17/240:ℝ)
  · exact expanded_321bdf341e33822b p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(13/180:ℝ)
  · exact expanded_dc3504884d55e1cc p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(61/840:ℝ)
  · exact expanded_71273f5439c07301 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(3/40:ℝ)
  · exact expanded_02202ea0fdc36495 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(13/168:ℝ)
  · exact expanded_a6ff872ad5f3b6f6 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(7/90:ℝ)
  · exact expanded_dfbcb5ea7e16e9d6 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(11/140:ℝ)
  · exact expanded_3e711a7e3f497c64 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(2/25:ℝ)
  · exact expanded_d7c969acdc0b4f10 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(17/210:ℝ)
  · exact expanded_b6ee6aa12617e117 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(1/12:ℝ)
  · exact expanded_1661371e231f7e5d p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(37/420:ℝ)
  · exact expanded_177e5aec0bb80095 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(11/120:ℝ)
  · exact expanded_2b1da71707e15a1d p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(31/330:ℝ)
  · exact expanded_463fb7d126d4dd47 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(79/840:ℝ)
  · exact expanded_d01436dfae99b534 p (le_trans (by norm_num) (not_le.mp hc40).le) hc41
  by_cases hc42 : a≤(17/180:ℝ)
  · exact expanded_0868bff3bb528fcd p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(2/21:ℝ)
  · exact expanded_ffdd29bcb471cbc2 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(23/240:ℝ)
  · exact expanded_2ebe6e986443a1b7 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(41/420:ℝ)
  · exact expanded_e324d9177b0d1c5f p (not_le.mp hc44).le hc45
  by_cases hc46 : a≤(1/10:ℝ)
  · exact expanded_913826e811c46302 p (not_le.mp hc45).le hc46
  by_cases hc47 : a≤(43/420:ℝ)
  · exact expanded_bb7ceac599ab4d96 p (not_le.mp hc46).le hc47
  by_cases hc48 : a≤(5/48:ℝ)
  · exact expanded_47819996d36d2094 p (le_trans (by norm_num) (not_le.mp hc47).le) hc48
  by_cases hc49 : a≤(59/560:ℝ)
  · exact expanded_600455dab8bda488 p (le_trans (by norm_num) (not_le.mp hc48).le) hc49
  by_cases hc50 : a≤(13/120:ℝ)
  · exact expanded_faf193355029a7c5 p (not_le.mp hc49).le hc50
  by_cases hc51 : a≤(1/9:ℝ)
  · exact expanded_bc7d45c25300896c p (not_le.mp hc50).le hc51
  by_cases hc52 : a≤(17/150:ℝ)
  · exact expanded_fadff3e1f13f6c74 p (le_trans (by norm_num) (not_le.mp hc51).le) hc52
  by_cases hc53 : a≤(81/700:ℝ)
  · exact expanded_a03bd4b91c733e46 p (le_trans (by norm_num) (not_le.mp hc52).le) hc53
  by_cases hc54 : a≤(7/60:ℝ)
  · exact expanded_a1d77ad1499ec669 p (not_le.mp hc53).le hc54
  by_cases hc55 : a≤(17/140:ℝ)
  · exact expanded_3fd2a9dbbe600fe6 p (not_le.mp hc54).le hc55
  by_cases hc56 : a≤(1/8:ℝ)
  · exact expanded_6e8e73cf781cd9bc p (not_le.mp hc55).le hc56
  by_cases hc57 : a≤(123/980:ℝ)
  · exact expanded_fa795a1403c5c7bb p (not_le.mp hc56).le hc57
  by_cases hc58 : a≤(141/1120:ℝ)
  · exact expanded_55be3c226a1c8bb6 p (le_trans (by norm_num) (not_le.mp hc57).le) hc58
  by_cases hc59 : a≤(53/420:ℝ)
  · exact expanded_e4fddc6eed91bcc6 p (le_trans (by norm_num) (not_le.mp hc58).le) hc59
  by_cases hc60 : a≤(71/560:ℝ)
  · exact expanded_9329da854ea9448d p (not_le.mp hc59).le hc60
  by_cases hc61 : a≤(89/700:ℝ)
  · exact expanded_1558e8ecabb003df p (not_le.mp hc60).le hc61
  by_cases hc62 : a≤(9/70:ℝ)
  · exact expanded_1d51ff5813540807 p (not_le.mp hc61).le hc62
  by_cases hc63 : a≤(73/560:ℝ)
  · exact expanded_99bf3208dc9b1133 p (not_le.mp hc62).le hc63
  by_cases hc64 : a≤(2/15:ℝ)
  · exact expanded_4e76f03a017568cd p (le_trans (by norm_num) (not_le.mp hc63).le) hc64
  by_cases hc65 : a≤(59/420:ℝ)
  · exact expanded_b9cb6688cf2ff30b p (not_le.mp hc64).le hc65
  by_cases hc66 : a≤(1/7:ℝ)
  · exact expanded_6ceb60b26d2b8fc4 p (not_le.mp hc65).le hc66
  by_cases hc67 : a≤(121/840:ℝ)
  · exact expanded_369d6f1753fd7683 p (not_le.mp hc66).le hc67
  by_cases hc68 : a≤(13/90:ℝ)
  · exact expanded_119e8ddf65dc6c88 p (not_le.mp hc67).le hc68
  by_cases hc69 : a≤(61/420:ℝ)
  · exact expanded_f72e5da1cddbb1ce p (not_le.mp hc68).le hc69
  by_cases hc70 : a≤(3/20:ℝ)
  · exact expanded_291403b531f6da8b p (not_le.mp hc69).le hc70
  by_cases hc71 : a≤(13/84:ℝ)
  · exact expanded_d15824a1cea138f7 p (not_le.mp hc70).le hc71
  by_cases hc72 : a≤(7/45:ℝ)
  · exact expanded_02f196d1c4387fdd p (not_le.mp hc71).le hc72
  by_cases hc73 : a≤(29/180:ℝ)
  · exact expanded_fcc479f9217a0e37 p (not_le.mp hc72).le hc73
  by_cases hc74 : a≤(17/105:ℝ)
  · exact expanded_2fa5dd91dcc1b7a5 p (not_le.mp hc73).le hc74
  by_cases hc75 : a≤(49/300:ℝ)
  · exact expanded_bb4add04ee5a5d84 p (not_le.mp hc74).le hc75
  by_cases hc76 : a≤(22357/136080:ℝ)
  · exact expanded_634734b576237e80 p (le_trans (by norm_num) (not_le.mp hc75).le) hc76
  by_cases hc77 : a≤(1/6:ℝ)
  · exact expanded_9dfb143271f0dff3 p (le_trans (by norm_num) (not_le.mp hc76).le) hc77 hb0
  by_cases hc78 : a≤(179/1050:ℝ)
  · exact expanded_b8e39b6043549652 p (not_le.mp hc77).le hc78 hb0
  by_cases hc79 : a≤(41/240:ℝ)
  · exact expanded_9380fa3f21a9ee1a p (le_trans (by norm_num) (not_le.mp hc78).le) hc79
  by_cases hc80 : a≤(6/35:ℝ)
  · exact expanded_196ac8904fdbfb68 p (not_le.mp hc79).le hc80
  by_cases hc81 : a≤(31/180:ℝ)
  · exact expanded_63cb7bdddcf26e6d p (not_le.mp hc80).le hc81
  by_cases hc82 : a≤(29/168:ℝ)
  · exact expanded_06e75afda59d28fb p (not_le.mp hc81).le hc82
  by_cases hc83 : a≤(7/40:ℝ)
  · exact expanded_43710a8fe8b45227 p (not_le.mp hc82).le hc83
  by_cases hc84 : a≤(8/45:ℝ)
  · exact expanded_f6e0c1e54eda1638 p (le_trans (by norm_num) (not_le.mp hc83).le) hc84
  by_cases hc85 : a≤(5/28:ℝ)
  · exact expanded_5e94f48ca6900df7 p (not_le.mp hc84).le hc85
  by_cases hc86 : a≤(27/140:ℝ)
  · exact expanded_74fcb863d584c7e0 p (not_le.mp hc85).le hc86
  by_cases hc87 : a≤(1/5:ℝ)
  · exact expanded_97080acd69d669f5 p (not_le.mp hc86).le hc87
  exact expanded_94c2e0bc08d7f8a9 p (not_le.mp hc87).le hhi.le
theorem profile_corner_59_140_mask1 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (439/11219:ℝ)<a) (hhi : a<(59/280:ℝ))
    (hb0 : G (2/5:ℝ) < G (59/140:ℝ))
    : G (59/140:ℝ)≤(1/10:ℝ) := by
  by_cases hc0 : a≤(1/25:ℝ)
  · exact expanded_6adf62d10bafa02a p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(4291/105720:ℝ)
  · exact expanded_d42388605ed46fc5 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(1/24:ℝ)
  · exact expanded_d82168b5130a37c5 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(37/840:ℝ)
  · exact expanded_5f6369674016f440 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(2/45:ℝ)
  · exact expanded_fde8a40a8cb36a0e p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(19/420:ℝ)
  · exact expanded_d60078ce46391407 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(11/240:ℝ)
  · exact expanded_689ee3a9d01d8f48 p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(7/150:ℝ)
  · exact expanded_81be40bc7332e2d6 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(17/360:ℝ)
  · exact expanded_a98099253c70d523 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1/21:ℝ)
  · exact expanded_ae41611c535db4b6 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(1/20:ℝ)
  · exact expanded_d8800ebd9bf15065 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(11/210:ℝ)
  · exact expanded_852bdce48be9a54b p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(19/360:ℝ)
  · exact expanded_63e14d417ee60ba9 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(4/75:ℝ)
  · exact expanded_635d086cfa9ccaaa p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(23/420:ℝ)
  · exact expanded_f3dad2533b0463c4 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/18:ℝ)
  · exact expanded_2eb8046deca73f8f p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(17/300:ℝ)
  · exact expanded_c9be0df36f95aad6 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(2/35:ℝ)
  · exact expanded_a28b4c5de9702c74 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(7/120:ℝ)
  · exact expanded_1b1401c2b35b15d0 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(85079/1404690:ℝ)
  · exact expanded_7e965c7e70e92499 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(17/280:ℝ)
  · exact expanded_8196fe4afe49fc19 p (le_trans (by norm_num) (not_le.mp hc19).le) hc20
  by_cases hc21 : a≤(16/255:ℝ)
  · exact expanded_78fb3ee73039c080 p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(19/300:ℝ)
  · exact expanded_2799aa71548a6b93 p (le_trans (by norm_num) (not_le.mp hc21).le) hc22
  by_cases hc23 : a≤(23/360:ℝ)
  · exact expanded_ee84940d6287c0fa p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(9/140:ℝ)
  · exact expanded_fbc8620fa06b0998 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(1/15:ℝ)
  · exact expanded_5ed18e7f5c4fa29b p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(29/420:ℝ)
  · exact expanded_f14ec3800feacd96 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(59/840:ℝ)
  · exact expanded_35cc531dffe4e22f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27
  by_cases hc28 : a≤(17/240:ℝ)
  · exact expanded_321bdf341e33822b p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(13/180:ℝ)
  · exact expanded_dc3504884d55e1cc p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(61/840:ℝ)
  · exact expanded_71273f5439c07301 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(3/40:ℝ)
  · exact expanded_02202ea0fdc36495 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(13/168:ℝ)
  · exact expanded_a6ff872ad5f3b6f6 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(7/90:ℝ)
  · exact expanded_dfbcb5ea7e16e9d6 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(11/140:ℝ)
  · exact expanded_3e711a7e3f497c64 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(2/25:ℝ)
  · exact expanded_d7c969acdc0b4f10 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(17/210:ℝ)
  · exact expanded_b6ee6aa12617e117 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(1/12:ℝ)
  · exact expanded_1661371e231f7e5d p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(37/420:ℝ)
  · exact expanded_177e5aec0bb80095 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(11/120:ℝ)
  · exact expanded_2b1da71707e15a1d p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(31/330:ℝ)
  · exact expanded_463fb7d126d4dd47 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(79/840:ℝ)
  · exact expanded_d01436dfae99b534 p (le_trans (by norm_num) (not_le.mp hc40).le) hc41
  by_cases hc42 : a≤(17/180:ℝ)
  · exact expanded_0868bff3bb528fcd p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(2/21:ℝ)
  · exact expanded_ffdd29bcb471cbc2 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(23/240:ℝ)
  · exact expanded_2ebe6e986443a1b7 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(41/420:ℝ)
  · exact expanded_e324d9177b0d1c5f p (not_le.mp hc44).le hc45
  by_cases hc46 : a≤(1/10:ℝ)
  · exact expanded_913826e811c46302 p (not_le.mp hc45).le hc46
  by_cases hc47 : a≤(43/420:ℝ)
  · exact expanded_bb7ceac599ab4d96 p (not_le.mp hc46).le hc47
  by_cases hc48 : a≤(5/48:ℝ)
  · exact expanded_47819996d36d2094 p (le_trans (by norm_num) (not_le.mp hc47).le) hc48
  by_cases hc49 : a≤(59/560:ℝ)
  · exact expanded_600455dab8bda488 p (le_trans (by norm_num) (not_le.mp hc48).le) hc49
  by_cases hc50 : a≤(13/120:ℝ)
  · exact expanded_faf193355029a7c5 p (not_le.mp hc49).le hc50
  by_cases hc51 : a≤(1/9:ℝ)
  · exact expanded_bc7d45c25300896c p (not_le.mp hc50).le hc51
  by_cases hc52 : a≤(17/150:ℝ)
  · exact expanded_fadff3e1f13f6c74 p (le_trans (by norm_num) (not_le.mp hc51).le) hc52
  by_cases hc53 : a≤(81/700:ℝ)
  · exact expanded_a03bd4b91c733e46 p (le_trans (by norm_num) (not_le.mp hc52).le) hc53
  by_cases hc54 : a≤(7/60:ℝ)
  · exact expanded_a1d77ad1499ec669 p (not_le.mp hc53).le hc54
  by_cases hc55 : a≤(17/140:ℝ)
  · exact expanded_3fd2a9dbbe600fe6 p (not_le.mp hc54).le hc55
  by_cases hc56 : a≤(1/8:ℝ)
  · exact expanded_6e8e73cf781cd9bc p (not_le.mp hc55).le hc56
  by_cases hc57 : a≤(123/980:ℝ)
  · exact expanded_fa795a1403c5c7bb p (not_le.mp hc56).le hc57
  by_cases hc58 : a≤(141/1120:ℝ)
  · exact expanded_55be3c226a1c8bb6 p (le_trans (by norm_num) (not_le.mp hc57).le) hc58
  by_cases hc59 : a≤(53/420:ℝ)
  · exact expanded_e4fddc6eed91bcc6 p (le_trans (by norm_num) (not_le.mp hc58).le) hc59
  by_cases hc60 : a≤(71/560:ℝ)
  · exact expanded_9329da854ea9448d p (not_le.mp hc59).le hc60
  by_cases hc61 : a≤(89/700:ℝ)
  · exact expanded_1558e8ecabb003df p (not_le.mp hc60).le hc61
  by_cases hc62 : a≤(9/70:ℝ)
  · exact expanded_1d51ff5813540807 p (not_le.mp hc61).le hc62
  by_cases hc63 : a≤(73/560:ℝ)
  · exact expanded_99bf3208dc9b1133 p (not_le.mp hc62).le hc63
  by_cases hc64 : a≤(2/15:ℝ)
  · exact expanded_4e76f03a017568cd p (le_trans (by norm_num) (not_le.mp hc63).le) hc64
  by_cases hc65 : a≤(59/420:ℝ)
  · exact expanded_b9cb6688cf2ff30b p (not_le.mp hc64).le hc65
  by_cases hc66 : a≤(1/7:ℝ)
  · exact expanded_6ceb60b26d2b8fc4 p (not_le.mp hc65).le hc66
  by_cases hc67 : a≤(121/840:ℝ)
  · exact expanded_369d6f1753fd7683 p (not_le.mp hc66).le hc67
  by_cases hc68 : a≤(13/90:ℝ)
  · exact expanded_119e8ddf65dc6c88 p (not_le.mp hc67).le hc68
  by_cases hc69 : a≤(61/420:ℝ)
  · exact expanded_f72e5da1cddbb1ce p (not_le.mp hc68).le hc69
  by_cases hc70 : a≤(3/20:ℝ)
  · exact expanded_291403b531f6da8b p (not_le.mp hc69).le hc70
  by_cases hc71 : a≤(13/84:ℝ)
  · exact expanded_d15824a1cea138f7 p (not_le.mp hc70).le hc71
  by_cases hc72 : a≤(7/45:ℝ)
  · exact expanded_02f196d1c4387fdd p (not_le.mp hc71).le hc72
  by_cases hc73 : a≤(29/180:ℝ)
  · exact expanded_fcc479f9217a0e37 p (not_le.mp hc72).le hc73
  by_cases hc74 : a≤(17/105:ℝ)
  · exact expanded_2fa5dd91dcc1b7a5 p (not_le.mp hc73).le hc74
  by_cases hc75 : a≤(49/300:ℝ)
  · exact expanded_bb4add04ee5a5d84 p (not_le.mp hc74).le hc75
  by_cases hc76 : a≤(22357/136080:ℝ)
  · exact expanded_634734b576237e80 p (le_trans (by norm_num) (not_le.mp hc75).le) hc76
  by_cases hc77 : a≤(1/6:ℝ)
  · exact expanded_eda2f9ad8a290af8 p (le_trans (by norm_num) (not_le.mp hc76).le) hc77 hb0
  by_cases hc78 : a≤(179/1050:ℝ)
  · exact expanded_30b23bb4e84105f6 p (not_le.mp hc77).le hc78 hb0
  by_cases hc79 : a≤(41/240:ℝ)
  · exact expanded_9380fa3f21a9ee1a p (le_trans (by norm_num) (not_le.mp hc78).le) hc79
  by_cases hc80 : a≤(6/35:ℝ)
  · exact expanded_196ac8904fdbfb68 p (not_le.mp hc79).le hc80
  by_cases hc81 : a≤(31/180:ℝ)
  · exact expanded_63cb7bdddcf26e6d p (not_le.mp hc80).le hc81
  by_cases hc82 : a≤(29/168:ℝ)
  · exact expanded_06e75afda59d28fb p (not_le.mp hc81).le hc82
  by_cases hc83 : a≤(7/40:ℝ)
  · exact expanded_43710a8fe8b45227 p (not_le.mp hc82).le hc83
  by_cases hc84 : a≤(8/45:ℝ)
  · exact expanded_f6e0c1e54eda1638 p (le_trans (by norm_num) (not_le.mp hc83).le) hc84
  by_cases hc85 : a≤(5/28:ℝ)
  · exact expanded_5e94f48ca6900df7 p (not_le.mp hc84).le hc85
  by_cases hc86 : a≤(27/140:ℝ)
  · exact expanded_74fcb863d584c7e0 p (not_le.mp hc85).le hc86
  by_cases hc87 : a≤(1/5:ℝ)
  · exact expanded_97080acd69d669f5 p (not_le.mp hc86).le hc87
  exact expanded_94c2e0bc08d7f8a9 p (not_le.mp hc87).le hhi.le
theorem profile_corner_59_140 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (439/11219:ℝ)<a) (hhi : a<(59/280:ℝ)) : G (59/140:ℝ)≤(1/10:ℝ) := by
  have hs0 : G (2/5:ℝ)<G (59/140:ℝ) ∨ G (2/5:ℝ)=G (59/140:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (2/5:ℝ) (59/140:ℝ) (by norm_num)))
  rcases hs0 with hb0 | hb0
  ·
    exact profile_corner_59_140_mask1 p hlo hhi hb0
  ·
    exact profile_corner_59_140_mask0 p hlo hhi hb0

theorem corner_59_140 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (59/140:ℝ)≤(1/10:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(439/11219:ℝ)
    · exact small_corner_59_140 hΩ ha hroot hmin hs
    by_cases hl : (59/280:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (59/140:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_59_140] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_59_140 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_59_140] using no_positive_w0 hΩ hne (59/140:ℝ)
#print axioms corner_59_140

end Erdos361.W0CertifiedCorners
