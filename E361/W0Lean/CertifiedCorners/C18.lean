module
public import W0Lean.CertificateGroups.C18
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_67_220_mask0 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (7119/201599:ℝ)<a) (hhi : a<(67/440:ℝ))
    (hb0 : G (3/10:ℝ) = G (67/220:ℝ))
    : G (67/220:ℝ)≤(3/55:ℝ) := by
  by_cases hc0 : a≤(5/132:ℝ)
  · exact expanded_11adc8e35263aee0 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(93/2420:ℝ)
  · exact expanded_085d7ac91b63b832 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(7/180:ℝ)
  · exact expanded_3218b29e8add17fa p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(1/25:ℝ)
  · exact expanded_8ce5ac98c8130874 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(1/24:ℝ)
  · exact expanded_8b0d35542440afa1 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(378/8635:ℝ)
  · exact expanded_dcdda91d51f14678 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(2/45:ℝ)
  · exact expanded_60fc1da7c9ef184e p (le_trans (by norm_num) (not_le.mp hc5).le) hc6
  by_cases hc7 : a≤(7/150:ℝ)
  · exact expanded_507b7019ce099851 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(63/1265:ℝ)
  · exact expanded_59ae9aecd117bc5d p (le_trans (by norm_num) (not_le.mp hc7).le) hc8
  by_cases hc9 : a≤(1/20:ℝ)
  · exact expanded_01570d3f4d178b83 p (le_trans (by norm_num) (not_le.mp hc8).le) hc9
  by_cases hc10 : a≤(3/55:ℝ)
  · exact expanded_2e5b5ab0f3d4aecb p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(129/2255:ℝ)
  · exact expanded_09b566c1867e30df p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(7/120:ℝ)
  · exact expanded_5b44382193e4769b p (le_trans (by norm_num) (not_le.mp hc11).le) hc12
  by_cases hc13 : a≤(21157/354684:ℝ)
  · exact expanded_287c9b7010b3fe0f p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(3/50:ℝ)
  · exact expanded_dfbd1a982eade771 p (le_trans (by norm_num) (not_le.mp hc13).le) hc14
  by_cases hc15 : a≤(67/1100:ℝ)
  · exact expanded_e0ca6181e1a107be p (le_trans (by norm_num) (not_le.mp hc14).le) hc15
  by_cases hc16 : a≤(24/385:ℝ)
  · exact expanded_462c11aee635fde3 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(131/1980:ℝ)
  · exact expanded_3a59234c200a3798 p (le_trans (by norm_num) (not_le.mp hc16).le) hc17
  by_cases hc18 : a≤(1/15:ℝ)
  · exact expanded_2080d9772bc91d3f p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(47/660:ℝ)
  · exact expanded_41ffcbfa33056f94 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(13/180:ℝ)
  · exact expanded_04e5d57de832034c p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(4/55:ℝ)
  · exact expanded_11d2224462575674 p (le_trans (by norm_num) (not_le.mp hc20).le) hc21
  by_cases hc22 : a≤(7/96:ℝ)
  · exact expanded_f646e18088325787 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(193/2640:ℝ)
  · exact expanded_01c5a9f54c3be4f5 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(11/150:ℝ)
  · exact expanded_72abe89f672cfbf0 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(31/420:ℝ)
  · exact expanded_a9a579f41aa5331a p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(3/40:ℝ)
  · exact expanded_c8acf4b907669f69 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(67/880:ℝ)
  · exact expanded_fed076fb40a42ca3 p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(7/90:ℝ)
  · exact expanded_95fd1679572622ed p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(7/88:ℝ)
  · exact expanded_865c22800899a1c2 p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(1/12:ℝ)
  · exact expanded_0ec63ec20b191a16 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(29/330:ℝ)
  · exact expanded_57d3f3f64b4edf58 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(59/660:ℝ)
  · exact expanded_e8f2556316f78c9f p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(74/825:ℝ)
  · exact expanded_5d44ec57a8bbe5ba p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(79/880:ℝ)
  · exact expanded_d9371204d73e1ebe p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(1/11:ℝ)
  · exact expanded_5b45ef5c592ec02f p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(141/1540:ℝ)
  · exact expanded_bfba19a13f074c8d p (not_le.mp hc35).le hc36 hb0
  by_cases hc37 : a≤(11/120:ℝ)
  · exact expanded_3b04036c48189ba3 p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(8860069/96357360:ℝ)
  · exact expanded_09dedb1db2ee1ed6 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(41/440:ℝ)
  · exact expanded_87e40b9ebae65226 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39 hb0
  by_cases hc40 : a≤(7/75:ℝ)
  · exact expanded_0407649c492a945e p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(3/32:ℝ)
  · exact expanded_4723df56843a012f p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/330:ℝ)
  · exact expanded_d500675ae122ae3d p (le_trans (by norm_num) (not_le.mp hc41).le) hc42
  by_cases hc43 : a≤(17/180:ℝ)
  · exact expanded_2afb06bfbae18d9e p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(21/220:ℝ)
  · exact expanded_017e63b8ee6b77f0 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1/10:ℝ)
  · exact expanded_c7e817ec0a592ef6 p (not_le.mp hc44).le hc45
  by_cases hc46 : a≤(23/220:ℝ)
  · exact expanded_a805ee7bb1c12a4a p (not_le.mp hc45).le hc46
  by_cases hc47 : a≤(63/550:ℝ)
  · exact expanded_3cdcddc42f225117 p (not_le.mp hc46).le hc47
  by_cases hc48 : a≤(7/60:ℝ)
  · exact expanded_72194e6ae3f673f5 p (le_trans (by norm_num) (not_le.mp hc47).le) hc48
  by_cases hc49 : a≤(79/660:ℝ)
  · exact expanded_e6446847816610fd p (not_le.mp hc48).le hc49
  by_cases hc50 : a≤(4/33:ℝ)
  · exact expanded_5c887097a2966bb4 p (le_trans (by norm_num) (not_le.mp hc49).le) hc50
  by_cases hc51 : a≤(11/90:ℝ)
  · exact expanded_7ced85aecd35c9d4 p (not_le.mp hc50).le hc51
  by_cases hc52 : a≤(27/220:ℝ)
  · exact expanded_71ec12990132154b p (not_le.mp hc51).le hc52
  by_cases hc53 : a≤(1/8:ℝ)
  · exact expanded_fe54c304c359c46f p (not_le.mp hc52).le hc53 hb0
  by_cases hc54 : a≤(7/55:ℝ)
  · exact expanded_740b802aa4d0c979 p (not_le.mp hc53).le hc54 hb0
  by_cases hc55 : a≤(23/180:ℝ)
  · exact expanded_0a957a40dcb20c71 p (not_le.mp hc54).le hc55
  by_cases hc56 : a≤(77/600:ℝ)
  · exact expanded_6bb64b5abe8bf3c6 p (not_le.mp hc55).le hc56
  by_cases hc57 : a≤(17/132:ℝ)
  · exact expanded_fba71f48629f7efe p (not_le.mp hc56).le hc57
  by_cases hc58 : a≤(31/240:ℝ)
  · exact expanded_db170a45df2e41a7 p (not_le.mp hc57).le hc58
  by_cases hc59 : a≤(13/100:ℝ)
  · exact expanded_e4a68b80dc53d17d p (not_le.mp hc58).le hc59
  by_cases hc60 : a≤(61007/463320:ℝ)
  · exact expanded_471d5fb1b4314e9f p (not_le.mp hc59).le hc60
  by_cases hc61 : a≤(2/15:ℝ)
  · exact expanded_c0c2e5de5dc00fed p (le_trans (by norm_num) (not_le.mp hc60).le) hc61
  by_cases hc62 : a≤(91/660:ℝ)
  · exact expanded_2ba9b154915bef7c p (not_le.mp hc61).le hc62
  by_cases hc63 : a≤(13/90:ℝ)
  · exact expanded_cde4cad1ecfb0d66 p (not_le.mp hc62).le hc63
  by_cases hc64 : a≤(3/20:ℝ)
  · exact expanded_9c317ebe7c9a9e0a p (not_le.mp hc63).le hc64
  exact expanded_abe04cbe6d58bdea p (not_le.mp hc64).le hhi.le
theorem profile_corner_67_220_mask1 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (7119/201599:ℝ)<a) (hhi : a<(67/440:ℝ))
    (hb0 : G (3/10:ℝ) < G (67/220:ℝ))
    : G (67/220:ℝ)≤(3/55:ℝ) := by
  by_cases hc0 : a≤(5/132:ℝ)
  · exact expanded_11adc8e35263aee0 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(93/2420:ℝ)
  · exact expanded_085d7ac91b63b832 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(7/180:ℝ)
  · exact expanded_3218b29e8add17fa p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(1/25:ℝ)
  · exact expanded_8ce5ac98c8130874 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(1/24:ℝ)
  · exact expanded_8b0d35542440afa1 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(378/8635:ℝ)
  · exact expanded_dcdda91d51f14678 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(2/45:ℝ)
  · exact expanded_60fc1da7c9ef184e p (le_trans (by norm_num) (not_le.mp hc5).le) hc6
  by_cases hc7 : a≤(7/150:ℝ)
  · exact expanded_507b7019ce099851 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(63/1265:ℝ)
  · exact expanded_59ae9aecd117bc5d p (le_trans (by norm_num) (not_le.mp hc7).le) hc8
  by_cases hc9 : a≤(1/20:ℝ)
  · exact expanded_01570d3f4d178b83 p (le_trans (by norm_num) (not_le.mp hc8).le) hc9
  by_cases hc10 : a≤(3/55:ℝ)
  · exact expanded_2e5b5ab0f3d4aecb p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(129/2255:ℝ)
  · exact expanded_09b566c1867e30df p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(7/120:ℝ)
  · exact expanded_5b44382193e4769b p (le_trans (by norm_num) (not_le.mp hc11).le) hc12
  by_cases hc13 : a≤(21157/354684:ℝ)
  · exact expanded_287c9b7010b3fe0f p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(3/50:ℝ)
  · exact expanded_dfbd1a982eade771 p (le_trans (by norm_num) (not_le.mp hc13).le) hc14
  by_cases hc15 : a≤(67/1100:ℝ)
  · exact expanded_e0ca6181e1a107be p (le_trans (by norm_num) (not_le.mp hc14).le) hc15
  by_cases hc16 : a≤(24/385:ℝ)
  · exact expanded_462c11aee635fde3 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(131/1980:ℝ)
  · exact expanded_3a59234c200a3798 p (le_trans (by norm_num) (not_le.mp hc16).le) hc17
  by_cases hc18 : a≤(1/15:ℝ)
  · exact expanded_2080d9772bc91d3f p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(47/660:ℝ)
  · exact expanded_41ffcbfa33056f94 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(13/180:ℝ)
  · exact expanded_04e5d57de832034c p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(4/55:ℝ)
  · exact expanded_11d2224462575674 p (le_trans (by norm_num) (not_le.mp hc20).le) hc21
  by_cases hc22 : a≤(7/96:ℝ)
  · exact expanded_f646e18088325787 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(193/2640:ℝ)
  · exact expanded_01c5a9f54c3be4f5 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(11/150:ℝ)
  · exact expanded_72abe89f672cfbf0 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(31/420:ℝ)
  · exact expanded_a9a579f41aa5331a p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(3/40:ℝ)
  · exact expanded_c8acf4b907669f69 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(67/880:ℝ)
  · exact expanded_fed076fb40a42ca3 p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(7/90:ℝ)
  · exact expanded_95fd1679572622ed p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(7/88:ℝ)
  · exact expanded_865c22800899a1c2 p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(1/12:ℝ)
  · exact expanded_0ec63ec20b191a16 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(29/330:ℝ)
  · exact expanded_57d3f3f64b4edf58 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(59/660:ℝ)
  · exact expanded_e8f2556316f78c9f p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(74/825:ℝ)
  · exact expanded_5d44ec57a8bbe5ba p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(79/880:ℝ)
  · exact expanded_d9371204d73e1ebe p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(1/11:ℝ)
  · exact expanded_5b45ef5c592ec02f p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(181/1980:ℝ)
  · exact expanded_32013acf6fe524b0 p (not_le.mp hc35).le hc36 hb0
  by_cases hc37 : a≤(11/120:ℝ)
  · exact expanded_3b04036c48189ba3 p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(8860069/96357360:ℝ)
  · exact expanded_09dedb1db2ee1ed6 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(13/140:ℝ)
  · exact expanded_70cf326f83fa9cf0 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39 hb0
  by_cases hc40 : a≤(67/720:ℝ)
  · exact expanded_ad7c6bc0fdcb8078 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(7/75:ℝ)
  · exact expanded_0407649c492a945e p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(3/32:ℝ)
  · exact expanded_4723df56843a012f p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/330:ℝ)
  · exact expanded_d500675ae122ae3d p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(17/180:ℝ)
  · exact expanded_2afb06bfbae18d9e p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(21/220:ℝ)
  · exact expanded_017e63b8ee6b77f0 p (not_le.mp hc44).le hc45
  by_cases hc46 : a≤(1/10:ℝ)
  · exact expanded_c7e817ec0a592ef6 p (not_le.mp hc45).le hc46
  by_cases hc47 : a≤(23/220:ℝ)
  · exact expanded_a805ee7bb1c12a4a p (not_le.mp hc46).le hc47
  by_cases hc48 : a≤(63/550:ℝ)
  · exact expanded_3cdcddc42f225117 p (not_le.mp hc47).le hc48
  by_cases hc49 : a≤(7/60:ℝ)
  · exact expanded_72194e6ae3f673f5 p (le_trans (by norm_num) (not_le.mp hc48).le) hc49
  by_cases hc50 : a≤(79/660:ℝ)
  · exact expanded_e6446847816610fd p (not_le.mp hc49).le hc50
  by_cases hc51 : a≤(4/33:ℝ)
  · exact expanded_5c887097a2966bb4 p (le_trans (by norm_num) (not_le.mp hc50).le) hc51
  by_cases hc52 : a≤(11/90:ℝ)
  · exact expanded_7ced85aecd35c9d4 p (not_le.mp hc51).le hc52
  by_cases hc53 : a≤(27/220:ℝ)
  · exact expanded_71ec12990132154b p (not_le.mp hc52).le hc53
  by_cases hc54 : a≤(1/8:ℝ)
  · exact expanded_2a64f53c2db792fd p (not_le.mp hc53).le hc54 hb0
  by_cases hc55 : a≤(7/55:ℝ)
  · exact expanded_7dbf5002e8b6d711 p (not_le.mp hc54).le hc55 hb0
  by_cases hc56 : a≤(23/180:ℝ)
  · exact expanded_0a957a40dcb20c71 p (not_le.mp hc55).le hc56
  by_cases hc57 : a≤(77/600:ℝ)
  · exact expanded_6bb64b5abe8bf3c6 p (not_le.mp hc56).le hc57
  by_cases hc58 : a≤(17/132:ℝ)
  · exact expanded_fba71f48629f7efe p (not_le.mp hc57).le hc58
  by_cases hc59 : a≤(31/240:ℝ)
  · exact expanded_db170a45df2e41a7 p (not_le.mp hc58).le hc59
  by_cases hc60 : a≤(13/100:ℝ)
  · exact expanded_e4a68b80dc53d17d p (not_le.mp hc59).le hc60
  by_cases hc61 : a≤(61007/463320:ℝ)
  · exact expanded_471d5fb1b4314e9f p (not_le.mp hc60).le hc61
  by_cases hc62 : a≤(2/15:ℝ)
  · exact expanded_c0c2e5de5dc00fed p (le_trans (by norm_num) (not_le.mp hc61).le) hc62
  by_cases hc63 : a≤(91/660:ℝ)
  · exact expanded_2ba9b154915bef7c p (not_le.mp hc62).le hc63
  by_cases hc64 : a≤(13/90:ℝ)
  · exact expanded_cde4cad1ecfb0d66 p (not_le.mp hc63).le hc64
  by_cases hc65 : a≤(3/20:ℝ)
  · exact expanded_9c317ebe7c9a9e0a p (not_le.mp hc64).le hc65
  exact expanded_abe04cbe6d58bdea p (not_le.mp hc65).le hhi.le
theorem profile_corner_67_220 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (7119/201599:ℝ)<a) (hhi : a<(67/440:ℝ)) : G (67/220:ℝ)≤(3/55:ℝ) := by
  have hs0 : G (3/10:ℝ)<G (67/220:ℝ) ∨ G (3/10:ℝ)=G (67/220:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (3/10:ℝ) (67/220:ℝ) (by norm_num)))
  rcases hs0 with hb0 | hb0
  ·
    exact profile_corner_67_220_mask1 p hlo hhi hb0
  ·
    exact profile_corner_67_220_mask0 p hlo hhi hb0

theorem corner_67_220 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (67/220:ℝ)≤(3/55:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(7119/201599:ℝ)
    · exact small_corner_67_220 hΩ ha hroot hmin hs
    by_cases hl : (67/440:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (67/220:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_67_220] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_67_220 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_67_220] using no_positive_w0 hΩ hne (67/220:ℝ)
#print axioms corner_67_220

end Erdos361.W0CertifiedCorners
