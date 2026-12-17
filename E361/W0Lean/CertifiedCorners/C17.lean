module
public import W0Lean.CertificateGroups.C17
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_921_3080_mask0 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask1 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_b5654fefd61af557 p (not_le.mp hc26).le hc27 hb1 hb4 hb3 hb2 hb0
  by_cases hc28 : a≤(141/1540:ℝ)
  · exact expanded_4fa1fc382c1879b7 p (not_le.mp hc27).le hc28 hb1 hb4 hb3 hb2 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask2 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask3 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask4 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask5 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_6f26323911bd351d p (not_le.mp hc26).le hc27 hb1 hb4 hb3 hb2 hb0
  by_cases hc28 : a≤(141/1540:ℝ)
  · exact expanded_fa780f87af3de838 p (not_le.mp hc27).le hc28 hb1 hb4 hb3 hb2 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask6 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask7 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask8 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask9 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_24b33ac53877ce21 p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb3 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_cb7889e064233ccc p (not_le.mp hc27).le hc28 hb1 hb4 hb3 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask10 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask11 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask12 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask13 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_24b33ac53877ce21 p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb3 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_cb7889e064233ccc p (not_le.mp hc27).le hc28 hb1 hb4 hb3 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask14 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask15 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) = G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask16 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask17 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_cc8ce6ec76780a3f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_7d088d3427a74c06 p (not_le.mp hc27).le hc28 hb1 hb4 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask18 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask19 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask20 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask21 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_cc8ce6ec76780a3f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_7d088d3427a74c06 p (not_le.mp hc27).le hc28 hb1 hb4 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask22 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask23 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) = G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask24 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask25 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_cc8ce6ec76780a3f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_7d088d3427a74c06 p (not_le.mp hc27).le hc28 hb1 hb4 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask26 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask27 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) = G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask28 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask29 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) = G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_cc8ce6ec76780a3f p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb4 hb0
  by_cases hc28 : a≤(283/3080:ℝ)
  · exact expanded_7d088d3427a74c06 p (not_le.mp hc27).le hc28 hb1 hb4 hb0
  by_cases hc29 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc29).le) hc30
  by_cases hc31 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc38).le) hc39
  by_cases hc40 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc44).le hc45
  exact expanded_fdd197851b52522d p (not_le.mp hc45).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask30 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) = G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(1/11:ℝ)
  · exact expanded_ad3d50df6437deb2 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26 hb0
  by_cases hc27 : a≤(283/3080:ℝ)
  · exact expanded_eadbb98e747e446b p (not_le.mp hc26).le hc27 hb0
  by_cases hc28 : a≤(13/140:ℝ)
  · exact expanded_1c44973d317e931f p (le_trans (by norm_num) (not_le.mp hc27).le) hc28
  by_cases hc29 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc33).le) hc34
  by_cases hc35 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc34).le) hc35
  by_cases hc36 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc42).le) hc43
  by_cases hc44 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc43).le hc44
  exact expanded_fdd197851b52522d p (not_le.mp hc44).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080_mask31 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ))
    (hb0 : G (2/7:ℝ) < G (921/3080:ℝ))
    (hb1 : G (3/22:ℝ) < G (8/55:ℝ))
    (hb2 : G (6/55:ℝ) < G (7/55:ℝ))
    (hb3 : G (7/55:ℝ) < G (3/22:ℝ))
    (hb4 : G (8/55:ℝ) < G (9/55:ℝ))
    : G (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hc0 : a≤(4/105:ℝ)
  · exact expanded_170f3e77c3f616df p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(7/180:ℝ)
  · exact expanded_48cb4bc306eaa896 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(761/18480:ℝ)
  · exact expanded_423da47a81e7e837 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_e409b486eaa20c3f p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(13/300:ℝ)
  · exact expanded_a4ab5fdf801a0234 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(2/45:ℝ)
  · exact expanded_a63a5bc5f27db4ea p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_388fa22daed8d05a p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(151/3080:ℝ)
  · exact expanded_ed416f67849be5c1 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/20:ℝ)
  · exact expanded_70b82b294e47b797 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1069/18480:ℝ)
  · exact expanded_ab5d42d4c79bc0c8 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(7/120:ℝ)
  · exact expanded_69d299a43aa46c73 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1087/18480:ℝ)
  · exact expanded_4f473c51a0c8aae2 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(921/15400:ℝ)
  · exact expanded_bd5b949524512ef0 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(3/50:ℝ)
  · exact expanded_10c2e1b4126fc587 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(1/15:ℝ)
  · exact expanded_0d7926264713cb26 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(1/14:ℝ)
  · exact expanded_1aaec8abe9984105 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(13/180:ℝ)
  · exact expanded_6cedd46c883ed2f9 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/400:ℝ)
  · exact expanded_052b75901b53563f p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(11/150:ℝ)
  · exact expanded_5d32688dc3a92110 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(921/12320:ℝ)
  · exact expanded_efaa608d30b9c550 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(3/40:ℝ)
  · exact expanded_6931e82cf54adb76 p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_3585cb3b8a174c9e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1531/18480:ℝ)
  · exact expanded_46b3c0522c42a9d7 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(1/12:ℝ)
  · exact expanded_c2b7f26a6cdf1b51 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(5/56:ℝ)
  · exact expanded_7e3a6cdb07f0e9b7 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(9/100:ℝ)
  · exact expanded_c934d421d8eb95c1 p (le_trans (by norm_num) (not_le.mp hc24).le) hc25
  by_cases hc26 : a≤(19/210:ℝ)
  · exact expanded_ad7f7ab866e93bb7 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(1/11:ℝ)
  · exact expanded_3ecc049e9866dc8e p (le_trans (by norm_num) (not_le.mp hc26).le) hc27 hb1 hb0
  by_cases hc28 : a≤(247/2695:ℝ)
  · exact expanded_0a7d126119f6b91f p (not_le.mp hc27).le hc28 hb1 hb0
  by_cases hc29 : a≤(11/120:ℝ)
  · exact expanded_51b10c296a25f880 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(13/140:ℝ)
  · exact expanded_2760a00f1cb513a5 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(17/180:ℝ)
  · exact expanded_3e338f4d75fbcd04 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(61/616:ℝ)
  · exact expanded_323af1bfeee55254 p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(307/3080:ℝ)
  · exact expanded_e763deda384bfdc4 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(1/10:ℝ)
  · exact expanded_4f083387ccf281dc p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(33/280:ℝ)
  · exact expanded_288391092a558222 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(557/4620:ℝ)
  · exact expanded_2e70814b372ddcb7 p (le_trans (by norm_num) (not_le.mp hc35).le) hc36
  by_cases hc37 : a≤(11/90:ℝ)
  · exact expanded_b18ee76db7189a0c p (le_trans (by norm_num) (not_le.mp hc36).le) hc37
  by_cases hc38 : a≤(37/300:ℝ)
  · exact expanded_e9ee083bb3c88790 p (not_le.mp hc37).le hc38
  by_cases hc39 : a≤(12029/97020:ℝ)
  · exact expanded_7d8f5010e1800d46 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(767/6160:ℝ)
  · exact expanded_6af04ec929e01af4 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40
  by_cases hc41 : a≤(1/8:ℝ)
  · exact expanded_c33ee1fa65fcae62 p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(19/150:ℝ)
  · exact expanded_c1c83b2d47cd35a7 p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(23/180:ℝ)
  · exact expanded_a0b6ea286700decb p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(31/240:ℝ)
  · exact expanded_c1c499cc1c2935b1 p (not_le.mp hc43).le hc44
  by_cases hc45 : a≤(1223/9240:ℝ)
  · exact expanded_2895e37c41a082e9 p (le_trans (by norm_num) (not_le.mp hc44).le) hc45
  by_cases hc46 : a≤(2/15:ℝ)
  · exact expanded_4510c97328bed6df p (not_le.mp hc45).le hc46
  exact expanded_fdd197851b52522d p (not_le.mp hc46).le (le_trans hhi.le (by norm_num))
theorem profile_corner_921_3080 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1513431/39797831:ℝ)<a) (hhi : a<(921/6160:ℝ)) : G (921/3080:ℝ)≤(3/56:ℝ) := by
  have hs0 : G (2/7:ℝ)<G (921/3080:ℝ) ∨ G (2/7:ℝ)=G (921/3080:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (2/7:ℝ) (921/3080:ℝ) (by norm_num)))
  have hs1 : G (3/22:ℝ)<G (8/55:ℝ) ∨ G (3/22:ℝ)=G (8/55:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (3/22:ℝ) (8/55:ℝ) (by norm_num)))
  have hs2 : G (6/55:ℝ)<G (7/55:ℝ) ∨ G (6/55:ℝ)=G (7/55:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (6/55:ℝ) (7/55:ℝ) (by norm_num)))
  have hs3 : G (7/55:ℝ)<G (3/22:ℝ) ∨ G (7/55:ℝ)=G (3/22:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (7/55:ℝ) (3/22:ℝ) (by norm_num)))
  have hs4 : G (8/55:ℝ)<G (9/55:ℝ) ∨ G (8/55:ℝ)=G (9/55:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (8/55:ℝ) (9/55:ℝ) (by norm_num)))
  rcases hs0 with hb0 | hb0
  ·
    rcases hs1 with hb1 | hb1
    ·
      rcases hs2 with hb2 | hb2
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask31 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask15 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask23 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask7 p hlo hhi hb0 hb1 hb2 hb3 hb4
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask27 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask11 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask19 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask3 p hlo hhi hb0 hb1 hb2 hb3 hb4
    ·
      rcases hs2 with hb2 | hb2
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask29 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask13 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask21 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask5 p hlo hhi hb0 hb1 hb2 hb3 hb4
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask25 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask9 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask17 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask1 p hlo hhi hb0 hb1 hb2 hb3 hb4
  ·
    rcases hs1 with hb1 | hb1
    ·
      rcases hs2 with hb2 | hb2
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask30 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask14 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask22 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask6 p hlo hhi hb0 hb1 hb2 hb3 hb4
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask26 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask10 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask18 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask2 p hlo hhi hb0 hb1 hb2 hb3 hb4
    ·
      rcases hs2 with hb2 | hb2
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask28 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask12 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask20 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask4 p hlo hhi hb0 hb1 hb2 hb3 hb4
      ·
        rcases hs3 with hb3 | hb3
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask24 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask8 p hlo hhi hb0 hb1 hb2 hb3 hb4
        ·
          rcases hs4 with hb4 | hb4
          ·
            exact profile_corner_921_3080_mask16 p hlo hhi hb0 hb1 hb2 hb3 hb4
          ·
            exact profile_corner_921_3080_mask0 p hlo hhi hb0 hb1 hb2 hb3 hb4

theorem corner_921_3080 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (921/3080:ℝ)≤(3/56:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(1513431/39797831:ℝ)
    · exact small_corner_921_3080 hΩ ha hroot hmin hs
    by_cases hl : (921/6160:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (921/3080:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_921_3080] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_921_3080 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_921_3080] using no_positive_w0 hΩ hne (921/3080:ℝ)
#print axioms corner_921_3080

end Erdos361.W0CertifiedCorners
