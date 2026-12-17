module
public import W0Lean.CertificateGroups.C21
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_37_84_mask0 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (143/3923:ℝ)<a) (hhi : a<(37/168:ℝ))
    (hb0 : G (3/7:ℝ) = G (37/84:ℝ))
    (hb1 : G (5/28:ℝ) = G (4/21:ℝ))
    : G (37/84:ℝ)≤(3/28:ℝ) := by
  by_cases hc0 : a≤(5/112:ℝ)
  · exact expanded_cad774ac2275fdf0 p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(17/336:ℝ)
  · exact expanded_849781cf4428d78b p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(19/336:ℝ)
  · exact expanded_5b899e28e33a320c p (le_trans (by norm_num) (not_le.mp hc1).le) hc2 hb0
  by_cases hc3 : a≤(1/16:ℝ)
  · exact expanded_629cdd8a14edcd8b p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(1/14:ℝ)
  · exact expanded_7a2924bcdbadb384 p (not_le.mp hc3).le hc4 hb0
  by_cases hc5 : a≤(1/12:ℝ)
  · exact expanded_cd8e782c09396bcc p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(11/112:ℝ)
  · exact expanded_a1baceacb786d0d6 p (not_le.mp hc5).le hc6 hb0
  by_cases hc7 : a≤(83/840:ℝ)
  · exact expanded_c5a1ce217fe7db56 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/10:ℝ)
  · exact expanded_73a082f80d06da27 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(353/3528:ℝ)
  · exact expanded_f72b6125acc3e5fa p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(101/1008:ℝ)
  · exact expanded_b1f0e82a0007cf92 p (le_trans (by norm_num) (not_le.mp hc9).le) hc10
  by_cases hc11 : a≤(19/189:ℝ)
  · exact expanded_bbb7d9a80800c581 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(355/3528:ℝ)
  · exact expanded_889063b89957e43f p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(29/288:ℝ)
  · exact expanded_2c5e35f7944b1a0e p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(457/4536:ℝ)
  · exact expanded_dec2a6a0982d8464 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(127/1260:ℝ)
  · exact expanded_c2144aa93abeeda5 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(305/3024:ℝ)
  · exact expanded_7198c211c57163f6 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(89/882:ℝ)
  · exact expanded_319c3b9c228dbc64 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(229/2268:ℝ)
  · exact expanded_996af0f720bddec2 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(17/168:ℝ)
  · exact expanded_e6cb5619c826fd2b p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(179/1764:ℝ)
  · exact expanded_ad789e0ba7185f7b p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(32/315:ℝ)
  · exact expanded_a1b7541ff6ca0a9b p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(11/108:ℝ)
  · exact expanded_28f0b1e9dbd4c5c0 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(5/49:ℝ)
  · exact expanded_0bd689d4408c3e5e p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(103/1008:ℝ)
  · exact expanded_6e0d0c250406f0ff p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(43/420:ℝ)
  · exact expanded_7359aa13ee5e3d26 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(155/1512:ℝ)
  · exact expanded_1ad8e1582dfca173 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(13/126:ℝ)
  · exact expanded_fa770324b6724c1a p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(5/48:ℝ)
  · exact expanded_79f985c9c983c307 p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(1/8:ℝ)
  · exact expanded_5577392197a77166 p (not_le.mp hc28).le hc29 hb0
  by_cases hc30 : a≤(1/7:ℝ)
  · exact expanded_e06080da2db6acbe p (not_le.mp hc29).le hc30 hb0
  by_cases hc31 : a≤(1/6:ℝ)
  · exact expanded_1616f7011289e7eb p (not_le.mp hc30).le hc31 hb0
  by_cases hc32 : a≤(17/84:ℝ)
  · exact expanded_781a2dda9f2ee4e2 p (not_le.mp hc31).le hc32 hb0
  exact expanded_3bce803354bf3730 p (le_trans (by norm_num) (not_le.mp hc32).le) hhi.le hb0
theorem profile_corner_37_84_mask1 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (143/3923:ℝ)<a) (hhi : a<(37/168:ℝ))
    (hb0 : G (3/7:ℝ) < G (37/84:ℝ))
    (hb1 : G (5/28:ℝ) = G (4/21:ℝ))
    : G (37/84:ℝ)≤(3/28:ℝ) := by
  by_cases hc0 : a≤(1/24:ℝ)
  · exact expanded_1fefa86bac1d86ff p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(5/112:ℝ)
  · exact expanded_bffecab889f76bdf p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(1/21:ℝ)
  · exact expanded_100de3f2e8454461 p (not_le.mp hc1).le hc2 hb0
  by_cases hc3 : a≤(1/20:ℝ)
  · exact expanded_017cb4054aeb34ce p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(3/56:ℝ)
  · exact expanded_dad856d9281c05c4 p (le_trans (by norm_num) (not_le.mp hc3).le) hc4 hb0
  by_cases hc5 : a≤(19/336:ℝ)
  · exact expanded_a10b956966126f62 p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(5/84:ℝ)
  · exact expanded_bd0c9d8d160fd426 p (not_le.mp hc5).le hc6 hb0
  by_cases hc7 : a≤(1/16:ℝ)
  · exact expanded_cf3ca7f46b67af9f p (not_le.mp hc6).le hc7 hb0
  by_cases hc8 : a≤(11/168:ℝ)
  · exact expanded_3eaf5603503f7e10 p (not_le.mp hc7).le hc8 hb0
  by_cases hc9 : a≤(1/14:ℝ)
  · exact expanded_bc4bee9251560c10 p (not_le.mp hc8).le hc9 hb0
  by_cases hc10 : a≤(13/168:ℝ)
  · exact expanded_fafebf97f81d44f1 p (not_le.mp hc9).le hc10 hb0
  by_cases hc11 : a≤(1/12:ℝ)
  · exact expanded_ea2a23a24374694c p (not_le.mp hc10).le hc11 hb0
  by_cases hc12 : a≤(5/56:ℝ)
  · exact expanded_0c82b229318a1be0 p (not_le.mp hc11).le hc12 hb0
  by_cases hc13 : a≤(31/336:ℝ)
  · exact expanded_7275f6ae46b55764 p (not_le.mp hc12).le hc13 hb0
  by_cases hc14 : a≤(11/112:ℝ)
  · exact expanded_4b96ba0ca389ec14 p (not_le.mp hc13).le hc14 hb0
  by_cases hc15 : a≤(83/840:ℝ)
  · exact expanded_c5a1ce217fe7db56 p (le_trans (by norm_num) (not_le.mp hc14).le) hc15
  by_cases hc16 : a≤(1/10:ℝ)
  · exact expanded_73a082f80d06da27 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(353/3528:ℝ)
  · exact expanded_f72b6125acc3e5fa p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(101/1008:ℝ)
  · exact expanded_b1f0e82a0007cf92 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(19/189:ℝ)
  · exact expanded_bbb7d9a80800c581 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(355/3528:ℝ)
  · exact expanded_889063b89957e43f p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(29/288:ℝ)
  · exact expanded_2c5e35f7944b1a0e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(457/4536:ℝ)
  · exact expanded_dec2a6a0982d8464 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(127/1260:ℝ)
  · exact expanded_c2144aa93abeeda5 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(305/3024:ℝ)
  · exact expanded_7198c211c57163f6 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(89/882:ℝ)
  · exact expanded_319c3b9c228dbc64 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(229/2268:ℝ)
  · exact expanded_996af0f720bddec2 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(17/168:ℝ)
  · exact expanded_e6cb5619c826fd2b p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(179/1764:ℝ)
  · exact expanded_ad789e0ba7185f7b p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(32/315:ℝ)
  · exact expanded_a1b7541ff6ca0a9b p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(11/108:ℝ)
  · exact expanded_28f0b1e9dbd4c5c0 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(5/49:ℝ)
  · exact expanded_0bd689d4408c3e5e p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(103/1008:ℝ)
  · exact expanded_6e0d0c250406f0ff p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(43/420:ℝ)
  · exact expanded_7359aa13ee5e3d26 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(155/1512:ℝ)
  · exact expanded_1ad8e1582dfca173 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(13/126:ℝ)
  · exact expanded_fa770324b6724c1a p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(5/48:ℝ)
  · exact expanded_79f985c9c983c307 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(11/105:ℝ)
  · exact expanded_5e5c8206bf02a248 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(37/336:ℝ)
  · exact expanded_7a1d3af23074da57 p (not_le.mp hc37).le hc38 hb0
  by_cases hc39 : a≤(13/112:ℝ)
  · exact expanded_a3ba59e486bd1319 p (not_le.mp hc38).le hc39 hb0
  by_cases hc40 : a≤(5/42:ℝ)
  · exact expanded_1942df7736038f36 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40 hb0
  by_cases hc41 : a≤(41/336:ℝ)
  · exact expanded_cd7dec7e93ecda53 p (not_le.mp hc40).le hc41 hb0
  by_cases hc42 : a≤(1/8:ℝ)
  · exact expanded_538fc4e0920d77fc p (not_le.mp hc41).le hc42 hb0
  by_cases hc43 : a≤(43/336:ℝ)
  · exact expanded_2b4f604c5c705d48 p (not_le.mp hc42).le hc43 hb1 hb0
  by_cases hc44 : a≤(11/84:ℝ)
  · exact expanded_0f63b1c90c597174 p (not_le.mp hc43).le hc44 hb0
  by_cases hc45 : a≤(15/112:ℝ)
  · exact expanded_5c47bcb5228925a4 p (not_le.mp hc44).le hc45 hb0
  by_cases hc46 : a≤(1/7:ℝ)
  · exact expanded_a372bc206a4937c5 p (not_le.mp hc45).le hc46 hb0
  by_cases hc47 : a≤(1/6:ℝ)
  · exact expanded_055f99355b540798 p (not_le.mp hc46).le hc47 hb0
  by_cases hc48 : a≤(31/168:ℝ)
  · exact expanded_52056a9a42b7ad48 p (not_le.mp hc47).le hc48 hb0
  by_cases hc49 : a≤(17/84:ℝ)
  · exact expanded_68f384a3121177a2 p (not_le.mp hc48).le hc49 hb0
  exact expanded_a1fcb6deacd27dda p (le_trans (by norm_num) (not_le.mp hc49).le) hhi.le hb0
theorem profile_corner_37_84_mask2 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (143/3923:ℝ)<a) (hhi : a<(37/168:ℝ))
    (hb0 : G (3/7:ℝ) = G (37/84:ℝ))
    (hb1 : G (5/28:ℝ) < G (4/21:ℝ))
    : G (37/84:ℝ)≤(3/28:ℝ) := by
  by_cases hc0 : a≤(5/112:ℝ)
  · exact expanded_cad774ac2275fdf0 p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(17/336:ℝ)
  · exact expanded_849781cf4428d78b p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(19/336:ℝ)
  · exact expanded_5b899e28e33a320c p (le_trans (by norm_num) (not_le.mp hc1).le) hc2 hb0
  by_cases hc3 : a≤(1/16:ℝ)
  · exact expanded_629cdd8a14edcd8b p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(1/14:ℝ)
  · exact expanded_7a2924bcdbadb384 p (not_le.mp hc3).le hc4 hb0
  by_cases hc5 : a≤(1/12:ℝ)
  · exact expanded_cd8e782c09396bcc p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(11/112:ℝ)
  · exact expanded_a1baceacb786d0d6 p (not_le.mp hc5).le hc6 hb0
  by_cases hc7 : a≤(83/840:ℝ)
  · exact expanded_c5a1ce217fe7db56 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(1/10:ℝ)
  · exact expanded_73a082f80d06da27 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(353/3528:ℝ)
  · exact expanded_f72b6125acc3e5fa p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(101/1008:ℝ)
  · exact expanded_b1f0e82a0007cf92 p (le_trans (by norm_num) (not_le.mp hc9).le) hc10
  by_cases hc11 : a≤(19/189:ℝ)
  · exact expanded_bbb7d9a80800c581 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(355/3528:ℝ)
  · exact expanded_889063b89957e43f p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(29/288:ℝ)
  · exact expanded_2c5e35f7944b1a0e p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(457/4536:ℝ)
  · exact expanded_dec2a6a0982d8464 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(127/1260:ℝ)
  · exact expanded_c2144aa93abeeda5 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(305/3024:ℝ)
  · exact expanded_7198c211c57163f6 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(89/882:ℝ)
  · exact expanded_319c3b9c228dbc64 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(229/2268:ℝ)
  · exact expanded_996af0f720bddec2 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(17/168:ℝ)
  · exact expanded_e6cb5619c826fd2b p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(179/1764:ℝ)
  · exact expanded_ad789e0ba7185f7b p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(32/315:ℝ)
  · exact expanded_a1b7541ff6ca0a9b p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(11/108:ℝ)
  · exact expanded_28f0b1e9dbd4c5c0 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(5/49:ℝ)
  · exact expanded_0bd689d4408c3e5e p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(103/1008:ℝ)
  · exact expanded_6e0d0c250406f0ff p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(43/420:ℝ)
  · exact expanded_7359aa13ee5e3d26 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(155/1512:ℝ)
  · exact expanded_1ad8e1582dfca173 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(13/126:ℝ)
  · exact expanded_fa770324b6724c1a p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(5/48:ℝ)
  · exact expanded_79f985c9c983c307 p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(1/8:ℝ)
  · exact expanded_5577392197a77166 p (not_le.mp hc28).le hc29 hb0
  by_cases hc30 : a≤(1/7:ℝ)
  · exact expanded_e06080da2db6acbe p (not_le.mp hc29).le hc30 hb0
  by_cases hc31 : a≤(1/6:ℝ)
  · exact expanded_1616f7011289e7eb p (not_le.mp hc30).le hc31 hb0
  by_cases hc32 : a≤(17/84:ℝ)
  · exact expanded_781a2dda9f2ee4e2 p (not_le.mp hc31).le hc32 hb0
  exact expanded_3bce803354bf3730 p (le_trans (by norm_num) (not_le.mp hc32).le) hhi.le hb0
theorem profile_corner_37_84_mask3 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (143/3923:ℝ)<a) (hhi : a<(37/168:ℝ))
    (hb0 : G (3/7:ℝ) < G (37/84:ℝ))
    (hb1 : G (5/28:ℝ) < G (4/21:ℝ))
    : G (37/84:ℝ)≤(3/28:ℝ) := by
  by_cases hc0 : a≤(1/24:ℝ)
  · exact expanded_1fefa86bac1d86ff p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(5/112:ℝ)
  · exact expanded_bffecab889f76bdf p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(1/21:ℝ)
  · exact expanded_100de3f2e8454461 p (not_le.mp hc1).le hc2 hb0
  by_cases hc3 : a≤(1/20:ℝ)
  · exact expanded_017cb4054aeb34ce p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(3/56:ℝ)
  · exact expanded_dad856d9281c05c4 p (le_trans (by norm_num) (not_le.mp hc3).le) hc4 hb0
  by_cases hc5 : a≤(19/336:ℝ)
  · exact expanded_a10b956966126f62 p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(5/84:ℝ)
  · exact expanded_bd0c9d8d160fd426 p (not_le.mp hc5).le hc6 hb0
  by_cases hc7 : a≤(1/16:ℝ)
  · exact expanded_cf3ca7f46b67af9f p (not_le.mp hc6).le hc7 hb0
  by_cases hc8 : a≤(11/168:ℝ)
  · exact expanded_3eaf5603503f7e10 p (not_le.mp hc7).le hc8 hb0
  by_cases hc9 : a≤(1/14:ℝ)
  · exact expanded_bc4bee9251560c10 p (not_le.mp hc8).le hc9 hb0
  by_cases hc10 : a≤(13/168:ℝ)
  · exact expanded_fafebf97f81d44f1 p (not_le.mp hc9).le hc10 hb0
  by_cases hc11 : a≤(1/12:ℝ)
  · exact expanded_ea2a23a24374694c p (not_le.mp hc10).le hc11 hb0
  by_cases hc12 : a≤(5/56:ℝ)
  · exact expanded_0c82b229318a1be0 p (not_le.mp hc11).le hc12 hb0
  by_cases hc13 : a≤(31/336:ℝ)
  · exact expanded_7275f6ae46b55764 p (not_le.mp hc12).le hc13 hb0
  by_cases hc14 : a≤(11/112:ℝ)
  · exact expanded_4b96ba0ca389ec14 p (not_le.mp hc13).le hc14 hb0
  by_cases hc15 : a≤(83/840:ℝ)
  · exact expanded_c5a1ce217fe7db56 p (le_trans (by norm_num) (not_le.mp hc14).le) hc15
  by_cases hc16 : a≤(1/10:ℝ)
  · exact expanded_73a082f80d06da27 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(353/3528:ℝ)
  · exact expanded_f72b6125acc3e5fa p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(101/1008:ℝ)
  · exact expanded_b1f0e82a0007cf92 p (le_trans (by norm_num) (not_le.mp hc17).le) hc18
  by_cases hc19 : a≤(19/189:ℝ)
  · exact expanded_bbb7d9a80800c581 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(355/3528:ℝ)
  · exact expanded_889063b89957e43f p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(29/288:ℝ)
  · exact expanded_2c5e35f7944b1a0e p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(457/4536:ℝ)
  · exact expanded_dec2a6a0982d8464 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(127/1260:ℝ)
  · exact expanded_c2144aa93abeeda5 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(305/3024:ℝ)
  · exact expanded_7198c211c57163f6 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(89/882:ℝ)
  · exact expanded_319c3b9c228dbc64 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(229/2268:ℝ)
  · exact expanded_996af0f720bddec2 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(17/168:ℝ)
  · exact expanded_e6cb5619c826fd2b p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(179/1764:ℝ)
  · exact expanded_ad789e0ba7185f7b p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(32/315:ℝ)
  · exact expanded_a1b7541ff6ca0a9b p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(11/108:ℝ)
  · exact expanded_28f0b1e9dbd4c5c0 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(5/49:ℝ)
  · exact expanded_0bd689d4408c3e5e p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(103/1008:ℝ)
  · exact expanded_6e0d0c250406f0ff p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(43/420:ℝ)
  · exact expanded_7359aa13ee5e3d26 p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(155/1512:ℝ)
  · exact expanded_1ad8e1582dfca173 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(13/126:ℝ)
  · exact expanded_fa770324b6724c1a p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(5/48:ℝ)
  · exact expanded_79f985c9c983c307 p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(11/105:ℝ)
  · exact expanded_5e5c8206bf02a248 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(37/336:ℝ)
  · exact expanded_7a1d3af23074da57 p (not_le.mp hc37).le hc38 hb0
  by_cases hc39 : a≤(13/112:ℝ)
  · exact expanded_a3ba59e486bd1319 p (not_le.mp hc38).le hc39 hb0
  by_cases hc40 : a≤(5/42:ℝ)
  · exact expanded_1942df7736038f36 p (le_trans (by norm_num) (not_le.mp hc39).le) hc40 hb0
  by_cases hc41 : a≤(41/336:ℝ)
  · exact expanded_cd7dec7e93ecda53 p (not_le.mp hc40).le hc41 hb0
  by_cases hc42 : a≤(1/8:ℝ)
  · exact expanded_538fc4e0920d77fc p (not_le.mp hc41).le hc42 hb0
  by_cases hc43 : a≤(43/336:ℝ)
  · exact expanded_e4c1cf9be502ec66 p (not_le.mp hc42).le hc43 hb1 hb0
  by_cases hc44 : a≤(11/84:ℝ)
  · exact expanded_0f63b1c90c597174 p (not_le.mp hc43).le hc44 hb0
  by_cases hc45 : a≤(15/112:ℝ)
  · exact expanded_5c47bcb5228925a4 p (not_le.mp hc44).le hc45 hb0
  by_cases hc46 : a≤(1/7:ℝ)
  · exact expanded_a372bc206a4937c5 p (not_le.mp hc45).le hc46 hb0
  by_cases hc47 : a≤(1/6:ℝ)
  · exact expanded_055f99355b540798 p (not_le.mp hc46).le hc47 hb0
  by_cases hc48 : a≤(31/168:ℝ)
  · exact expanded_52056a9a42b7ad48 p (not_le.mp hc47).le hc48 hb0
  by_cases hc49 : a≤(17/84:ℝ)
  · exact expanded_68f384a3121177a2 p (not_le.mp hc48).le hc49 hb0
  exact expanded_a1fcb6deacd27dda p (le_trans (by norm_num) (not_le.mp hc49).le) hhi.le hb0
theorem profile_corner_37_84 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (143/3923:ℝ)<a) (hhi : a<(37/168:ℝ)) : G (37/84:ℝ)≤(3/28:ℝ) := by
  have hs0 : G (3/7:ℝ)<G (37/84:ℝ) ∨ G (3/7:ℝ)=G (37/84:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (3/7:ℝ) (37/84:ℝ) (by norm_num)))
  have hs1 : G (5/28:ℝ)<G (4/21:ℝ) ∨ G (5/28:ℝ)=G (4/21:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (5/28:ℝ) (4/21:ℝ) (by norm_num)))
  rcases hs0 with hb0 | hb0
  ·
    rcases hs1 with hb1 | hb1
    ·
      exact profile_corner_37_84_mask3 p hlo hhi hb0 hb1
    ·
      exact profile_corner_37_84_mask1 p hlo hhi hb0 hb1
  ·
    rcases hs1 with hb1 | hb1
    ·
      exact profile_corner_37_84_mask2 p hlo hhi hb0 hb1
    ·
      exact profile_corner_37_84_mask0 p hlo hhi hb0 hb1

theorem corner_37_84 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (37/84:ℝ)≤(3/28:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(143/3923:ℝ)
    · exact small_corner_37_84 hΩ ha hroot hmin hs
    by_cases hl : (37/168:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (37/84:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_37_84] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_37_84 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_37_84] using no_positive_w0 hΩ hne (37/84:ℝ)
#print axioms corner_37_84

end Erdos361.W0CertifiedCorners
