module
public import W0Lean.SmallMinimum
public import W0Lean.SmallRange
public import W0Lean.AllCorners

@[expose] public section


/-! Generated rational corner thresholds, each proved from the actual-model
small-minimum estimate. No middle-interval certificate is assumed proved. -/
noncomputable section
open Set
namespace Erdos361.W0CornerReduction
open Erdos361.W0Contract Erdos361.W0Model Erdos361.W0SmallMinimum
open Erdos361.W0SmallRange Erdos361.W0Closure Erdos361.W0AllCorners
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

theorem small_corner_11_210 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(32129/1588019:ℝ)) : prefixMass Ω (11/210:ℝ)≤(1/420:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (11/210:ℝ)) (by norm_num) (by norm_num) 19 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_21_380 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(25839/1227779:ℝ)) : prefixMass Ω (21/380:ℝ)≤(1/380:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (21/380:ℝ)) (by norm_num) (by norm_num) 18 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_10_171 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(20519/936053:ℝ)) : prefixMass Ω (10/171:ℝ)≤(1/342:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (10/171:ℝ)) (by norm_num) (by norm_num) 17 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_19_306 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(16064/702575:ℝ)) : prefixMass Ω (19/306:ℝ)≤(1/306:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (19/306:ℝ)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_9_136 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(12375/518159:ℝ)) : prefixMass Ω (9/136:ℝ)≤(1/272:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (9/136:ℝ)) (by norm_num) (by norm_num) 15 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_17_240 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(9359/374639:ℝ)) : prefixMass Ω (17/240:ℝ)≤(1/240:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (17/240:ℝ)) (by norm_num) (by norm_num) 14 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_8_105 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(6929/264809:ℝ)) : prefixMass Ω (8/105:ℝ)≤(1/210:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (8/105:ℝ)) (by norm_num) (by norm_num) 13 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_15_182 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(5004/182363:ℝ)) : prefixMass Ω (15/182:ℝ)≤(1/182:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (15/182:ℝ)) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_7_78 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(3509/121835:ℝ)) : prefixMass Ω (7/78:ℝ)≤(1/156:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (7/78:ℝ)) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_13_132 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(2375/78539:ℝ)) : prefixMass Ω (13/132:ℝ)≤(1/132:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (13/132:ℝ)) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_6_55 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(1539/48509:ℝ)) : prefixMass Ω (6/55:ℝ)≤(1/110:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (6/55:ℝ)) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_11_90 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(944/28439:ℝ)) : prefixMass Ω (11/90:ℝ)≤(1/90:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (11/90:ℝ)) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_5_36 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(539/15623:ℝ)) : prefixMass Ω (5/36:ℝ)≤(1/72:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (5/36:ℝ)) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_9_56 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(279/7895:ℝ)) : prefixMass Ω (9/56:ℝ)≤(1/56:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (9/56:ℝ)) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_4_21 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(125/3569:ℝ)) : prefixMass Ω (4/21:ℝ)≤(1/42:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (4/21:ℝ)) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_7_30 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(44/1379:ℝ)) : prefixMass Ω (7/30:ℝ)≤(1/30:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (7/30:ℝ)) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_79_280 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(351/8191:ℝ)) : prefixMass Ω (79/280:ℝ)≤(1/20:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (79/280:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_921_3080 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(1513431/39797831:ℝ)) : prefixMass Ω (921/3080:ℝ)≤(3/56:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (921/3080:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_67_220 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(7119/201599:ℝ)) : prefixMass Ω (67/220:ℝ)≤(3/55:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (67/220:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_23_60 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(71/2171:ℝ)) : prefixMass Ω (23/60:ℝ)≤(1/12:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (23/60:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_59_140 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(439/11219:ℝ)) : prefixMass Ω (59/140:ℝ)≤(1/10:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (59/140:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]

theorem small_corner_37_84 (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hsmall : a≤(143/3923:ℝ)) : prefixMass Ω (37/84:ℝ)≤(3/28:ℝ) := by
  have hh := small_minimum_all hΩ ha hroot (by linarith only [ha, hsmall] : a≤1/2) hmin
    (d := (37/84:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith only [hh, hsmall]




end Erdos361.W0CornerReduction
