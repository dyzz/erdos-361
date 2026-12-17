module
public import EarlyTargetProfile
public import PPRClockPacking
public import C9Long.AnyRoot
public import W0Lean.Closed

@[expose] public section


set_option autoImplicit false

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.W0AllCorners Erdos361.W0CertifiedCorners
open ReturnCompletion
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q}

/-- Reuse the original scalar price at an actual bearing time without
requiring it to be the first positive time. -/
theorem bearing_time_anchor (hΩ : TargetAdmissible Ω ν)
    {a c D B : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hsmall : a ≤ c)
    (hroot : a ∈ Ω σ) (hqual : ν ∈ AddSubgroup.zmultiples σ)
    (n : ℕ) (hn : 2 ≤ n) (hD : 0 < D) (hDn : D ≤ 1/(n : ℝ))
    (hcoef : D^2/2 ≤ (2*(n : ℝ)-1)/(2*(n : ℝ)^2))
    (hprice : (1-c)*D^2/2 + (2*(n : ℝ)-1)*c/(2*(n : ℝ)^2) ≤ B) :
    prefixMass Ω D ≤ B := by
  apply (Erdos361.C9Long.any_bearing_root hΩ.toZeroFibre ha ha' hroot hqual n hn hD hDn).trans
  have he (s : ℝ) : (2*(n : ℝ)-1)*s/(2*(n : ℝ)^2) = s*((2*(n : ℝ)-1)/(2*(n : ℝ)^2)) := by
    ring
  rw [he] at hprice ⊢
  linarith only [hprice, mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr hcoef)]

private theorem qualified_minimum_anchor (hΩ : TargetAdmissible Ω ν) {a c D B : ℝ}
    (ha : LeastRoot.IsLeastPositive Ω a) (ha' : a ≤ 1/2)
    (hroot : a ∈ Ω σ) (hqual : ν ∈ AddSubgroup.zmultiples σ)
    (n : ℕ) (hn : 2 ≤ n) (hD : 0 < D) (hD' : D ≤ 1/2) (hDn : D ≤ 1/(n : ℝ))
    (hcoef : D^2/2 ≤ (2*(n : ℝ)-1)/(2*(n : ℝ)^2))
    (hprice : (1-c)*D^2/2 + (2*(n : ℝ)-1)*c/(2*(n : ℝ)^2) ≤ B)
    (hprofile : c < a → a < D/2 → prefixMass (completed Ω ν) D ≤ B)
    (hE : envelope D = B) : prefixMass Ω D ≤ B := by
  by_cases hs : a ≤ c
  · exact bearing_time_anchor hΩ ha.1 ha' hs hroot hqual n hn hD hDn hcoef hprice
  by_cases hm : a < D/2
  · rw [← completed_mass hΩ.toZeroFibre hD']
    exact hprofile (lt_of_not_ge hs) hm
  rw [← hE]
  exact prefixMass_le_envelope_of_qualifiedSingleBand hΩ hD hD'
    ⟨a, σ, ha, hroot, hqual, by linarith only [le_of_not_gt hm]⟩

/-- The actual minimum has a label whose cyclic subgroup contains the target. -/
def HasQualifiedMinimum (Ω : Q → Set ℝ) (ν : Q) : Prop :=
  ∃ a z, LeastRoot.IsLeastPositive Ω a ∧ a ∈ Ω z ∧ ν ∈ AddSubgroup.zmultiples z

/-- The entire original half-window under the actual qualified minimum.
The profile, all anchor prices, and propagation use the same original score. -/
theorem prefixMass_le_envelope_of_qualifiedMinimum (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (h : HasQualifiedMinimum Ω ν) :
    prefixMass Ω d ≤ envelope d := by
  obtain ⟨a, z, ha, hroot, hqual⟩ := h
  by_cases hsmall : d ≤ 1/20
  · exact prefixMass_le_envelope_of_qualified_minimum_small_time hΩ ha hroot hqual hd hsmall
  by_cases ha' : a ≤ 1/2
  swap
  · rw [LeastRoot.mass_zero_below hΩ ha (hd'.trans (le_of_not_ge ha'))]
    exact envelope_nonneg d
  have hp := EarlyTargetProfile.of_qualified_minimum hΩ.toZeroFibre ha.1 ha' hroot ha.2.2 hqual
  have anchor {c D B : ℝ} :=
    qualified_minimum_anchor (c := c) (D := D) (B := B) hΩ ha ha' hroot hqual
  refine Erdos361.W0Propagation.prefixMass_large_band Ω
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    d (le_of_not_ge hsmall) hd'
  · exact anchor (c := 32129/1588019) 19 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_11_210 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_11_210
  · exact anchor (c := 25839/1227779) 18 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_21_380 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_21_380
  · exact anchor (c := 20519/936053) 17 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_10_171 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_10_171
  · exact anchor (c := 16064/702575) 16 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_19_306 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_19_306
  · exact anchor (c := 12375/518159) 15 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_9_136 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_9_136
  · exact anchor (c := 9359/374639) 14 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_17_240 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_17_240
  · exact anchor (c := 6929/264809) 13 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_8_105 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_8_105
  · exact anchor (c := 5004/182363) 12 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_15_182 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_15_182
  · exact anchor (c := 3509/121835) 11 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_7_78 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_7_78
  · exact anchor (c := 2375/78539) 10 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_13_132 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_13_132
  · exact anchor (c := 1539/48509) 9 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_6_55 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_6_55
  · exact anchor (c := 944/28439) 8 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_11_90 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_11_90
  · exact anchor (c := 539/15623) 7 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_5_36 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_5_36
  · exact anchor (c := 279/7895) 6 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_9_56 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_9_56
  · exact anchor (c := 125/3569) 5 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_4_21 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_4_21
  · exact anchor (c := 44/1379) 4 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_7_30 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_7_30
  · exact anchor (c := 351/8191) 3 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_79_280 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_79_280
  · exact anchor (c := 1513431/39797831) 3 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_921_3080 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_921_3080
  · exact anchor (c := 7119/201599) 3 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_67_220 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_67_220
  · exact anchor (c := 71/2171) 2 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_23_60 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_23_60
  · exact anchor (c := 439/11219) 2 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_59_140 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_59_140
  · exact anchor (c := 143/3923) 2 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun hlo hhi => profile_corner_37_84 hp hlo (by first | with_reducible exact hhi | linarith only [hhi])) envelope_37_84

end Erdos361.Final

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.prefixMass_le_envelope_of_qualifiedMinimum

