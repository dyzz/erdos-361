module
public import Leanify.B5.Defs

@[expose] public section


/-! merged module `Leanify.B5.Core` (cj_cluster): `Leanify.B5.Bands`, `Leanify.B5.Core` -/

section
-- from `Leanify.B5.Bands`
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Leanify.B5
open Erdos361.W0Contract Erdos361.W0Foundations CoreJiaR7Counted

theorem band_0 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 0) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 0 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 0 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  have hb := intervalMass_gamma_le_sum 0 0 (d := d) (by
    intro i hi
    have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_left (by linarith only [hb, hhi, hd, h1])

theorem band_1 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 1) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 1 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum 1 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR]) (by norm_num; linarith only [h1])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h2, hd, h1]))
  have hb := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h2])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_right (by linarith only [hb, hhi, hd, h2]))

theorem band_2 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 2) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 2 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 2 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h1, hd, h0]))
  by_cases h2 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 2 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h2, hd, h1]))
  have hb := intervalMass_gamma_le_sum 2 1 (d := d) (by
    intro i hi
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_left (by linarith only [hb, hhi, hd, h2])

theorem band_3 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 3) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 3 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 3 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (2/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 3 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h3, hd, h2]))
  have hb := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h3])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h3]))

theorem band_4 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 4) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/6 : ℝ)
  · have hb := intervalMass_gamma_le_sum 4 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 4 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 4 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum 4 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (2/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 4 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR]) (by norm_num; linarith only [h3])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h4, hd, h3]))
  by_cases h5 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 4 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h5, hd, h4]))
  have hb := intervalMass_gamma_le_sum 4 2 (d := d) (by
    intro i hi
    have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h5]))

theorem band_5 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 5) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 5 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/6 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 5 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 5 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (2/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 5 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 5 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR]) (by norm_num; linarith only [h3])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h4, hd, h3]))
  by_cases h5 : d ≤ (3/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 5 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h5, hd, h4]))
  by_cases h6 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR]) (by norm_num; linarith only [h5])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h6, hd, h5]))
  have hb := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h6])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h6]))

theorem band_6 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 6) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/8 : ℝ)
  · have hb := intervalMass_gamma_le_sum 6 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 6 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 6 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (2/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 6 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (3/8 : ℝ)
  · have hb := intervalMass_gamma_le_sum 6 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 6 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h5, hd, h4]))
  by_cases h6 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 6 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h6, hd, h5]))
  have hb := intervalMass_gamma_le_sum 6 3 (d := d) (by
    intro i hi
    have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h6]))

theorem band_7 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 7) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum 7 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/8 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 7 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (2/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum 7 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 7 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum 7 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/8 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 7 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h5, hd, h4]))
  by_cases h6 : d ≤ (4/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum 7 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h6, hd, h5]))
  by_cases h7 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 7 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR]) (by norm_num; linarith only [h6])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h7, hd, h6]))
  have hb := intervalMass_gamma_le_sum_trunc 7 (j0 := 4) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h7])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h7]))

theorem band_8 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 8) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/10 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 8 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (2/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 8 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/10 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 8 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR]) (by norm_num; linarith only [h5])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (2/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h7, hd, h6])
  by_cases h8 : d ≤ (4/9 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 8 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR]) (by norm_num; linarith only [h7])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h8, hd, h7]))
  by_cases h9 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 8 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h9, hd, h8]))
  have hb := intervalMass_gamma_le_sum 8 4 (d := d) (by
    intro i hi
    have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h9]))

theorem band_9 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 9) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/10 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (2/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (1/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (3/10 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR]) (by norm_num; linarith only [h5])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (4/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h7, hd, h6])
  by_cases h8 : d ≤ (2/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR]) (by norm_num; linarith only [h7])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h8, hd, h7]))
  by_cases h9 : d ≤ (5/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum 9 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h9, hd, h8]))
  by_cases h10 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 5) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h10, hiR]) (by norm_num; linarith only [h9])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h10, hd, h9]))
  have hb := intervalMass_gamma_le_sum_trunc 9 (j0 := 5) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h10])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h10]))

theorem band_10 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 10) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/12 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 10 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/6 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (2/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 10 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 10 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (4/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 10 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR]) (by norm_num; linarith only [h6])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h7, hd, h6]))
  by_cases h8 : d ≤ (5/12 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h8, hd, h7]))
  by_cases h9 : d ≤ (5/11 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 10 (j0 := 5) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR]) (by norm_num; linarith only [h8])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h9, hd, h8]))
  by_cases h10 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 10 5 (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h10, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h10, hd, h9]))
  have hb := intervalMass_gamma_le_sum 10 5 (d := d) (by
    intro i hi
    have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h10]))

theorem band_11 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 11) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/12 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (2/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (1/6 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (3/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (4/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR]) (by norm_num; linarith only [h6])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h7, hd, h6])
  by_cases h8 : d ≤ (5/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h8, hd, h7])
  by_cases h9 : d ≤ (5/12 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 5) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR]) (by norm_num; linarith only [h8])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h9, hd, h8]))
  by_cases h10 : d ≤ (6/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum 11 5 (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h10, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h10, hd, h9]))
  by_cases h11 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 6) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h11, hiR]) (by norm_num; linarith only [h10])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h11, hd, h10]))
  have hb := intervalMass_gamma_le_sum_trunc 11 (j0 := 6) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h11])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h11]))

theorem band_12 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 12) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (1/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (2/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (3/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (2/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h7, hd, h6])
  by_cases h8 : d ≤ (4/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR]) (by norm_num; linarith only [h7])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h8, hd, h7])
  by_cases h9 : d ≤ (5/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h9, hd, h8])
  by_cases h10 : d ≤ (5/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 5) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h10, hiR]) (by norm_num; linarith only [h9])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h10, hd, h9]))
  by_cases h11 : d ≤ (3/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 5 (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h11, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h11, hd, h10]))
  by_cases h12 : d ≤ (6/13 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 12 (j0 := 6) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h12, hiR]) (by norm_num; linarith only [h11])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h12, hd, h11]))
  by_cases h13 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum 12 6 (d := d) (by
      intro i hi
      have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h13, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h13, hd, h12]))
  have hb := intervalMass_gamma_le_sum 12 6 (d := d) (by
    intro i hi
    have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h13]))

theorem band_13 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1/2) :
    intervalMass (gamma 13) d ≤ B5 d := by
  unfold B5
  by_cases h0 : d ≤ (1/15 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 0 (d := d) (by
      intro i hi
      have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h0, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h0, hd])
  by_cases h1 : d ≤ (1/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 1) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h1, hiR]) (by norm_num; linarith only [h0])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h1, hd, h0])
  by_cases h2 : d ≤ (2/15 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 1 (d := d) (by
      intro i hi
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h2, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h2, hd, h1])
  by_cases h3 : d ≤ (1/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 2) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h3, hiR]) (by norm_num; linarith only [h2])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h3, hd, h2])
  by_cases h4 : d ≤ (1/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 2 (d := d) (by
      intro i hi
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h4, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h4, hd, h3])
  by_cases h5 : d ≤ (3/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 3) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h5, hiR]) (by norm_num; linarith only [h4])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h5, hd, h4])
  by_cases h6 : d ≤ (1/4 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h6, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h6, hd, h5])
  by_cases h7 : d ≤ (4/15 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 3 (d := d) (by
      intro i hi
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h7, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h7, hd, h6])
  by_cases h8 : d ≤ (2/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 4) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h8, hiR]) (by norm_num; linarith only [h7])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h8, hd, h7])
  by_cases h9 : d ≤ (1/3 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 4 (d := d) (by
      intro i hi
      have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h9, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h9, hd, h8])
  by_cases h10 : d ≤ (5/14 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 5) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h10, hiR]) (by norm_num; linarith only [h9])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h10, hd, h9])
  by_cases h11 : d ≤ (2/5 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 5 (d := d) (by
      intro i hi
      have hiR : (5 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h11, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_left (by linarith only [hb, h11, hd, h10])
  by_cases h12 : d ≤ (3/7 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 6) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h12, hiR]) (by norm_num; linarith only [h11])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h12, hd, h11]))
  by_cases h13 : d ≤ (7/15 : ℝ)
  · have hb := intervalMass_gamma_le_sum 13 6 (d := d) (by
      intro i hi
      have hiR : (6 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h13, hiR])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h13, hd, h12]))
  by_cases h14 : d ≤ (17/36 : ℝ)
  · have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 7) (by norm_num) (d := d) (by
      intro i hi
      have hiR : (7 : ℝ) ≤ i := by exact_mod_cast hi
      norm_num
      linarith only [h14, hiR]) (by norm_num; linarith only [h13])
    norm_num [Finset.sum_range_succ] at hb
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, h14, hd, h13]))
  have hb := intervalMass_gamma_le_sum_trunc 13 (j0 := 7) (by norm_num) (d := d) (by
    intro i hi
    have hiR : (7 : ℝ) ≤ i := by exact_mod_cast hi
    norm_num
    linarith only [hhi, hiR]) (by norm_num; linarith only [h14])
  norm_num [Finset.sum_range_succ] at hb
  exact le_max_of_le_right (le_max_of_le_left (by linarith only [hb, hhi, hd, h14]))

end Leanify.B5
end
end

section
-- from `Leanify.B5.Core`
set_option autoImplicit false
noncomputable section
namespace Leanify.B5
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Final CoreJiaR7Counted

/-! ## Envelope below B5 -/

theorem band_tail (k : ℕ) (hk : 14 ≤ k) {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1 / 2) :
    intervalMass (gamma k) d ≤ B5 d := by
  have hq := intervalMass_gamma_le_quadratic k hd
  have hkR : (15 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (14 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : (d * d + d) / (2 * ((k : ℝ) + 1)) ≤ (d * d + d) / 30 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  unfold B5
  by_cases h4 : d ≤ 1 / 4
  · refine le_max_of_le_left ?_
    nlinarith [mul_nonneg hd (by linarith : (0 : ℝ) ≤ 5 / 16 - d)]
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 3 / 16) (by linarith : (0 : ℝ) ≤ 1 / 2 - d)]

theorem gamma_le_B5 (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1 / 2) :
    intervalMass (gamma k) d ≤ B5 d := by
  by_cases hk : k ≤ 13
  · interval_cases k
    · exact band_0 hd hhi
    · exact band_1 hd hhi
    · exact band_2 hd hhi
    · exact band_3 hd hhi
    · exact band_4 hd hhi
    · exact band_5 hd hhi
    · exact band_6 hd hhi
    · exact band_7 hd hhi
    · exact band_8 hd hhi
    · exact band_9 hd hhi
    · exact band_10 hd hhi
    · exact band_11 hd hhi
    · exact band_12 hd hhi
    · exact band_13 hd hhi
  · exact band_tail k (by omega) hd hhi

/-- `E ≤ B5` on the whole half-window (paper §2 of `B5_ORDINARY_UPPER_ASSEMBLY`, and the
zero-target part of the low window). -/
theorem envelope_le_B5 {d : ℝ} (hd : 0 ≤ d) (hhi : d ≤ 1 / 2) : envelope d ≤ B5 d :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact gamma_le_B5 k hd hhi)


theorem eq_zero_of_card_one {G : Type*} [AddCommGroup G] [Fintype G]
    (h : Fintype.card G = 1) (ν : G) : ν = 0 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h
  rw [hx ν, hx 0]


/-! ## Low window arithmetic -/

theorem term_le_B5 (k : ℕ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 3) :
    (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ B5 d := by
  have hpos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [div_le_iff₀ hpos]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold B5
  by_cases h4 : d ≤ 1 / 4
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    by_cases hk : k ≤ 8
    · interval_cases k <;> norm_num <;> linarith
    · have h9 : (9 : ℝ) ≤ k := by exact_mod_cast (by omega : 9 ≤ k)
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) hd0.le)
        (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 - 9)
      nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hpos.le)
    by_cases hk : k ≤ 3
    · interval_cases k <;> norm_num <;> linarith
    · have h4' : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
      have hA : 0 ≤ 8 * ((k : ℝ) + 1) * d - ((k : ℝ) + 1) - 5 := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) (by linarith : (0 : ℝ) ≤ d - 1 / 4)]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 - 4) hA
      nlinarith

/-- `h(d) ≤ B5(d)` on `(0,1/3]` (paper §5: `h ≤ d/5` on `(0,1/4]`, `h = P5` on `[1/4,1/3]`). -/
theorem hM1S_le_B5 {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 3) : hM1S d ≤ B5 d :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact term_le_B5 k hd0 hd)

/-- `δ_G(ν) ≤ 1/5` when `gcd(|G|,6)=1`: a proper subgroup has index `≥ 5`. -/
theorem avoidDensity_le_fifth {G : Type*} [AddCommGroup G] [Fintype G]
    (h6 : Nat.Coprime (Fintype.card G) 6) (ν : G) : avoidDensity ν ≤ 1 / 5 := by
  unfold avoidDensity
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨K, hK, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; norm_num
  · have hidx := K.card_mul_index
    have hne : K.index ≠ 1 := fun h => hK (by rw [AddSubgroup.index_eq_one.mp h]; trivial)
    have hdvd : K.index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact K.index_dvd_card
    have hcop : Nat.Coprime K.index 6 := Nat.Coprime.coprime_dvd_left hdvd h6
    have hi0 : K.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h5 : 5 ≤ K.index := by
      generalize K.index = i at hne hcop hi0
      by_contra hlt
      push Not at hlt
      interval_cases i <;> simp_all <;> norm_num at hcop
    have hK0 : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
    have hG : (Nat.card G : ℝ) = Nat.card K * K.index := by exact_mod_cast hidx.symm
    have h5R : (5 : ℝ) ≤ K.index := by exact_mod_cast h5
    rw [hG, div_le_iff₀ (by positivity)]
    nlinarith


/-! ## Upper window -/

theorem P5_le_B5 (d : ℝ) : CoreJiaR7.P5 d ≤ B5 d := by
  unfold B5 CoreJiaR7.P5
  exact le_max_of_le_right (le_max_of_le_left le_rfl)



/-! ## The real C₅ staircase -/




/-! ## The trivial group on `W*` -/


/-- `R⁺` of any trivial group is `R⁺` of `Unit`. -/
theorem relSup_le_unit {G : Type} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = 1) (ν : G) {d : ℝ} (hd0 : 0 ≤ d) :
    CoreJiaR7.relSup ν d ≤ CoreJiaR7.relSup (0 : Unit) d := by
  let π : Unit →+ G := 0
  have hπ : Function.Surjective π := fun y => ⟨0, by rw [eq_zero_of_card_one hG y]; rfl⟩
  have := relSup_quotient_le hπ (0 : Unit) hd0
  have e : π 0 = ν := by rw [eq_zero_of_card_one hG ν]; rfl
  rwa [e] at this

end Leanify.B5
end
end
