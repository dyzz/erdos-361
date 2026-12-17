module
public import A5Payment.ScalarThird
public import W0Lean.Corners

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.W0Contract Erdos361.W0Foundations

/-- A single last-band argument for every index. At the right endpoint
e of the last band the total length is at most e/4, except possibly
for the middle odd band. In that case the truncated estimate suffices. -/
theorem gamma_two_lines (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    intervalMass (gamma k) d ≤ max (d/4) (d-1/3) := by
  classical
  have h2 : (0:ℝ) < k + 2 := by positivity
  have hex : ∃ j : ℕ, d ≤ (j+1:ℝ)/((k:ℝ)+2) := by
    refine ⟨⌈d*((k:ℝ)+2)⌉₊, (le_div_iff₀ h2).mpr ?_⟩
    exact (Nat.le_ceil _).trans (by linarith)
  let j := Nat.find hex
  have hs : d ≤ (j+1:ℝ)/((k:ℝ)+2) := Nat.find_spec hex
  have hm := hj0_of_le hs
  have full := intervalMass_gamma_le_sum k j hm
  rw [sum_range_succ_one] at full
  by_cases hj : j = 0
  · apply le_max_of_le_left
    simp only [hj,Nat.cast_zero,zero_mul,zero_div] at full
    linarith
  have hpos : 1 ≤ j := by omega
  have last : (j:ℝ)/((k:ℝ)+2) < d := by
    have hlt : j-1 < Nat.find hex := by change j-1 < j;omega
    have h := lt_of_not_ge (Nat.find_min hex hlt)
    rw [Nat.cast_sub hpos,Nat.cast_one,sub_add_cancel] at h
    exact h
  have ht := intervalMass_gamma_le_sum_trunc k hpos hm last
  rw [sum_range_succ_one,Nat.cast_sub hpos,Nat.cast_one,sub_add_cancel] at ht
  have hjk : 2*j < k+2 := by
    have e : (2:ℝ)*j < (k:ℝ)+2 := by
      linarith [(div_lt_iff₀ h2).mp last,mul_le_mul_of_nonneg_right hu h2.le]
    exact_mod_cast e
  let e := (j:ℝ)/((k:ℝ)+1)
  let A := (j:ℝ)*(j+1)/2/(((k:ℝ)+1)*(k+2))
  have cut : intervalMass (gamma k) d ≤ A + d - e := by
    refine ht.trans (le_of_eq ?_)
    dsimp [A,e]
    field_simp
    <;> ring
  by_cases hsmall : 2*j ≤ k
  · have he : A ≤ e/4 := by
      have hk : 2*(j:ℝ) ≤ k := by exact_mod_cast hsmall
      dsimp [A,e]
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) j)]
    apply le_max_of_le_left
    change intervalMass (gamma k) d ≤ A at full
    linarith only [full,cut,he]
  · have hk : (k:ℝ)+1 = 2*j := by exact_mod_cast (show k+1=2*j by omega)
    have hp : (1:ℝ) ≤ j := by exact_mod_cast hpos
    have he : A ≤ e-1/3 := by
      dsimp [A,e]
      rw [show (k:ℝ)+2=2*j+1 by linarith,hk]
      have jp : 0 < (j:ℝ) := by linarith
      field_simp
      <;> nlinarith
    exact le_max_of_le_right (by linarith only [he,cut])

theorem envelope_sharp_quarter {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    envelope d≤d/4 := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨k,rfl⟩
  exact (gamma_two_lines k (by linarith) (by linarith)).trans (max_le le_rfl (by linarith))

theorem envelope_sharp_upper {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    envelope d≤d-1/3 := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨k,rfl⟩
  exact (gamma_two_lines k (by linarith) hdmax).trans (max_le (by linarith) le_rfl)
theorem envelope_left_plateau_upper {d : ℝ} (hd : d≤3/8) : envelope d≤1/12 := by
  have hh := envelope_mono (d₁ := d) (d₂ := 23/60) (by linarith)
  rw [Erdos361.W0Corners.envelope_23_60] at hh
  exact hh
#print axioms envelope_sharp_quarter
#print axioms envelope_sharp_upper
#print axioms envelope_left_plateau_upper
end Erdos361.A5Payment
