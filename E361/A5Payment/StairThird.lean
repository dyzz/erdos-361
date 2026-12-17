module
public import A5Payment.Arithmetic

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final

theorem real_range_sum (k : ℕ) : (∑ j ∈ Finset.range k, (j:ℝ))=(k:ℝ)*((k:ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

theorem odd_half_sum {k : ℕ} (hk : 1≤k) :
    (∑ j ∈ Finset.range (2*k), max 0 ((1:ℝ)/2-(j:ℝ)/(2*(k:ℝ))))=((k:ℝ)+1)/4 := by
  have hkR : (0:ℝ)<k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0<1) hk)
  have hlo (j : ℕ) (hj : j∈Finset.range k) :
      max 0 ((1:ℝ)/2-(j:ℝ)/(2*(k:ℝ)))=1/2-(j:ℝ)/(2*(k:ℝ)) := by
    apply max_eq_right
    have hjk : (j:ℝ)<k := by exact_mod_cast Finset.mem_range.mp hj
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  have hhi (j : ℕ) (_hj : j∈Finset.range k) :
      max 0 ((1:ℝ)/2-((k+j:ℕ):ℝ)/(2*(k:ℝ)))=0 := by
    apply max_eq_left
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [show 2*k=k+k by omega,Finset.sum_range_add]
  have hs1 := Finset.sum_congr rfl hlo
  have hs2 := Finset.sum_congr rfl hhi
  rw [hs1,hs2]
  simp only [Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.card_range,← Finset.sum_div,real_range_sum]
  field_simp
  <;> ring

theorem stair_odd_half {k : ℕ} (hk : 1≤k) :
    stair (2*k+1) (1/2)=((k:ℝ)+1)/(4*(2*(k:ℝ)+1)) := by
  unfold stair
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [odd_half_sum hk]
  field_simp
  <;> ring

/-- Termwise chord inequality for the literal finite staircase. -/
theorem stair_chord {p : ℕ} (hp : 0<p) {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    stair p d ≤ 2*d*stair p (1/2) := by
  have hterm (j : ℕ) : max 0 (d-(j:ℝ)/(p-1:ℕ)) ≤
      2*d*max 0 ((1:ℝ)/2-(j:ℝ)/(p-1:ℕ)) := by
    have hc : (0:ℝ)≤(j:ℝ)/(p-1:ℕ) := by positivity
    by_cases hj : (j:ℝ)/(p-1:ℕ)≤1/2
    · rw [max_eq_right (by linarith : 0≤(1:ℝ)/2-(j:ℝ)/(p-1:ℕ))]
      apply max_le
      · positivity
      · nlinarith
    · rw [max_eq_left (by linarith : (1:ℝ)/2-(j:ℝ)/(p-1:ℕ)≤0),
        max_eq_left (by linarith : d-(j:ℝ)/(p-1:ℕ)≤0)]
      simp
  have hs := Finset.sum_le_sum (fun j (_ : j∈Finset.range (p-1)) => hterm j)
  rw [← Finset.mul_sum] at hs
  unfold stair
  have hh := div_le_div_of_nonneg_right hs (Nat.cast_nonneg p)
  convert hh using 1 <;> ring

theorem stair_odd_third {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) : stair p d≤d/3 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hpEq : p=2*k+1 := by omega
  have hkpos : 1≤k := by have := hp.two_le; omega
  have hh := stair_chord hp.pos hd hdmax
  have hhalf : stair p (1/2)≤1/6 := by
    rw [hpEq,stair_odd_half hkpos]
    rw [div_le_iff₀ (by positivity : 0<4*(2*(k:ℝ)+1))]
    have hkR : (1:ℝ)≤k := by exact_mod_cast hkpos
    linarith
  nlinarith

#print axioms stair_odd_third
end Erdos361.A5Payment
