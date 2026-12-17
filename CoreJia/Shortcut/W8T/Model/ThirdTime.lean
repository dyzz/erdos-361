module
public import Shortcut.W8LOW.Low.SysModel
public import Shortcut.W8LOW.Low.Norm
public import Shortcut.W8T.Model.ThirdSys

@[expose] public section


/-! # Times and telescoping for `prop:cj-third-large` (`ℓ > 7`)

Clock units: `u = d/a`, index `j` at true time `tm a u j = a (u-j)^+`. -/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

/-- the true time of the index `j` -/
def tm (a u : ℝ) (j : ℕ) : ℝ := a * max 0 (u - j)

theorem tm_nonneg {a u : ℝ} (ha : 0 < a) (j : ℕ) : 0 ≤ tm a u j := mul_nonneg ha.le (le_max_left _ _)

theorem tm_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (j : ℕ) : tm a (d / a) j ≤ d := by
  unfold tm
  have h1 : max 0 (d / a - j) ≤ d / a := max_le (by positivity) (by have : (0:ℝ) ≤ j := by positivity
                                                                    linarith)
  calc a * max 0 (d / a - j) ≤ a * (d / a) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = d := by field_simp

/-- splitting a word into its positive and its zero times -/
theorem split_times {u U : ℝ} : ∀ W : List ℕ, (∀ j ∈ W, (j : ℝ) ≤ U) →
    ∃ k' : ℕ, k' ≤ W.length ∧ ∃ s : ℝ, 0 ≤ s ∧ (W.map fun j : ℕ => max 0 (u - (j : ℝ))).sum = k' * u - s ∧
      ((W.sum : ℕ) : ℝ) ≤ s + ((W.length : ℝ) - k') * U
  | [], _ => ⟨0, le_rfl, 0, le_rfl, by simp, by simp⟩
  | j :: W, hW => by
    obtain ⟨k', h1, s, h2, h3, h4⟩ := split_times (u := u) W (fun i hi => hW i (List.mem_cons_of_mem _ hi))
    have hj := hW j (by simp)
    have hj0 : (0 : ℝ) ≤ j := by positivity
    rcases le_total (u - j) 0 with h | h
    · refine ⟨k', by rw [List.length_cons]; omega, s, h2, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, h3, max_eq_left h, zero_add]
      · rw [List.sum_cons, List.length_cons]; push_cast [-Nat.cast_list_sum]; linarith
    · refine ⟨k' + 1, by rw [List.length_cons]; omega, s + j, by linarith, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, h3, max_eq_right h]; push_cast; ring
      · rw [List.sum_cons, List.length_cons]; push_cast [-Nat.cast_list_sum]; linarith

/-- **legality at `U` gives the real window condition** -/
theorem legal_times {a d U : ℝ} (ha : 0 < a) (hd : 0 < d) (hd3 : 3 * d ≤ 1) (hU : d / a ≤ U)
    (hrelax : ∀ k : ℕ, 4 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - hst) * U)
    {W : List ℕ} (hW : ∀ j ∈ W, (j : ℝ) ≤ U)
    (hl : W.length ≤ 3 ∨ ((W.length : ℝ) - hst) * U - 1 ≤ ((W.sum : ℕ) : ℝ)) :
    (W.map (tm a (d / a))).sum ≤ 1 + a := by
  obtain ⟨k', h1, s, h2, h3, h4⟩ := split_times (u := d / a) W hW
  have e : (W.map (tm a (d / a))).sum = a * (W.map fun j : ℕ => max 0 (d / a - (j : ℝ))).sum := by
    rw [← List.sum_map_mul_left]; rfl
  have hu : a * (d / a) = d := by field_simp
  rw [e, h3, mul_sub]
  have e1 : a * ((k' : ℝ) * (d / a)) = k' * d := by rw [mul_left_comm, hu]
  rw [e1]
  have has : 0 ≤ a * s := mul_nonneg ha.le h2
  by_cases hk : k' ≤ 3
  · have : (k' : ℝ) ≤ 3 := by exact_mod_cast hk
    nlinarith
  · have hl' := hl.resolve_left (by omega)
    have hr := hrelax k' (by omega)
    have e2 : ((k' : ℝ) - 1 / d) * (d / a) = (k' * d - 1) / a := by field_simp
    rw [e2] at hr
    have : (k' * d - 1) / a - 1 ≤ s := by linarith
    have h5 := mul_le_mul_of_nonneg_left this ha.le
    have e3 : a * ((k' * d - 1) / a - 1) = k' * d - 1 - a := by field_simp
    linarith

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {ν : Q}

/-- the window at the true time -/
theorem wq_tm (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) (u : ℝ)
    (j : ℕ) : wq Ω a (a * (u - j)) = wq Ω a (tm a u j) ∧
      prefixMass Ω (a * (u - j)) = prefixMass Ω (tm a u j) := by
  unfold tm
  rcases le_total (u - j) 0 with h | h
  · rw [max_eq_left h]
    have h1 := field_zero hΩ ha hleast (v := a * (u - j)) (by nlinarith)
    have h2 := field_zero hΩ ha hleast (v := a * 0) (by linarith)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · rw [max_eq_right h]; exact ⟨rfl, rfl⟩

/-- telescoping: `Σ_{j ≤ i < n} w_i = F(t_j)/a` when `u < n + 1` -/
theorem tail_sum (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {u : ℝ}
    {n j : ℕ} (hu : u < n + 1) (hj : j ≤ n) :
    ∑ i ∈ Ico j n, wq Ω a (a * (u - i)) = prefixMass Ω (tm a u j) / a := by
  rw [← (wq_tm hΩ ha hleast u j).2]
  induction hk : n - j generalizing j with
  | zero =>
    have : j = n := by omega
    subst this
    rw [Ico_self, sum_empty, (field_zero hΩ ha hleast (by nlinarith)).2, zero_div]
  | succ k ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (j := j + 1) (by omega) (by omega)]
    have h := aw_eq hΩ ha (a * (u - j))
    have e : a * (u - j) - a = a * (u - ((j + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [e] at h
    rw [eq_div_iff ha.ne', add_mul, div_mul_cancel₀ _ ha.ne']
    linarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.legal_times
#print axioms Shortcut.W8T.Model.tail_sum
