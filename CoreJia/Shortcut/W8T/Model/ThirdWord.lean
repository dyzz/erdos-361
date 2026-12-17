module
public import Shortcut.W8T.Model.ThirdSys

@[expose] public section


/-! # The word bound of `prop:cj-third-large` (`1 + (k-2)/24`, resp. `1 + (k-3)/25` for even words) and the
tail `U ≥ 59` for a strip system -/

set_option autoImplicit false

noncomputable section
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All

theorem sum_le_count {w : ℕ → ℝ} {r : ℕ → ℕ} {m : ℕ} :
    ∀ W : List ℕ, (∀ j ∈ W, w j ≤ (r j : ℝ) / m) → (W.map w).sum ≤ (((W.map r).sum : ℕ) : ℝ) / m
  | [], _ => by simp
  | j :: W, h => by
    have h1 := h j (by simp)
    have h2 := sum_le_count W (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add h1 h2

theorem QD.word_le {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} {W : List ℕ} {m : ℕ} {r : ℕ → ℕ} (Q : QD n δ w W m r)
    (hW : ∀ j ∈ W, j < n) (h4 : 4 ≤ W.length) (h9 : W.length ≤ 9) :
    (W.map w).sum ≤ ((wordBound W : ℚ) : ℝ) := by
  have h := sum_le_count (w := w) (r := r) (m := m) W fun j hj => Q.wr j (hW j hj)
  have hs := Q.sum
  have m24 := Q.m24
  have hm : (24 : ℝ) ≤ m := by exact_mod_cast m24
  have hk4 : (4 : ℝ) ≤ W.length := by exact_mod_cast h4
  have hk9 : (W.length : ℝ) ≤ 9 := by exact_mod_cast h9
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  generalize (W.map r).sum = R at hs ⊢
  unfold wordBound
  split_ifs at hs ⊢
  · rcases Nat.even_or_odd m with he | ho
    · have hg : Nat.gcd m 2 = 2 := Nat.gcd_eq_right he.two_dvd
      rw [hg] at hs
      have hs' : (R : ℝ) + 2 + 2 ≤ m + W.length := by exact_mod_cast hs
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hk4)]
    · have hg : Nat.gcd m 2 = 1 := Nat.coprime_two_right.2 ho
      rw [hg] at hs
      have hs' : (R : ℝ) + 2 + 1 ≤ m + W.length := by exact_mod_cast hs
      have hm25 : (25 : ℝ) ≤ m := by
        have : 25 ≤ m := by
          rcases ho with ⟨t, rfl⟩; omega
        exact_mod_cast this
      push_cast
      nlinarith
  · have hs' : (R : ℝ) + 2 ≤ m + W.length := by exact_mod_cast hs
    push_cast
    nlinarith

theorem one_le_wordBound {W : List ℕ} (h4 : 4 ≤ W.length) : (1 : ℝ) ≤ ((wordBound W : ℚ) : ℝ) := by
  have hk4 : (4 : ℝ) ≤ W.length := by exact_mod_cast h4
  unfold wordBound
  split_ifs <;> push_cast <;> linarith

theorem TS.word_le {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (T : TS n δ w) {W : List ℕ}
    (hW : ∀ j ∈ W, j < n) (h4 : 4 ≤ W.length) (h9 : W.length ≤ 9)
    (hl : ((W.length : ℝ) - hst) * (n + δ) - 1 ≤ ((W.sum : ℕ) : ℝ)) :
    (W.map w).sum ≤ ((wordBound W : ℚ) : ℝ) := by
  rcases T.word W hW h4 h9 hl with h | ⟨m, r, Q⟩
  · exact h.trans (one_le_wordBound h4)
  · exact Q.word_le hW h4 h9

theorem TS.doubled {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (T : TS n δ w) : Tail.DoubledBound n δ w := by
  intro L hL h4 h9 hl
  have h := T.word_le (W := L ++ L) (by simpa using hL) h4 h9 hl
  unfold wordBound at h
  rw [if_pos (evenWord_double L)] at h
  push_cast at h ⊢
  linarith

/-- the tail: no strip system with `n ≥ 59` -/
theorem TS.lt59 {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (T : TS n δ w) : n ≤ 58 := by
  by_contra h
  have := Tail.third_large_tail (by omega) T.d0 T.d1 T.w0 T.w1 T.doubled
  linarith [T.big]

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.TS.lt59
