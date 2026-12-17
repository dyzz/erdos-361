module
public import Shortcut.W8T.Model.ThirdPlain

@[expose] public section


/-! # The right rows of r8checkall (`rightRow`, valid when `Σ_W w > 1`) for the quotient `QD` -/

set_option autoImplicit false

noncomputable section
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All Shortcut.W8T.Q

variable {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} {W : List ℕ} {m : ℕ} {r : ℕ → ℕ}

theorem ev_const_range (y : ℕ → ℝ) (c : ℚ) (j : ℕ) :
    Form.ev ((List.range' j (n - j)).map fun i => (i, c)) y = c * ∑ i ∈ Ico j n, y i := by
  unfold Form.ev
  rw [List.map_map, Finset.mul_sum]
  rfl

/-- `rank(j) ≤ r_j/m` -/
theorem QD.rank_le (Q : QD n δ w W m r) (h0 : 0 ≤ δ) {b : ℚ} (hb : δ ≤ (b : ℝ)) {j : ℕ} (hj : j < n) :
    (rankForm n b j).ev (yv n δ w) - ((rankConst n b j : ℚ) : ℝ) ≤ (r j : ℝ) / m := by
  have hR : (0 : ℝ) ≤ (r j : ℝ) / m := by positivity
  unfold rankForm rankConst
  split_ifs with hjn
  · have hl := Q.last j hjn
    have : w j ≤ (r j : ℝ) / m * b := hl.trans (mul_le_mul_of_nonneg_left hb hR)
    simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yv_lt hj]
    push_cast
    rcases (h0.trans hb).eq_or_lt with h | h
    · rw [← h]; simpa using hR
    · rw [add_zero, sub_zero, one_div, inv_mul_le_iff₀ h]; linarith
  · have hV : (2 : ℝ) ≤ n + b - j := by
      have : ((j + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show j + 2 ≤ n by omega)
      push_cast at this; linarith
    have h := Q.rk j hj (n + b - j) hV (by linarith)
    rw [ev_const_range, Finset.sum_congr rfl (fun i hi => yv_lt (Finset.mem_Ico.1 hi).2)]
    push_cast
    exact h

/-- the mixed row `.r` -/
theorem QD.row_r (Q : QD n δ w W m r) (h0 : 0 ≤ δ) {b : ℚ} (hb : δ ≤ (b : ℝ)) (high : List ℕ) :
    ∀ V : List ℕ, (∀ j ∈ V, j < n) →
      Form.ev (V.flatMap fun i => if i ∈ high then rankForm n b i else [(i, 1)]) (yv n δ w) ≤
        (((V.map r).sum : ℕ) : ℝ) / m + ((((V.filter (· ∈ high)).map (rankConst n b)).sum : ℚ) : ℝ)
  | [], _ => by simp [Form.ev]
  | j :: V, hV => by
    have hj := hV j (by simp)
    have ih := QD.row_r Q h0 hb high V (fun i hi => hV i (List.mem_cons_of_mem _ hi))
    rw [List.flatMap_cons, Form.ev_append, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    by_cases h : j ∈ high
    · have := Q.rank_le h0 hb hj
      rw [if_pos h, List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, Rat.cast_add]
      linarith
    · have := Q.wr j hj
      rw [if_neg h, List.filter_cons_of_neg (by simpa using h)]
      have e : Form.ev [(j, 1)] (yv n δ w) = w j := by simp [Form.ev, yv_lt hj]
      rw [e]; linarith

/-- `(Σ_W r)/m ≤ wordBound W` -/
theorem QD.count_le (Q : QD n δ w W m r) (h4 : 4 ≤ W.length) (h9 : W.length ≤ 9) :
    (((W.map r).sum : ℕ) : ℝ) / m ≤ ((wordBound W : ℚ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := Q.m24; omega)
  -- apply the word bound to the windows `w' j = r j / m`
  have hs := Q.sum
  have m24 := Q.m24
  have hm : (24 : ℝ) ≤ m := by exact_mod_cast m24
  have hk4 : (4 : ℝ) ≤ W.length := by exact_mod_cast h4
  have hk9 : (W.length : ℝ) ≤ 9 := by exact_mod_cast h9
  rw [div_le_iff₀ hm0]
  generalize (W.map r).sum = R at hs ⊢
  unfold wordBound
  split_ifs at hs ⊢
  · rcases Nat.even_or_odd m with he | ho
    · rw [Nat.gcd_eq_right he.two_dvd] at hs
      have hs' : (R : ℝ) + 2 + 2 ≤ m + W.length := by exact_mod_cast hs
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hk4)]
    · rw [show Nat.gcd m 2 = 1 from Nat.coprime_two_right.2 ho] at hs
      have hs' : (R : ℝ) + 2 + 1 ≤ m + W.length := by exact_mod_cast hs
      have hm25 : (25 : ℝ) ≤ m := by
        have : 25 ≤ m := by rcases ho with ⟨t, rfl⟩; omega
        exact_mod_cast this
      push_cast
      nlinarith
  · have hs' : (R : ℝ) + 2 ≤ m + W.length := by exact_mod_cast hs
    push_cast
    nlinarith

theorem foldl_max {α : Type} (f : α → ℚ) : ∀ (l : List α) (b : ℚ),
    b ≤ l.foldl (fun acc x => max acc (f x)) b ∧ ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) b
  | [], b => by simp
  | x :: l, b => by
    obtain ⟨h1, h2⟩ := foldl_max f l (max b (f x))
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (le_max_right _ _).trans h1
    · exact h2 y hy

theorem qfloor_le (q : ℚ) : ((qfloor q : ℤ) : ℚ) ≤ q := by
  unfold qfloor
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  have h := Int.ediv_mul_le q.num (b := (q.den : ℤ)) (by exact_mod_cast q.den_ne_zero)
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  nth_rw 3 [← Rat.num_div_den q]
  rw [le_div_iff₀ hd]
  exact_mod_cast h

/-- counting: `c r_j + z r_0 + (k - c - z) ≤ Σ_W r` -/
theorem count_split {j : ℕ} (hj : j ≠ 0) : ∀ V : List ℕ, (∀ i ∈ V, 1 ≤ r i) →
    V.count j * r j + V.count 0 * r 0 + V.length ≤ (V.map r).sum + V.count j + V.count 0
  | [], _ => by simp
  | i :: V, h => by
    have ih := count_split hj V (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hi := h i (by simp)
    rw [List.map_cons, List.sum_cons, List.length_cons, List.count_cons, List.count_cons]
    by_cases h1 : i = j
    · subst h1
      simp only [beq_self_eq_true, if_true, beq_iff_eq, if_neg hj, add_zero, add_mul, one_mul]
      omega
    · by_cases h2 : i = 0
      · subst h2
        simp only [beq_self_eq_true, if_true, beq_iff_eq, if_neg h1, add_zero, add_mul, one_mul]
        omega
      · simp only [beq_iff_eq, if_neg h1, if_neg h2, add_zero]
        omega

theorem admissible_of (h24 : 24 ≤ m) (h64 : m < 64) (hp : ¬ m.Prime) (h420 : ¬ m ∣ 420) :
    admissible m = true := by
  have key : ∀ m < 64, 24 ≤ m → m.Prime ∨ m ∣ 420 ∨ admissible m = true := by decide +kernel
  rcases key m h64 h24 with h | h | h
  · exact absurd h hp
  · exact absurd h h420
  · exact h

/-- `r_j/m ≤ sBound` -/
theorem QD.s_le (Q : QD n δ w W m r) {b : ℚ} (hb : δ ≤ (b : ℝ)) (hW : ∀ j ∈ W, j < n)
    (h4 : 4 ≤ W.length) {j : ℕ} (hjW : j ∈ W) (hj0 : 0 < j) :
    (r j : ℝ) / m ≤ ((sBound n b W j : ℚ) : ℝ) := by
  have hm24 := Q.m24
  have hmQ : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc1 : 1 ≤ W.count j := List.count_pos_iff.2 hjW
  have hcQ : (0 : ℚ) < W.count j := by exact_mod_cast hc1
  have hcnt := count_split (r := r) (j := j) (by omega) W (fun i hi => Q.pos i (hW i hi))
  have hsum := Q.sum
  set L : ℚ := 2 * pp - (1 - 2 / ((n : ℚ) + b)) / 24 with hL
  -- `m L < r 0`
  have hr0 : (m : ℚ) * L < r 0 := by
    have h := Q.r0 (n + b) (by linarith)
    have e : ((L : ℚ) : ℝ) = 24 / 67 - (1 - 2 / ((n : ℝ) + b)) / 24 := by
      rw [hL]; unfold pp; push_cast; ring
    rw [← e, lt_div_iff₀ (by exact_mod_cast hmQ)] at h
    have h' : (((m : ℚ) * L : ℚ) : ℝ) < ((r 0 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  suffices h : (r j : ℚ) / m ≤ sBound n b W j by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this; exact this
  unfold sBound
  simp only
  rw [← hL]
  set e : ℕ := if evenWord W then 1 else 0 with he
  have hE : (if evenWord W then Nat.gcd m 2 else 0) = e * Nat.gcd m 2 := by rw [he]; split_ifs <;> simp
  rw [hE] at hsum
  have hg1 : 1 ≤ Nat.gcd m 2 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have he1 : e ≤ 1 := by rw [he]; split_ifs <;> simp
  generalize (W.map r).sum = S at hcnt hsum
  have hfold := foldl_max (fun m : ℕ => ((Int.fdiv (((m : ℤ) + W.length - 2 - e * (Nat.gcd m 2 : ℤ)) -
      ((W.length : ℤ) - W.count j) - W.count 0 * qfloor (m * L)) (W.count j) : ℚ) / m))
      ((List.range' 24 40).filter admissible)
      ((1 + ((W.length : ℚ) - 2 - e) / 64 - W.count 0 * L) / W.count j)
  by_cases h64 : m < 64
  · refine le_trans ?_ (hfold.2 m (List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨hm24, by omega⟩,
      admissible_of hm24 h64 Q.np Q.n420⟩))
    rw [div_le_div_iff_of_pos_right hmQ]
    have hq : qfloor (m * L) + 1 ≤ (r 0 : ℤ) := by
      have := (qfloor_le (m * L)).trans_lt hr0
      exact_mod_cast this
    have hz : (W.count 0 : ℤ) * (qfloor (m * L) + 1) ≤ W.count 0 * r 0 :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have hi : (r j : ℤ) ≤ Int.fdiv (((m : ℤ) + W.length - 2 - e * (Nat.gcd m 2 : ℤ)) -
      ((W.length : ℤ) - W.count j) - W.count 0 * qfloor (m * L)) (W.count j) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity), Int.le_ediv_iff_mul_le (by exact_mod_cast hc1)]
      zify at hcnt hsum
      linarith
    exact_mod_cast hi
  · refine le_trans ?_ hfold.1
    rw [div_le_div_iff₀ hmQ hcQ]
    have hm64 : (64 : ℚ) ≤ m := by exact_mod_cast (show 64 ≤ m by omega)
    have hcnt' : (W.count j : ℚ) * r j + W.count 0 * r 0 + W.length ≤ S + W.count j + W.count 0 := by
      exact_mod_cast hcnt
    have hsum' : (S : ℚ) + 2 + e * Nat.gcd m 2 ≤ m + W.length := by exact_mod_cast hsum
    have heg : (e : ℚ) ≤ e * Nat.gcd m 2 := by exact_mod_cast Nat.le_mul_of_pos_right e hg1
    have hc0 : (0 : ℚ) ≤ W.count 0 := by positivity
    have hz := mul_le_mul_of_nonneg_left hr0.le hc0
    have hkc : (W.count j : ℚ) + W.count 0 ≤ W.length := by
      have : W.count j + W.count 0 ≤ W.length := by
        have h := count_split (r := fun _ => 2) (j := j) (by omega) W (fun _ _ => by norm_num)
        simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h
        omega
      exact_mod_cast this
    have hk4 : (4 : ℚ) ≤ W.length := by exact_mod_cast h4
    have he1' : (e : ℚ) ≤ 1 := by exact_mod_cast he1
    have hmul : ((W.length : ℚ) - 2 - e) * 64 ≤ ((W.length : ℚ) - 2 - e) * m :=
      mul_le_mul_of_nonneg_left hm64 (by linarith)
    have : (1 + ((W.length : ℚ) - 2 - e) / 64 - W.count 0 * L) * m =
        m + ((W.length : ℚ) - 2 - e) * m / 64 - W.count 0 * (m * L) := by ring
    rw [this]
    linarith

/-- **the right rows hold** -/
theorem QD.right (Q : QD n δ w W m r) (h0 : 0 ≤ δ) {b : ℚ} (hb : δ ≤ (b : ℝ)) (hl : legal n b W = true)
    (d : Desc) (R : Ineq) (hR : rightRow n b W d = some R) : R.Holds (yv n δ w) := by
  obtain ⟨hW, h4, h9, -⟩ := legal_iff hl hb
  unfold Ineq.Holds
  cases d with
  | s W' j u =>
    simp only [rightRow] at hR
    split_ifs at hR with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      simp only [Option.some.injEq] at hR; subst hR
      have a1 := Q.rank_le h0 hb (hW j h1.1.2)
      have a2 := Q.s_le hb hW h4 h1.1.2 h1.2
      simp only [ev_norm]
      push_cast; linarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      simp only [Option.some.injEq] at hR; subst hR
      have a1 := Q.wr j (hW j h1.1.2)
      have a2 := Q.s_le hb hW h4 h1.1.2 h1.2
      have e : Form.ev [(j, 1)] (yv n δ w) = w j := by simp [Form.ev, yv_lt (hW j h1.1.2)]
      simp only [e]; linarith
  | r W' high =>
    simp only [rightRow] at hR
    split_ifs at hR with h1
    simp only [Option.some.injEq] at hR; subst hR
    have a1 := Q.row_r h0 hb high W hW
    have a2 := Q.count_le h4 h9
    simp only [ev_norm]
    push_cast at a1 a2 ⊢; linarith
  | _ => simp [rightRow] at hR

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.QD.right
