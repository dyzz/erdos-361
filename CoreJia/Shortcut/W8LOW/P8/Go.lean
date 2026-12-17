module
public import Mathlib.Tactic
public import Shortcut.W8LOW.P8.Sys
public import Mathlib.Data.List.TakeWhile

@[expose] public section

-- Shortcut.W8LOW.P8.Rank
section
/-! # W8LOW: monotonicity facts for the soundness of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- `R(x,y)` is nonincreasing in `x` above `1` (the checker evaluates at `x = v_i ≥` true time). -/
theorem rankR_anti (M : ℕ) {t x y : ℝ} (ht : 1 < t) (htx : t ≤ x) : rankR M x y ≤ rankR M t y := by
  have hx : 1 < x := lt_of_lt_of_le ht htx
  unfold rankR
  rw [if_neg (not_le.2 hx), if_neg (not_le.2 ht)]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases lt_or_ge y 0 with hy | hy
  · -- both sides are `0`
    have h1 : 2 * y / x - max 0 (1 - 2 / x) / M ≤ 0 := by
      have : 2 * y / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have : 0 ≤ max 0 (1 - 2 / x) / M := div_nonneg (le_max_left _ _) hM
      linarith
    have h2 : (if x < 2 then y / (x - 1) else 0) ≤ 0 := by
      split_ifs
      · exact div_nonpos_of_nonpos_of_nonneg hy.le (by linarith)
      · exact le_rfl
    calc max 0 (max (2 * y / x - max 0 (1 - 2 / x) / M) (if x < 2 then y / (x - 1) else 0))
        = 0 := by simp [h1, h2]
      _ ≤ _ := le_max_left _ _
  · apply max_le_max le_rfl
    apply max_le_max
    · have e1 : 2 * y / x ≤ 2 * y / t := div_le_div_of_nonneg_left (by linarith) (by linarith) htx
      have e2 : max 0 (1 - 2 / t) ≤ max 0 (1 - 2 / x) := by
        apply max_le_max le_rfl
        have : 2 / x ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) (by linarith) htx
        linarith
      have e3 : max 0 (1 - 2 / t) / M ≤ max 0 (1 - 2 / x) / M := div_le_div_of_nonneg_right e2 hM
      linarith
    · split_ifs with h1 h2 h2
      · exact div_le_div_of_nonneg_left hy (by linarith) (by linarith)
      · exact absurd (lt_of_le_of_lt htx h1) h2
      · exact div_nonneg hy (by linarith)
      · exact le_rfl

/-- generic invariant for `List.foldl` over `List.range n` -/
theorem foldl_range_inv {α : Type*} (step : α → ℕ → α) (Inv : ℕ → α → Prop) (init : α) (n : ℕ)
    (h0 : Inv 0 init) (hs : ∀ i st, i < n → Inv i st → Inv (i + 1) (step st i)) :
    Inv n ((List.range n).foldl step init) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hs n _ (Nat.lt_succ_self n) (ih (fun i st hi h => hs i st (by omega) h))

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Node
section
/-! # W8LOW: soundness of one bisection node of `p8final` (part 1: legality, window bounds) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

section Node

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- legality at the checker point `uu ≥ U` transfers to the true point -/
theorem legal_transfer (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (k : ℕ) (I : ℝ)
    (hk : (k : ℝ) * uu - I ≤ H * uu + 1) : k ≤ ⌊H⌋₊ ∨ (k : ℝ) * u - I ≤ h * u + 1 := by
  by_cases hkH : k ≤ ⌊H⌋₊
  · exact Or.inl hkH
  · right
    have hk1 : ⌊H⌋₊ + 1 ≤ k := by omega
    have hrel := S.relax k hk1
    have hHk : H < k := by
      have hH0 : 0 ≤ H ∨ H < 0 := le_or_gt 0 H
      rcases hH0 with hH0 | hH0
      · have := Nat.lt_floor_add_one H
        have : ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
        push_cast at this
        linarith
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    have h2 : ((k : ℝ) - H) * U ≤ ((k : ℝ) - H) * uu := mul_le_mul_of_nonneg_left hUu (by linarith)
    nlinarith

/-- the single-window legality used by the checker (`k` copies of window `i`) -/
theorem legal_single (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (k i : ℕ)
    (hk : (k : ℝ) * (uu - i) ≤ H * uu + 1) : k ≤ ⌊H⌋₊ ∨ (k : ℝ) * (u - i) ≤ h * u + 1 := by
  rcases legal_transfer S hUu k (k * i) (by linarith [hk]) with h1 | h1
  · exact Or.inl h1
  · right; linarith

/-- pair legality after dropping copies at nonpositive true times (indices `a1, a2 ∈ [0, uu]`) -/
theorem legal_pair_clip (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (m t : ℕ) {a1 a2 : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h1u : a1 ≤ uu) (h2u : a2 ≤ uu)
    (hk : (m : ℝ) * (uu - a1) + t * (uu - a2) ≤ H * uu + 1) :
    m + t ≤ ⌊H⌋₊ ∨ (m : ℝ) * max 0 (u - a1) + t * max 0 (u - a2) ≤ h * u + 1 := by
  have hh : (⌊H⌋₊ : ℝ) ≤ h := S.floorH_le_h
  have hu1 := S.one_le_u
  have hh0 : 0 ≤ h := le_trans (Nat.cast_nonneg _) hh
  have auto : ∀ k : ℕ, k ≤ ⌊H⌋₊ → ∀ x : ℝ, 0 ≤ x → x ≤ u → (k : ℝ) * x ≤ h * u := by
    intro k hk x hx0 hxu
    have hkh : (k : ℝ) ≤ h := le_trans (by exact_mod_cast hk) hh
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hxu hk0, mul_le_mul_of_nonneg_right hkh (by linarith : (0 : ℝ) ≤ u)]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hw1 : 0 ≤ (m : ℝ) * (uu - a1) := mul_nonneg hm0 (by linarith)
  have hw2 : 0 ≤ (t : ℝ) * (uu - a2) := mul_nonneg ht0 (by linarith)
  have hhu : 0 ≤ h * u + 1 := by positivity
  rcases le_or_gt (u - a1) 0 with c1 | c1 <;> rcases le_or_gt (u - a2) 0 with c2 | c2
  · right; rw [max_eq_left c1, max_eq_left c2]; simpa using hhu
  · right
    rw [max_eq_left c1, max_eq_right c2.le, mul_zero, zero_add]
    rcases legal_transfer S hUu t (t * a2) (by linarith) with h3 | h3
    · have := auto t h3 (u - a2) c2.le (by linarith); linarith
    · linarith
  · right
    rw [max_eq_right c1.le, max_eq_left c2, mul_zero, add_zero]
    rcases legal_transfer S hUu m (m * a1) (by linarith) with h3 | h3
    · have := auto m h3 (u - a1) c1.le (by linarith); linarith
    · linarith
  · rw [max_eq_right c1.le, max_eq_right c2.le]
    rcases legal_transfer S hUu (m + t) (m * a1 + t * a2) (by push_cast; linarith) with h3 | h3
    · exact Or.inl h3
    · right; push_cast at h3; linarith


theorem rankR_nonneg (M : ℕ) (x y : ℝ) : 0 ≤ rankR M x y := by
  unfold rankR
  split_ifs <;> first | exact le_rfl | norm_num

/-- the checker's support bound is below the true one (or the true one is moot) -/
theorem rank_le_true (S : Sys C M L H B u h U wf Fs) {t x y : ℝ} (htx : t ≤ x) (hy : y ≤ Fs t) :
    rankR M x y ≤ rankR M t y := by
  by_cases ht : 1 < t
  · exact rankR_anti M ht htx
  · have h0 := (S.zero t (not_lt.1 ht)).2
    rw [h0] at hy
    have : rankR M x y = 0 := by
      unfold rankR
      by_cases h1 : x ≤ 1
      · rw [if_pos h1, if_pos hy]
      · rw [if_neg h1]
        apply le_antisymm _ (le_max_left _ _)
        apply max_le le_rfl
        apply max_le
        · have : 2 * y / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have : 0 ≤ max 0 (1 - 2 / x) / M := div_nonneg (le_max_left _ _) (Nat.cast_nonneg M)
          linarith
        · by_cases h2 : x < 2
          · rw [if_pos h2]; exact div_nonpos_of_nonpos_of_nonneg hy (by linarith)
          · rw [if_neg h2]
    rw [this]; exact rankR_nonneg M t y


theorem rank_cast (M : ℕ) (x y : ℚ) : ((rank M x y : ℚ) : ℝ) = rankR M (x : ℝ) (y : ℝ) := by
  unfold rank rankR
  have e1 : ((x : ℝ) ≤ 1) ↔ x ≤ 1 := by exact_mod_cast Iff.rfl
  have e2 : ((y : ℝ) ≤ 0) ↔ y ≤ 0 := by exact_mod_cast Iff.rfl
  have e3 : ((x : ℝ) < 2) ↔ x < 2 := by exact_mod_cast Iff.rfl
  by_cases h1 : x ≤ 1
  · rw [if_pos h1, if_pos (e1.2 h1)]
    by_cases h2 : y ≤ 0
    · rw [if_pos h2, if_pos (e2.2 h2)]; simp
    · rw [if_neg h2, if_neg (fun h => h2 (e2.1 h))]; simp
  · rw [if_neg h1, if_neg (fun h => h1 (e1.1 h))]
    by_cases h3 : x < 2
    · rw [if_pos h3, if_pos (e3.2 h3)]; push_cast; rfl
    · rw [if_neg h3, if_neg (fun h => h3 (e3.1 h))]; push_cast; rfl

theorem le_foldl_min {α : Type*} (g : α → ℚ) (w : ℝ) (L : List α) (z0 : ℚ) (h0 : w ≤ z0)
    (hg : ∀ a ∈ L, w ≤ g a) : w ≤ ((L.foldl (fun z a => min z (g a)) z0 : ℚ) : ℝ) := by
  induction L generalizing z0 with
  | nil => simpa using h0
  | cons a L ih =>
    simp only [List.foldl_cons]
    apply ih
    · push_cast; exact le_min h0 (hg a (by simp))
    · intro b hb; exact hg b (by simp [hb])

/-- **window bound** of one checker step: `wf (u - i)` is below the `z1` of `nodeStep` -/
theorem window_bound (S : Sys C M L H B u h U wf Fs) {uu : ℚ} (hUu : U ≤ uu) (hH3 : 3 ≤ H)
    (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    (i : ℕ) (hi1 : (i : ℝ) + 1 ≤ uu) (yq : ℚ) (hy : (yq : ℝ) ≤ Fs (u - i)) :
    let b : ℚ := Hq * uu + 1
    let x : ℚ := uu - i
    let k := min 60 (floorN (b / x))
    wf (u - i) ≤ ((((List.range' k 2).filter fun j => decide (j ≤ 60)).foldl (fun z (j : ℕ) =>
      let r := min x (b / j)
      let e := (x - r) * C.d k
      let t0 := max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))
      let t := if rank M r (yq - e) > C.p j then min t0 (C.f j) else t0
      min z (t + e)) (min (C.p k) (C.d k * (x - 1))) : ℚ) : ℝ) := by
  intro b x k
  have hxpos : (1 : ℝ) ≤ (x : ℝ) := by simp only [x]; push_cast; linarith
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show (0 : ℝ) < (x : ℝ) by linarith)
  have htx : u - i ≤ (x : ℝ) := by
    simp only [x]; push_cast; linarith [S.u_le_U]
  -- `k ≥ 3` and `k x ≤ b`
  have hbx : (Hq : ℚ) ≤ b / x := by
    rw [le_div_iff₀ hxq]
    have : (Hq : ℝ) * (x : ℝ) ≤ (b : ℝ) := by
      simp only [b, x]; push_cast; rw [hHq]
      have : (0 : ℝ) ≤ H * i := mul_nonneg (by linarith) (Nat.cast_nonneg i)
      nlinarith
    exact_mod_cast this
  have h3q : (3 : ℚ) ≤ Hq := by exact_mod_cast (show (3 : ℝ) ≤ (Hq : ℝ) by rw [hHq]; exact hH3)
  have hk3 : 3 ≤ k := by
    have h3 : (3 : ℚ) ≤ b / x := le_trans h3q hbx
    have : 3 ≤ floorN (b / x) := by unfold floorN; exact Nat.le_floor (by exact_mod_cast h3)
    simp only [k]; omega
  have hk60 : k ≤ 60 := min_le_left _ _
  have hkx : (k : ℚ) * x ≤ b := by
    have h1 : (k : ℚ) ≤ b / x := by
      have : (floorN (b / x) : ℚ) ≤ b / x :=
        Nat.floor_le (le_trans (by norm_num : (0 : ℚ) ≤ 3) (le_trans h3q hbx))
      exact le_trans (by exact_mod_cast min_le_right _ _) this
    rwa [le_div_iff₀ hxq] at h1
  have hlegk := legal_single S hUu k i (by
    have : ((k : ℚ) : ℝ) * (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkx
    simp only [x, b] at this; push_cast at this; rw [hHq] at this; linarith)
  have hw0 : 0 ≤ wf (u - i) := S.wf_nn _
  have hiu : u - i ≤ u := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  apply le_foldl_min
  · -- `z0`
    push_cast
    apply le_min
    · exact S.capP k _ (by omega) hk60 hiu hlegk
    · by_cases ht1 : 1 ≤ u - i
      · have := S.capD k _ hk3 hk60 hiu hlegk ht1
        have hd := (Cnn k).2.1
        have : (C.d k : ℝ) * (u - i - 1) ≤ (C.d k : ℝ) * ((x : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hd)
        linarith
      · rw [(S.zero _ (by linarith)).1]
        exact mul_nonneg (by exact_mod_cast (Cnn k).2.1) (by linarith)
  · intro j hj
    simp only [List.mem_filter, List.mem_range', decide_eq_true_eq] at hj
    obtain ⟨⟨m, hm, hmj⟩, hj60⟩ := hj
    have hj3 : 3 ≤ j := by omega
    have hjq : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
    set r : ℚ := min x (b / j) with hr
    have hrx : r ≤ x := min_le_left _ _
    have hrb : (j : ℚ) * r ≤ b := by
      have : r ≤ b / j := min_le_right _ _
      rw [le_div_iff₀ hjq] at this; linarith
    set e : ℚ := (x - r) * C.d k with he
    set sR : ℝ := u - i - ((x : ℝ) - (r : ℝ)) with hs
    have hsr : sR ≤ (r : ℝ) := by rw [hs]; linarith
    have hrx' : (r : ℝ) ≤ x := by exact_mod_cast hrx
    have hst : sR ≤ u - i := by rw [hs]; linarith
    have hlegj : j ≤ ⌊H⌋₊ ∨ (j : ℝ) * sR ≤ h * u + 1 := by
      rcases legal_transfer S hUu j (j * (i + ((x : ℝ) - (r : ℝ)))) (by
        have : ((j : ℚ) : ℝ) * (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
        simp only [b] at this; push_cast at this; rw [hHq] at this
        have hx' : (x : ℝ) = uu - i := by simp only [x]; push_cast; ring
        rw [hx']; nlinarith) with h1 | h1
      · exact Or.inl h1
      · right; rw [hs]; linarith
    have hsl := S.slope k sR (u - i) hk3 hk60 hiu hlegk hst
    have hdk : (0 : ℝ) ≤ C.d k := by exact_mod_cast (Cnn k).2.1
    have hediff : (C.d k : ℝ) * (u - i - sR) = (e : ℝ) := by
      rw [he, hs]; push_cast; ring
    have hper := S.period j sR (by omega) hj60 (by linarith) hlegj
    have hper' : wf sR ≤ ((max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1))) : ℚ) : ℝ) := by
      refine le_trans hper ?_
      push_cast
      apply max_le_max le_rfl
      apply min_le_min le_rfl
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (Cnn (j + 2)).2.1)
      apply max_le_max le_rfl; linarith
    have hwt : wf (u - i) ≤ wf sR + e := by rw [← hediff]; linarith [hsl.1]
    show wf (u - i) ≤ (((if rank M r (yq - e) > C.p j then
        min (max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))) (C.f j)
        else max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))) + e : ℚ) : ℝ)
    split_ifs with hrk
    · have hyF : ((yq - e : ℚ) : ℝ) ≤ Fs sR := by
        push_cast; linarith [hsl.2, hediff]
      have hrk' : (C.p j : ℝ) < rankR M sR ((yq - e : ℚ) : ℝ) := by
        have h1 : ((C.p j : ℚ) : ℝ) < ((rank M r (yq - e) : ℚ) : ℝ) := by exact_mod_cast hrk
        rw [rank_cast] at h1
        exact lt_of_lt_of_le h1 (rank_le_true S hsr hyF)
      have hF := S.rank_P0 j sR _ (by omega) hj60 (by linarith) hlegj hyF hrk'
      push_cast
      have : wf sR ≤ min ((max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1))) : ℚ) : ℝ)
          (C.f j : ℝ) := le_min hper' hF
      push_cast at this
      linarith
    · push_cast at hper' ⊢
      linarith

/-- `window_bound` in terms of `stepZ1` -/
theorem window_bound' (S : Sys C M L H B u h U wf Fs) {uu : ℚ} (hUu : U ≤ uu) (hH3 : 3 ≤ H)
    (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    (i : ℕ) (hi1 : (i : ℝ) + 1 ≤ uu) (yq : ℚ) (hy : (yq : ℝ) ≤ Fs (u - i)) :
    wf (u - i) ≤ (stepZ1 C M (Hq * uu + 1) (uu - i) yq : ℝ) :=
  window_bound S hUu hH3 Hq hHq Cnn i hi1 yq hy

end Node

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Pair
section
/-! # W8LOW: soundness of the pair improvement `pairImprove` of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem foldl_inv_mem {α β : Type*} (P : β → Prop) (f : β → α → β) (L : List α) (init : β)
    (h0 : P init) (hs : ∀ acc a, a ∈ L → P acc → P (f acc a)) : P (L.foldl f init) := by
  induction L generalizing init with
  | nil => simpa using h0
  | cons a L ih =>
    simp only [List.foldl_cons]
    exact ih _ (hs _ _ (by simp) h0) (fun acc b hb => hs acc b (by simp [hb]))

theorem sum_take_drop_aux (W : List ℚ) (j : ℕ) : ∀ c : ℕ, j + 1 + c ≤ W.length →
    (((W.drop (j + 1)).take c).sum : ℚ) = ∑ s ∈ Ico (j + 1) (j + 1 + c), W.getD s 0 := by
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    rw [List.take_add_one, List.sum_append, ih (by omega),
      show j + 1 + (c + 1) = (j + 1 + c) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    congr 1
    rw [List.getElem?_drop]
    have hlt : j + 1 + c < W.length := by omega
    rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp

theorem sum_drop_take (W : List ℚ) (j i : ℕ) (hi : i ≤ W.length) :
    (((W.drop (j + 1)).take (i - (j + 1))).sum : ℚ) = ∑ s ∈ Ico (j + 1) i, W.getD s 0 := by
  rcases le_or_gt i (j + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.sum_nil, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
  · have := sum_take_drop_aux W j (i - (j + 1)) (by omega)
    rwa [show j + 1 + (i - (j + 1)) = i by omega] at this

/-- **pair improvement is sound**: every candidate bounds the true prefix sum `∑_{s ≤ i} w_s`. -/
theorem pairImprove_sound (plan : ℕ) (C : Coef) (M L : ℕ) (b : ℚ) (v W R p : List ℚ) (i : ℕ) (pi1 : ℚ)
    (w : ℕ → ℝ) (hWlen : i < W.length)
    (hW : ∀ s ≤ i, w s ≤ (W.getD s 0 : ℝ))
    (hp : ∀ j ≤ i, ∑ s ∈ range j, w s ≤ (p.getD j 0 : ℝ))
    (hpair : ∀ j < i, ∀ m t : ℕ, 1 ≤ m → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * v.getD j 0 + t * v.getD i 0 ≤ b →
      (m : ℝ) * w j + t * w i ≤ (C.bnd M L m t : ℝ) ∧
      ((C.bnd M L m t : ℚ) < m * R.getD j 0 + t * R.getD i 0 → (m : ℝ) * w j + t * w i ≤ 1))
    (hpi1 : ∑ s ∈ range (i + 1), w s ≤ (pi1 : ℝ)) :
    ∑ s ∈ range (i + 1), w s ≤ (pairImprove C M L b v W R p i pi1 plan : ℝ) := by
  unfold pairImprove
  -- the invariant of the three nested folds
  have key : ∀ (j : ℕ), j < i → ∀ (m t : ℕ), 1 ≤ m → m ≤ 7 → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * v.getD j 0 + t * v.getD i 0 ≤ b →
      ∑ s ∈ range (i + 1), w s ≤ (((p.getD j 0 + ((W.drop (j + 1)).take (i - (j + 1))).sum +
        (( if (m : ℚ) * R.getD j 0 + t * R.getD i 0 > C.bnd M L m t then 1 else C.bnd M L m t) +
          max 0 ((m : ℚ) - t) * W.getD i 0 + max 0 ((t : ℚ) - m) * W.getD j 0) / (max m t : ℕ)) : ℚ) : ℝ) := by
    intro j hj m t hm1 hm7 ht1 ht7 hleg
    obtain ⟨hC, h1⟩ := hpair j hj m t hm1 ht1 ht7 hleg
    have hpj := hp j hj.le
    rw [sum_drop_take W j i hWlen.le]
    -- split the prefix sum
    have hsplit : ∑ s ∈ range (i + 1), w s =
        ∑ s ∈ range j, w s + w j + ∑ s ∈ Ico (j + 1) i, w s + w i := by
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (show j ≤ i by omega),
        ← Finset.sum_Ico_consecutive _ (show j ≤ j + 1 by omega) (show j + 1 ≤ i by omega),
        Finset.sum_Ico_succ_top (le_refl j), Finset.Ico_self, Finset.sum_empty, zero_add]
      ring
    have hmid : ∑ s ∈ Ico (j + 1) i, w s ≤ ∑ s ∈ Ico (j + 1) i, (W.getD s 0 : ℝ) :=
      Finset.sum_le_sum fun s hs => hW s (by simp at hs; omega)
    -- the pair
    set Cv : ℚ := if (m : ℚ) * R.getD j 0 + t * R.getD i 0 > C.bnd M L m t then 1 else C.bnd M L m t
    have hCv : (m : ℝ) * w j + t * w i ≤ (Cv : ℝ) := by
      simp only [Cv]
      split_ifs with hgt
      · push_cast; exact h1 hgt
      · exact hC
    have hwi := hW i le_rfl
    have hwj := hW j hj.le
    have hpairsum : w j + w i ≤ (((Cv + max 0 ((m : ℚ) - t) * W.getD i 0 + max 0 ((t : ℚ) - m) * W.getD j 0) /
        (max m t : ℕ) : ℚ) : ℝ) := by
      push_cast
      rcases le_total t m with htm | htm
      · have hmax : (max m t : ℕ) = m := max_eq_left htm
        rw [max_eq_left (show (t : ℝ) ≤ m by exact_mod_cast htm), max_eq_right (by exact_mod_cast (show (0:ℝ) ≤ (m:ℝ) - t by
          have : (t : ℝ) ≤ m := by exact_mod_cast htm
          linarith) : (0:ℝ) ≤ (m:ℝ) - t), max_eq_left (by
          have : (t : ℝ) ≤ m := by exact_mod_cast htm
          linarith : (t:ℝ) - m ≤ 0)]
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
        have : ((m : ℝ) - t) * w i ≤ ((m : ℝ) - t) * (W.getD i 0 : ℝ) :=
          mul_le_mul_of_nonneg_left hwi (by have h' : (t : ℝ) ≤ m := (by exact_mod_cast htm); linarith)
        nlinarith
      · have hmax : (max m t : ℕ) = t := max_eq_right htm
        rw [max_eq_right (show (m : ℝ) ≤ t by exact_mod_cast htm), max_eq_left (by
          have : (m : ℝ) ≤ t := by exact_mod_cast htm
          linarith : (m:ℝ) - t ≤ 0), max_eq_right (by
          have : (m : ℝ) ≤ t := by exact_mod_cast htm
          linarith : (0:ℝ) ≤ (t:ℝ) - m)]
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < t by omega))]
        have : ((t : ℝ) - m) * w j ≤ ((t : ℝ) - m) * (W.getD j 0 : ℝ) :=
          mul_le_mul_of_nonneg_left hwj (by have h' : (m : ℝ) ≤ t := (by exact_mod_cast htm); linarith)
        nlinarith
    rw [hsplit]
    push_cast at hpairsum ⊢
    linarith
  -- now the folds
  apply foldl_inv_mem (fun acc : ℚ => ∑ s ∈ range (i + 1), w s ≤ (acc : ℝ)) _ _ _ hpi1
  intro acc j hj hacc
  have hj : j < i := by
    unfold trialIndices at hj
    split at hj
    · exact List.mem_range.mp hj
    · dsimp only at hj
      split at hj
      next h => rw [List.mem_singleton.mp hj]; exact h.2
      · contradiction
  apply foldl_inv_mem (fun acc : ℚ => ∑ s ∈ range (i + 1), w s ≤ (acc : ℝ)) _ _ _ hacc
  intro acc mt _ hacc
  dsimp only
  split
  · rename_i hm
    split
    · exact hacc
    · rw [Rat.cast_min]
      exact le_min hacc (key j hj mt.1 mt.2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2)
  · exact hacc

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Block
section
/-! # W8LOW: soundness of the block-pair bound (`blockZ`) of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- indices covered by the pairs `(i, J i)` of a list -/
def remSet (J : ℕ → ℕ) (L : List ℕ) : Finset ℕ := L.toFinset ∪ (L.map J).toFinset

theorem block_sound (n : ℕ) (J : ℕ → ℕ) (w : ℕ → ℝ) (Wv Cc : ℕ → ℝ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ i ∈ L, i ≤ J i ∧ J i < n) →
      (∀ i ∈ L, ∀ i' ∈ L, i < i' → J i' < J i) →
      (∀ s < n, w s ≤ Wv s) →
      (∀ i ∈ L, (i ≠ J i → w i + w (J i) ≤ Cc i) ∧ (i = J i → 2 * w i ≤ Cc i)) →
      ∀ z : ℝ, ∑ s ∈ range n, w s + ∑ s ∈ remSet J L, (Wv s - w s) ≤ z →
      ∑ s ∈ range n, w s ≤ L.foldl (fun z i => z - max 0 (Wv i + Wv (J i) - Cc i) / (if i = J i then 2 else 1)) z := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ z hz; simpa [remSet] using hz
  | cons i L ih =>
    intro hsort hJ hdec hW hpair z hz
    simp only [List.foldl_cons]
    rw [List.pairwise_cons] at hsort
    have hJi := hJ i (by simp)
    have hW' : ∀ s < n, 0 ≤ Wv s - w s := fun s hs => by linarith [hW s hs]
    -- `i` and `J i` are not covered by the tail
    have hnot : ∀ i' ∈ L, i' ≠ i ∧ i' ≠ J i ∧ J i' ≠ i ∧ J i' ≠ J i := by
      intro i' hi'
      have h1 := hsort.1 i' hi'
      have h2 := hdec i (by simp) i' (by simp [hi']) h1
      have h3 := (hJ i' (by simp [hi'])).1
      omega
    have hi_notin : i ∉ remSet J L := by
      simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => (hnot i h).1 rfl, fun i' hi' h => (hnot i' hi').2.2.1 h⟩
    have hj_notin : J i ∉ remSet J L := by
      simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => (hnot (J i) h).2.1 rfl, fun i' hi' h => (hnot i' hi').2.2.2 h⟩
    apply ih hsort.2 (fun i' hi' => hJ i' (by simp [hi'])) (fun a ha b hb hab => hdec a (by simp [ha]) b (by simp [hb]) hab)
      hW (fun i' hi' => hpair i' (by simp [hi']))
    obtain ⟨hp1, hp2⟩ := hpair i (by simp)
    have hrem : remSet J (i :: L) = insert i (insert (J i) (remSet J L)) := by
      ext s; simp [remSet]; tauto
    rw [hrem] at hz
    by_cases hij : i = J i
    · have hins : insert i (insert (J i) (remSet J L)) = insert i (remSet J L) := by rw [← hij]; simp
      rw [hins, Finset.sum_insert hi_notin] at hz
      rw [if_pos hij]
      have h2 := hp2 hij
      have hwi := hW i (by omega)
      have : max 0 (Wv i + Wv (J i) - Cc i) / 2 ≤ Wv i - w i := by
        rw [← hij, div_le_iff₀ (by norm_num)]
        apply max_le <;> linarith
      linarith
    · rw [Finset.sum_insert (by simp [hij, hi_notin]), Finset.sum_insert hj_notin] at hz
      rw [if_neg hij, div_one]
      have h1 := hp1 hij
      have hwi := hW i (by omega)
      have hwj := hW (J i) hJi.2
      have : max 0 (Wv i + Wv (J i) - Cc i) ≤ (Wv i - w i) + (Wv (J i) - w (J i)) := by
        apply max_le <;> linarith
      linarith

/-- the start: `∑ w + ∑_{rem} (W - w) ≤ ∑ W` -/
theorem block_start (n : ℕ) (J : ℕ → ℕ) (w Wv : ℕ → ℝ) (L : List ℕ) (hJ : ∀ i ∈ L, i ≤ J i ∧ J i < n)
    (hW : ∀ s < n, w s ≤ Wv s) :
    ∑ s ∈ range n, w s + ∑ s ∈ remSet J L, (Wv s - w s) ≤ ∑ s ∈ range n, Wv s := by
  have hsub : remSet J L ⊆ range n := by
    intro s hs
    simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map] at hs
    rw [Finset.mem_range]
    rcases hs with hs | ⟨i, hi, rfl⟩
    · have := hJ s hs; omega
    · exact (hJ i hi).2
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => Wv s - w s) hsub (fun s hs _ => by
    have := hW s (Finset.mem_range.1 hs); show 0 ≤ Wv s - w s; linarith)
  have e : ∑ s ∈ range n, (Wv s - w s) = ∑ s ∈ range n, Wv s - ∑ s ∈ range n, w s := Finset.sum_sub_distrib _ _
  linarith

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.NodeInv
section
/-! # W8LOW: the node invariant of `p8final` (pair indices, fold invariant, `nodeOK_sound`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem mem_pairIdx {N : ℕ} {r : ℤ} {i : ℕ} (hi : i ∈ pairIdx N r) :
    2 * (i : ℤ) ≤ r ∧ r - i < N ∧ i < N := by
  unfold pairIdx at hi
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨s, hs, rfl⟩ := hi
  have hlo : (0 : ℤ) ≤ max 0 (r - N + 1) := le_max_left _ _
  have hs' : (s : ℤ) < min (N : ℤ) (r / 2 + 1) - max 0 (r - N + 1) := by
    have := Int.lt_toNat.1 hs; omega
  have e : (((max 0 (r - N + 1) + s).toNat : ℕ) : ℤ) = max 0 (r - N + 1) + s := Int.toNat_of_nonneg (by omega)
  rw [e]
  have h1 : max 0 (r - N + 1) + s < min (N : ℤ) (r / 2 + 1) := by omega
  have h2 : max 0 (r - N + 1) + s < r / 2 + 1 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h3 : max 0 (r - N + 1) + s < N := lt_of_lt_of_le h1 (min_le_left _ _)
  have h4 : r - N + 1 ≤ max 0 (r - N + 1) := le_max_right _ _
  refine ⟨by omega, by omega, ?_⟩
  have : ((max 0 (r - N + 1) + s).toNat : ℤ) < N := by rw [e]; exact h3
  exact_mod_cast this

theorem pairIdx_sorted (N : ℕ) (r : ℤ) : (pairIdx N r).Pairwise (· < ·) := by
  unfold pairIdx
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range)
  intro a b _ _ hab
  have hlo : (0 : ℤ) ≤ max 0 (r - N + 1) := le_max_left _ _
  omega


theorem getD_snoc (l : List ℚ) (a : ℚ) (s : ℕ) :
    (l ++ [a]).getD s 0 = if s < l.length then l.getD s 0 else if s = l.length then a else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : s - l.length ≠ 0 := by omega
    simp [this]

section Inv

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- the windows have nothing beyond index `⌊u⌋` -/
theorem w_zero (S : Sys C M L H B u h U wf Fs) {s : ℕ} (hs : ⌊u⌋₊ ≤ s) : wf (u - s) = 0 := by
  apply (S.zero _ _).1
  have h1 : (⌊u⌋₊ : ℝ) ≤ s := by exact_mod_cast hs
  have h2 := Nat.lt_floor_add_one u
  linarith

/-- the true total over the node's windows exceeds `B·U` -/
theorem total_gt (S : Sys C M L H B u h U wf Fs) {n : ℕ} (hnU : (n : ℝ) ≤ U) (hUn : U ≤ n + 1) :
    B * U < ∑ s ∈ range n, wf (u - s) := by
  have hm := S.mass
  have hf1 : n ≤ ⌊U⌋₊ := Nat.le_floor hnU
  have hf2 : ⌊U⌋₊ ≤ n + 1 := by
    have := Nat.floor_le_floor (show U ≤ ((n + 1 : ℕ) : ℝ) by push_cast; exact hUn)
    rwa [Nat.floor_natCast] at this
  rcases Nat.eq_or_lt_of_le hf1 with he | hlt
  · rwa [← he] at hm
  · have he : ⌊U⌋₊ = n + 1 := by omega
    rw [he, Finset.sum_range_succ] at hm
    have hz : wf (u - n) = 0 := (S.zero _ (by linarith [S.u_le_U])).1
    rw [hz, add_zero] at hm
    exact hm

/-- the score at window `s` is at least the total minus the earlier windows -/
theorem score_lb (S : Sys C M L H B u h U wf Fs) (n s : ℕ) :
    ∑ r ∈ range n, wf (u - r) - ∑ r ∈ range s, wf (u - r) ≤ Fs (u - s) := by
  rw [S.score s]
  have hnn : ∀ r : ℕ, 0 ≤ wf (u - r) := fun r => S.wf_nn _
  rcases le_total n s with hns | hsn
  · have : ∑ r ∈ range n, wf (u - r) ≤ ∑ r ∈ range s, wf (u - r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hns) (fun r _ _ => hnn r)
    have : 0 ≤ ∑ r ∈ Ico s ⌊u⌋₊, wf (u - r) := Finset.sum_nonneg fun r _ => hnn r
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ hsn, add_sub_cancel_left]
    -- `∑_{Ico s n} ≤ ∑_{Ico s ⌊u⌋}`: the extra terms vanish
    calc ∑ r ∈ Ico s n, wf (u - r) = ∑ r ∈ (Ico s n).filter (· < ⌊u⌋₊), wf (u - r) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          split_ifs with hr
          · rfl
          · exact w_zero S (not_lt.1 hr)
      _ ≤ ∑ r ∈ Ico s ⌊u⌋₊, wf (u - r) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hnn r)
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
          omega

end Inv

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.NodeStep
section
/-! # W8LOW: the fold invariant of `nodeStep` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- invariant after `i` steps of the window loop -/
def NInv (M : ℕ) (u : ℝ) (wf Fs : ℝ → ℝ) (i : ℕ) (st : St) : Prop :=
  (st.ok = true → False) ∧
  (st.ok = false →
    st.W.length = i ∧ st.R.length = i ∧ st.p.length = i + 1 ∧
    (∀ s < i, wf (u - s) ≤ (st.W.getD s 0 : ℝ)) ∧
    (∀ s < i, ∃ y : ℝ, y ≤ Fs (u - s) ∧ ((st.R.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y) ∧
    (∀ j ≤ i, ∑ s ∈ range j, wf (u - s) ≤ (st.p.getD j 0 : ℝ)))

theorem vlist_getD (n : ℕ) (uu : ℚ) (i : ℕ) (hi : i < n) :
    ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD i 0 = uu - i := by
  rw [List.getD_eq_getElem?_getD]
  simp [hi]

section Step

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

section
set_option maxHeartbeats 2000000
/-- Evaluate one upper bound only. Selection is a hint, independent of soundness. -/
theorem pick_ge (C : Coef) (M : ℕ) (b x y : ℚ) (j : ℕ) :
    stepZ1 C M b x y ≤ pick C M b x y j := by
  let k := min 60 (floorN (b / x))
  let v (i : ℕ) : ℚ :=
    let r := min x (b / i)
    let e := (x-r)*C.d k
    let a := max (1 / (i : ℚ)) (min (C.p i) (C.d (i+2) * max 0 (r-1)))
    (if rank M r (y-e) > C.p i then min a (C.f i) else a) + e
  have aux (ls : List ℕ) (a : ℚ) : ls.foldl (fun z i => min z (v i)) a ≤ a := by
    induction ls generalizing a with
    | nil => exact le_rfl
    | cons i ls ih => exact le_trans (ih _) (min_le_left _ _)
  have ha : stepZ1 C M b x y ≤ min (C.p k) (C.d k * (x-1)) :=
    aux ((List.range' k 2).filter fun i => decide (i ≤ 60)) _
  have hb : stepZ1 C M b x y ≤ v k := by
    have hk : k ≤ 60 := min_le_left _ _
    change ((List.range' k 2).filter fun i => decide (i ≤ 60)).foldl
      (fun z i => min z (v i)) (min (C.p k) (C.d k * (x-1))) ≤ v k
    simp only [List.range'_succ,List.filter_cons,hk,decide_true,↓reduceIte,List.foldl_cons]
    exact le_trans (aux _ _) (min_le_right _ _)
  let r := min x (b / k)
  let e := (x-r)*C.d k
  unfold pick
  dsimp only
  split
  · exact ha.trans (min_le_left _ _)
  split
  · exact ha.trans (min_le_right _ _)
  split
  · split
    next hc =>
      refine hb.trans ?_
      dsimp only [v]
      rw [ite_eq_left hc]
      exact add_le_add_left (min_le_right _ _) _
    · exact ha.trans (min_le_left _ _)
  · exact le_rfl

end

theorem step_inv (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n depth plan : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (i : ℕ) (hi : i < n) (st : St) (hI : NInv M u wf Fs i st) :
    NInv M u wf Fs (i + 1)
      (nodeStep C M L n depth plan (Hq * uu + 1) (Bq * l) ((List.range n).map fun i : ℕ => uu - (i : ℚ)) st i) := by
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hnl) hlU
  have hUn : U ≤ n + 1 := le_trans hUu (by exact_mod_cast hun)
  have hT : B * l < ∑ s ∈ range n, wf (u - s) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlU hB) (total_gt S hnU hUn)
  obtain ⟨hok, hrest⟩ := hI
  cases hst : st.ok
  swap
  · exact absurd hst hok
  obtain ⟨hWl, hRl, hpl, hW, hR, hp⟩ := hrest hst
  have hyF : (((Bq * l - st.p.getD i 0 : ℚ)) : ℝ) ≤ Fs (u - i) := by
    have h1 := hp i le_rfl
    have h2 := score_lb S n i
    push_cast; rw [hBq]; linarith
  have hi1 : (i : ℝ) + 1 ≤ uu := by
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
    linarith
  let key := if plan = 0 then 2 else stepHint plan i % 8
  have hz1v : wf (u-i) ≤ (pick C M (Hq*uu+1) (uu-i) (Bq*l-st.p.getD i 0) key : ℝ) :=
    (window_bound' S hUu hH3 Hq hHq Cnn i hi1 _ hyF).trans
      (by exact_mod_cast pick_ge C M (Hq*uu+1) (uu-i) (Bq*l-st.p.getD i 0) key)
  unfold nodeStep
  simp only [hst, vlist_getD n uu i hi, Bool.false_eq_true, if_false]
  generalize hy : Bq * l - st.p.getD i 0 = y at hyF hz1v ⊢
  generalize hz1 : pick C M (Hq * uu + 1) (uu - i) y key = z1 at hz1v ⊢
  have hRt : ((rank M (uu - i) y : ℚ) : ℝ) ≤ rankR M (u - i) (y : ℝ) := by
    rw [rank_cast]; push_cast
    exact rank_le_true S (by linarith [S.u_le_U]) hyF
  generalize hRi : rank M (uu - i) y = Ri at hRt ⊢
  by_cases hR1 : 1 < Ri
  · exfalso
    have h1 := S.rank_le _ _ (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith) hyF
    have h2 : (1 : ℝ) < Ri := by exact_mod_cast hR1
    linarith
  rw [ite_eq_right (show ¬(plan = 0 ∧ 1 < Ri) from fun e => hR1 e.2)]
  have hz : wf (u - i) ≤ ((if i = 0 then z1 else if key = 6 then st.W.getD (i-1) 0
        else min z1 (st.W.getD (i - 1) 0) : ℚ) : ℝ) := by
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0];exact hz1v
    rw [ite_eq_right hi0]
    have h1 := hW (i - 1) (by omega)
    have h2 : wf (u - i) ≤ wf (u - ((i - 1 : ℕ) : ℝ)) :=
      S.mono _ _ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        (sub_le_self _ (Nat.cast_nonneg _))
    split
    · exact h2.trans h1
    · rw [Rat.cast_min]; exact le_min hz1v (h2.trans h1)
  generalize hzd : (if i = 0 then z1 else if key = 6 then st.W.getD (i-1) 0
        else min z1 (st.W.getD (i - 1) 0)) = z at hz ⊢
  -- the extended lists
  have hW' : ∀ s ≤ i, wf (u - s) ≤ ((st.W ++ [z]).getD s 0 : ℝ) := by
    intro s hs
    rw [getD_snoc, hWl]
    rcases Nat.lt_or_ge s i with h | h
    · rw [if_pos h]; exact hW s h
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact hz
  have hR' : ∀ s ≤ i, ∃ y' : ℝ, y' ≤ Fs (u - s) ∧
      (((st.R ++ [Ri]).getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y' := by
    intro s hs
    rw [getD_snoc, hRl]
    rcases Nat.lt_or_ge s i with h | h
    · rw [if_pos h]; exact hR s h
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact ⟨y, hyF, hRt⟩
  have hpair : ∀ j < i, ∀ m t : ℕ, 1 ≤ m → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD j 0 +
        t * ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD i 0 ≤ Hq * uu + 1 →
      (m : ℝ) * wf (u - j) + t * wf (u - i) ≤ (C.bnd M L m t : ℝ) ∧
      ((C.bnd M L m t : ℚ) < m * (st.R ++ [Ri]).getD j 0 + t * (st.R ++ [Ri]).getD i 0 →
        (m : ℝ) * wf (u - j) + t * wf (u - i) ≤ 1) := by
    intro j hj m t hm ht hmt hleg
    rw [vlist_getD n uu j (by omega), vlist_getD n uu i hi] at hleg
    have hleg' : (m : ℝ) * (uu - j) + t * (uu - i) ≤ H * uu + 1 := by
      have : (((m : ℚ) * (uu - j) + t * (uu - i) : ℚ) : ℝ) ≤ ((Hq * uu + 1 : ℚ) : ℝ) := by
        exact_mod_cast hleg
      push_cast at this ⊢; rw [← hHq]; linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hji : (j : ℝ) ≤ i := by exact_mod_cast (by omega : j ≤ i)
    have hL' := legal_pair_clip S hUu m t hj0 hi0 (by linarith) (by linarith) hleg'
    have hju : u - j ≤ u := by linarith
    have hiu : u - i ≤ u := by linarith
    refine ⟨S.pairC m t _ _ hm ht (Or.inl hmt) hju hiu hL', fun hlt => ?_⟩
    obtain ⟨yj, hyj, hRj⟩ := hR' j (by omega)
    obtain ⟨yi, hyi, hRi'⟩ := hR' i le_rfl
    apply S.pair1 m t _ _ yj yi hm ht (Or.inl hmt) hju hiu hL' hyj hyi
    have h1 : ((C.bnd M L m t : ℚ) : ℝ) < (((m : ℚ) * (st.R ++ [Ri]).getD j 0 +
        t * (st.R ++ [Ri]).getD i 0 : ℚ) : ℝ) := by exact_mod_cast hlt
    push_cast at h1
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith [mul_le_mul_of_nonneg_left hRj hm0, mul_le_mul_of_nonneg_left hRi' ht0]
  have hpi1 : ∑ s ∈ range (i + 1), wf (u - s) ≤ ((st.p.getD i 0 + z : ℚ) : ℝ) := by
    rw [sum_range_succ]; push_cast; linarith [hp i le_rfl]
  have hpi' : ∑ s ∈ range (i + 1), wf (u - s) ≤
      ((if 5 ≤ depth ∨ n ≤ 8 then pairImprove C M L (Hq * uu + 1)
          ((List.range n).map fun i : ℕ => uu - (i : ℚ)) (st.W ++ [z]) (st.R ++ [Ri]) st.p i
          (st.p.getD i 0 + z) plan else st.p.getD i 0 + z : ℚ) : ℝ) := by
    split_ifs
    · exact pairImprove_sound plan C M L _ _ _ _ _ i _ (fun s => wf (u - s)) (by simp [hWl]) hW'
        (fun j hj => hp j hj) hpair hpi1
    · exact hpi1
  generalize hpd : (if 5 ≤ depth ∨ n ≤ 8 then pairImprove C M L (Hq * uu + 1)
          ((List.range n).map fun i : ℕ => uu - (i : ℚ)) (st.W ++ [z]) (st.R ++ [Ri]) st.p i
          (st.p.getD i 0 + z) plan else st.p.getD i 0 + z) = pi' at hpi' ⊢
  split_ifs with hex
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have hle : ∀ s ∈ Ico (i + 1) n, wf (u - s) ≤ (z : ℝ) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      have : ((i : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : i ≤ s)
      exact le_trans (S.mono _ _ (by linarith) (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)) hz
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hsplit := Finset.sum_range_add_sum_Ico (fun s : ℕ => wf (u - s)) (show i + 1 ≤ n by omega)
    have hex' : (((pi' + ((n - 1 - i : ℕ) : ℚ) * z : ℚ)) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by
      exact_mod_cast hex.2
    push_cast at hex'
    rw [show n - 1 - i = n - (i + 1) by omega] at hex'
    rw [hBq] at hex'
    linarith
  · refine ⟨fun h => by simp at h, fun _ => ⟨by simp [hWl], by simp [hRl], by simp [hpl], ?_, ?_, ?_⟩⟩
    · intro s hs; exact hW' s (by omega)
    · intro s hs; exact hR' s (by omega)
    · intro j hj
      rw [getD_snoc, hpl]
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · rw [if_pos h]; exact hp j (by omega)
      · rw [if_neg (by omega), if_pos (by omega)]
        have : j = i + 1 := by omega
        subst this; exact hpi'

end Step

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.NodeOK
section
/-! # W8LOW: soundness of one bisection node of `p8final` (`nodeOK_sound`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem list_sum_getD (l : List ℚ) : ((l.sum : ℚ) : ℝ) = ∑ s ∈ range l.length, ((l.getD s 0 : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [Rat.cast_add, ih]
    simp [add_comm]

theorem blockZ_cast (L : List ℕ) (J : ℕ → ℕ) (Wq Cq : ℕ → ℚ) (z : ℚ) :
    ((L.foldl (fun z i => z - max 0 (Wq i + Wq (J i) - Cq i) / (if i = J i then 2 else 1)) z : ℚ) : ℝ)
      = L.foldl (fun z i => z - max 0 ((Wq i : ℝ) + Wq (J i) - Cq i) / (if i = J i then 2 else 1)) (z : ℝ) := by
  induction L generalizing z with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    split_ifs <;> push_cast <;> ring_nf

theorem mem_mRange {L m : ℕ} (h : m ∈ mRange L) : 2 ≤ m ∧ m ≤ 6 := by
  unfold mRange at h
  split_ifs at h <;> simp at h <;> omega

theorem mem_mRange_used {L m : ℕ} (h : m ∈ mRange L) : pairUsed L m m := by
  unfold mRange at h
  unfold pairUsed
  split_ifs at h with hL <;> simp at h <;> omega

section Block

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- the block-pair reduction bounds the true total -/
theorem block_bound (S : Sys C M L H B u h U wf Fs) (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    {n : ℕ} {uu : ℚ} (hUu : U ≤ uu) (hnu : (n : ℝ) ≤ uu) (st : St) (hWl : st.W.length = n)
    (hW : ∀ s < n, wf (u - s) ≤ (st.W.getD s 0 : ℝ))
    (hR : ∀ s < n, ∃ y : ℝ, y ≤ Fs (u - s) ∧ ((st.R.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y)
    (m : ℕ) (hm : m ∈ mRange L) :
    ∑ s ∈ range n, wf (u - s) ≤ (blockZ C M L n (Hq * uu + 1) uu st m : ℝ) := by
  obtain ⟨hm2, hm6⟩ := mem_mRange hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  set r : ℤ := ceilQ (2 * uu - (Hq * uu + 1) / m) with hr
  have hrge : 2 * uu - (Hq * uu + 1) / m ≤ (r : ℚ) := Int.le_ceil _
  set J : ℕ → ℕ := fun i => (r - i).toNat with hJ
  set C0 : ℚ := C.bnd M L m m / m with hC0
  set Cq : ℕ → ℚ := fun i => if st.R.getD i 0 + st.R.getD (J i) 0 > C0 then 1 / (m : ℚ) else C0 with hCq
  have hblk : blockZ C M L n (Hq * uu + 1) uu st m =
      (pairIdx n r).foldl (fun z i => z - max 0 (st.W.getD i 0 + st.W.getD (J i) 0 - Cq i) /
        (if i = J i then 2 else 1)) st.W.sum := rfl
  rw [hblk, blockZ_cast]
  have hJn : ∀ i ∈ pairIdx n r, i ≤ J i ∧ J i < n ∧ ((J i : ℕ) : ℤ) = r - i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_pairIdx hi
    have e : ((J i : ℕ) : ℤ) = r - i := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_, e⟩ <;> omega
  -- the pair bound for each block pair
  have hpairw : ∀ i ∈ pairIdx n r, wf (u - i) + wf (u - J i) ≤ ((Cq i : ℚ) : ℝ) := by
    intro i hi
    obtain ⟨hiJ, hJlt, e⟩ := hJn i hi
    have hilt : i < n := by omega
    -- legality of `m` copies of each time
    have hsum : ((i : ℕ) : ℚ) + ((J i : ℕ) : ℚ) = (r : ℚ) := by exact_mod_cast (by omega : (i : ℤ) + (J i : ℤ) = r)
    have hlegq : ((2 * m : ℕ) : ℚ) * uu - (m * ((i : ℚ) + (J i : ℚ))) ≤ Hq * uu + 1 := by
      rw [hsum]
      have := (le_div_iff₀ hmq).1 (show 2 * uu - r ≤ (Hq * uu + 1) / m by linarith)
      push_cast; nlinarith
    have hleg' : ((2 * m : ℕ) : ℝ) * uu - (m * ((i : ℝ) + (J i : ℝ))) ≤ H * uu + 1 := by
      rw [← hHq]; exact_mod_cast hlegq
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hJ0 : (0 : ℝ) ≤ (J i : ℕ) := Nat.cast_nonneg _
    have hJn' : ((J i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hJlt
    have hiJ' : (i : ℝ) ≤ (J i : ℕ) := by exact_mod_cast hiJ
    have hL := legal_pair_clip S hUu m m hi0 hJ0 (by linarith) (by linarith) (by push_cast at hleg'; linarith)
    have hiu : u - i ≤ u := by linarith
    have hJu : u - (J i : ℕ) ≤ u := by linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hP := S.pairC m m _ _ (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL
    have hC0r : ((C0 : ℚ) : ℝ) = (C.bnd M L m m : ℝ) / m := by rw [hC0]; push_cast; rfl
    simp only [hCq]
    split_ifs with hgt
    · -- supports too large: the pair carries at most `1`
      obtain ⟨yi, hyi, hRi⟩ := hR i hilt
      obtain ⟨yj, hyj, hRj⟩ := hR (J i) hJlt
      have h1 := S.pair1 m m _ _ yi yj (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL hyi hyj (by
        have h2 : ((C0 : ℚ) : ℝ) < ((st.R.getD i 0 + st.R.getD (J i) 0 : ℚ) : ℝ) := by exact_mod_cast hgt
        rw [hC0r] at h2; push_cast at h2
        rw [div_lt_iff₀ hm0] at h2
        nlinarith)
      push_cast
      rw [le_div_iff₀ hm0]; linarith
    · rw [hC0r, le_div_iff₀ hm0]; linarith
  have hst := block_sound n J (fun s => wf (u - s)) (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (fun i => ((Cq i : ℚ) : ℝ))
    (pairIdx n r) (pairIdx_sorted n r) (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩)
    (fun i hi i' hi' hlt => by
      have := (hJn i hi).2.2; have := (hJn i' hi').2.2; omega)
    hW
    (fun i hi => ⟨fun _ => hpairw i hi, fun he => by
      have := hpairw i hi; rw [← he] at this; linarith⟩)
    (st.W.sum : ℝ) (by
      have := block_start n J (fun s => wf (u - s)) (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (pairIdx n r)
        (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩) hW
      rw [list_sum_getD, hWl]; exact this)
  exact hst

/-- **one node is sound**: if `nodeOK` accepts the node `[l, uu] ⊆ [n, n+1]`, no window system with
`U ∈ [l, uu]` exists. -/
theorem nodeOK_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n depth plan : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (hok : nodeOK C M Hq Bq L n l uu depth plan = true) : False := by
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hnl) hlU
  have hUn : U ≤ n + 1 := le_trans hUu (by exact_mod_cast hun)
  have hT : B * l < ∑ s ∈ range n, wf (u - s) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlU hB) (total_gt S hnU hUn)
  have hInv := foldl_range_inv (nodeStep C M L n depth plan (Hq * uu + 1) (Bq * l)
      ((List.range n).map fun i : ℕ => uu - (i : ℚ))) (NInv M u wf Fs) ⟨[], [], [0], false⟩ n
    ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, rfl, fun s hs => by omega, fun s hs => by omega,
      fun j hj => by
        have : j = 0 := by omega
        subst this; simp⟩⟩
    (fun i st hi h => step_inv S Hq Bq hHq hBq hH3 hB Cnn hlU hUu hnl hun i hi st h)
  unfold nodeOK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
  generalize (List.range n).foldl (nodeStep C M L n depth plan (Hq * uu + 1) (Bq * l)
      ((List.range n).map fun i : ℕ => uu - (i : ℚ))) ⟨[], [], [0], false⟩ = st at hInv hok
  obtain ⟨hok1, hrest⟩ := hInv
  cases hst : st.ok
  swap
  · exact hok1 hst
  obtain ⟨hWl, -, -, hW, hR, hp⟩ := hrest hst
  rw [hst] at hok
  rcases hok with (hok | hok) | ⟨m, hm, hok⟩
  · simp at hok
  · have h1 := hp n le_rfl
    have h2 : ((st.p.getD n 0 : ℚ) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by exact_mod_cast hok
    push_cast at h2; rw [hBq] at h2
    linarith
  · have hm : m ∈ mRange L := by
      unfold trialBlocks at hm
      split at hm
      · exact hm
      · dsimp only at hm
        split at hm
        next h => rwa [List.mem_singleton.mp hm]
        · contradiction
    have h1 := block_bound S Hq hHq hUu (by linarith) st hWl hW hR m hm
    have h2 : ((blockZ C M L n (Hq * uu + 1) uu st m : ℚ) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by exact_mod_cast hok
    push_cast at h2; rw [hBq] at h2
    linarith

section
set_option maxHeartbeats 2000000
theorem stripe_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (xs : List (ℕ × ℕ)) (hok : stripe C M (Hq * uu + 1) uu (Bq * l) n xs 0 0 = true) : False := by
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hnl) hlU
  have hUn : U ≤ n + 1 := le_trans hUu (by exact_mod_cast hun)
  have hT : ((Bq * l : ℚ) : ℝ) < ∑ s ∈ range n, wf (u - s) := by
    rw [Rat.cast_mul, hBq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlU hB) (total_gt S hnU hUn)
  suffices hx : ∀ (i : ℕ) (p : ℚ), (∑ s ∈ range i, wf (u - s)) ≤ (p : ℝ) →
      stripe C M (Hq * uu + 1) uu (Bq * l) n xs i p = true → False from hx 0 0 (by simp) hok
  clear hok
  induction xs with
  | nil =>
    intro i p hp he
    simp only [stripe, decide_eq_true_eq] at he
    obtain ⟨rfl,hp'⟩ := he
    exact hT.not_ge (hp.trans (by exact_mod_cast hp'))
  | cons a xs ih =>
    obtain ⟨s,j⟩ := a
    intro i p hp he
    simp only [stripe, Bool.and_eq_true, decide_eq_true_eq] at he
    have hi : (i : ℝ) + 1 ≤ (uu : ℝ) := le_trans (by exact_mod_cast Nat.succ_le_of_lt he.1) (hnU.trans hUu)
    have hy : ((Bq * l - p : ℚ) : ℝ) ≤ Fs (u - i) := by
      rw [Rat.cast_sub]
      exact (sub_le_sub hT.le hp).trans (score_lb S n i)
    let z := pick C M (Hq * uu + 1) (uu-i) (Bq*l-p) j
    have hz : wf (u-i) ≤ (z : ℝ) :=
      (window_bound' S hUu hH3 Hq hHq Cnn i hi _ hy).trans (by exact_mod_cast pick_ge C M (Hq*uu+1) (uu-i) (Bq*l-p) j)
    refine ih (i+s) (p+s*z) ?_ he.2
    rw [← sum_range_add_sum_Ico _ (Nat.le_add_right i s)]
    push_cast
    apply add_le_add hp
    calc
      _ ≤ ∑ _r ∈ Ico i (i+s), (z : ℝ) := by
        apply sum_le_sum
        intro r hr
        exact (S.mono _ _ (sub_le_sub_left (by exact_mod_cast (mem_Ico.mp hr).1) _) (sub_le_self _ (Nat.cast_nonneg i))).trans hz
      _ = _ := by simp [sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem tile_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (xs : List Segment) (hok : tile C M Hq Bq L n xs l uu = true) : False := by
  induction xs generalizing l with
  | nil => simp [tile] at hok
  | cons s xs ih =>
    obtain ⟨j,d,a⟩ := s
    simp only [tile, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨h1,h2⟩,ha⟩,ht⟩ := hok
    by_cases hr : U ≤ ((n + (j:ℚ)/128 : ℚ) : ℝ)
    · split at ha
      · exact nodeOK_sound S Hq Bq hHq hBq hH3 hB Cnn hlU hr hnl (h2.trans hun) ha
      · exact stripe_sound S Hq Bq hHq hBq hH3 hB Cnn hlU hr hnl (h2.trans hun) a ha
    · rcases ht with h | h
      · rw [h] at hr
        exact hr hUu
      · exact ih (lt_of_not_ge hr).le (hnl.trans h1) h
end

/-- **bisection is sound** -/
theorem valid_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k) (n deep : ℕ) :
    ∀ (fuel : ℕ) (l uu : ℚ) (depth : ℕ), (l : ℝ) ≤ U → U ≤ uu → (n : ℚ) ≤ l → uu ≤ n + 1 →
      valid C M Hq Bq L n deep fuel l uu depth = true → False := by
  intro fuel
  induction fuel with
  | zero => intro l uu depth _ _ _ _ hv; simp [valid] at hv
  | succ fuel ih =>
    intro l uu depth hlU hUu hnl hun hv
    simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with hv | ⟨⟨_, hv1⟩, hv2⟩
    · exact nodeOK_sound S Hq Bq hHq hBq hH3 hB Cnn hlU hUu hnl hun hv
    · have hluR : (l : ℝ) ≤ uu := le_trans hlU hUu
      have hlu : l ≤ uu := by exact_mod_cast hluR
      rcases le_total U (((l + uu) / 2 : ℚ) : ℝ) with hU | hU
      · exact ih l ((l + uu) / 2) (depth + 1) hlU hU hnl (by linarith) hv1
      · exact ih ((l + uu) / 2) uu (depth + 1) hU hUu (by linarith) hun hv2

end Block

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Go
section
/-! # W8LOW: soundness of one parameter row of `p8final` on `first ≤ U ≤ K` (bisection part) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- computed nonnegativity of the coefficient tables -/
def coefNN (C : Coef) : Bool :=
  C.P.all (fun x => decide (0 ≤ x)) && C.D.all (fun x => decide (0 ≤ x)) && C.F.all (fun x => decide (0 ≤ x))

theorem getD_nn {l : List ℚ} (h : l.all (fun x => decide (0 ≤ x)) = true) (k : ℕ) : 0 ≤ l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hk : l[k]? with _ | x
  · simp
  · simp only [Option.getD_some]
    rw [List.all_eq_true] at h
    simpa using h x (List.mem_of_getElem? hk)

theorem coefNN_sound {C : Coef} (h : coefNN C = true) : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k := by
  simp only [coefNN, Bool.and_eq_true] at h
  intro k
  exact ⟨getD_nn h.1.1 k, getD_nn h.1.2 k, getD_nn h.2 k⟩

section Go

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- **bisection part of a row**: an accepted row admits no window system with `first ≤ U ≤ K`, except possibly
the separately treated segment `U < 2` when `⌊H⌋ = 4` (and `first = 1`). -/
theorem go_mid_sound (Hq Bq : ℚ) (first deep : ℕ) (hgo : go M Hq Bq L first deep = true)
    (hC : mkCoef M L (floorN Hq) = some C) (hnn : coefNN C = true)
    (S : Sys C M L H B u h U wf Fs) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (hfirst : (first : ℝ) ≤ U) (hK : U ≤ rowK Hq)
    (hfK : first < rowK Hq) (hend : ¬ (U < 2 ∧ floorN Hq = 4)) : False := by
  have Cnn := coefNN_sound hnn
  unfold go at hgo
  rw [hC] at hgo
  simp only [Bool.and_eq_true, List.all_eq_true] at hgo
  obtain ⟨-, hall⟩ := hgo
  have hU1 : 1 ≤ U := le_trans S.one_le_u S.u_le_U
  set K := rowK Hq with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef, rowK]; omega
  -- the segment `[n, n+1]` containing `U`
  set n := min ⌊U⌋₊ (K - 1) with hn
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
  have hUn : U ≤ n + 1 := by
    rcases le_total ⌊U⌋₊ (K - 1) with h1 | h1
    · rw [hn, min_eq_left h1]; exact (Nat.lt_floor_add_one U).le
    · rw [hn, min_eq_right h1]
      have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub hK1]; push_cast; ring
      rw [this]; exact hK
  have hfn : first ≤ n := by
    have h1 : first ≤ ⌊U⌋₊ := Nat.le_floor hfirst
    omega
  have hnK : n < K := by omega
  have hmem : n ∈ List.range' first (K - first) := by
    rw [List.mem_range'_1]; omega
  have hv := hall n hmem
  rw [if_neg (by
    rintro ⟨h1, h2⟩
    apply hend
    refine ⟨?_, h2⟩
    have : ⌊U⌋₊ ≤ 1 ∨ K - 1 ≤ 1 := by omega
    rcases this with h3 | h3
    · have := Nat.lt_floor_add_one U
      have : (⌊U⌋₊ : ℝ) ≤ 1 := by exact_mod_cast h3
      linarith
    · have : K ≤ 2 := by omega
      rw [hKdef,rowK] at this; omega)] at hv
  unfold planned at hv
  dsimp only at hv
  split at hv
  · exact tile_sound S Hq Bq hHq hBq hH3 hB Cnn (n := n) (l := n) (uu := n + 1)
      (by exact_mod_cast hnU) (by exact_mod_cast hUn) le_rfl le_rfl _ hv
  · exact valid_sound S Hq Bq hHq hBq hH3 hB Cnn n deep (deep + 1) n (n + 1) 0
      (by exact_mod_cast hnU) (by exact_mod_cast hUn) le_rfl le_rfl hv

end Go

end Shortcut.W8LOW.P8
end
