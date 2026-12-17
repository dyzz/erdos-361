module
public import Shortcut.W8LOW.P8.Go

@[expose] public section

-- Shortcut.W8LOW.P8.Endpoint
section
/-! # W8LOW: the `n = 1`, `⌊H⌋ = 4` segment of Proposition 8.158 (`endpointOK`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- an affine function nonpositive at both ends of an interval is nonpositive on it -/
theorem affine_interp {a c U α β : ℝ} (hU1 : a ≤ U) (hU2 : U ≤ c) (ha : α * a + β ≤ 0) (hc : α * c + β ≤ 0) :
    α * U + β ≤ 0 := by
  rcases eq_or_lt_of_le (hU1.trans hU2) with h | h
  · have : U = a := le_antisymm (h ▸ hU2) hU1
    rw [this]; exact ha
  · have e : (c - a) * (α * U + β) = (c - U) * (α * a + β) + (U - a) * (α * c + β) := by ring
    have h1 : (c - U) * (α * a + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
    have h2 : (U - a) * (α * c + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.2 h) hpos
    linarith

section Endpoint

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

theorem endpoint_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hB : 0 ≤ B) (hB2 : Bq < 1 / 2) (h4 : floorN Hq = 4) (hD4 : C.d 4 ≤ 1 / 2)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k) (hU2 : U < 2)
    (hep : endpointOK C Hq Bq L = true) : False := by
  -- `4 ≤ H < 5`
  have hHq4 : (4 : ℚ) ≤ Hq ∧ Hq < 5 := by
    have h0 : (0 : ℚ) ≤ Hq := by
      by_contra hc; push Not at hc
      have : floorN Hq = 0 := Nat.floor_of_nonpos hc.le
      omega
    have := (Nat.floor_eq_iff h0).1 h4
    have h1 := this.1; have h2 := this.2
    push_cast at h1 h2
    exact ⟨h1, by linarith⟩
  have hH4 : (4 : ℝ) ≤ H := by rw [← hHq]; exact_mod_cast hHq4.1
  have hH5 : H < 5 := by rw [← hHq]; exact_mod_cast hHq4.2
  have hfl : ⌊H⌋₊ = 4 := (Nat.floor_eq_iff (by linarith)).2 ⟨by exact_mod_cast hH4, by norm_num; linarith⟩
  have hleg4 : 4 ≤ ⌊H⌋₊ := hfl.ge
  have hu1 := S.one_le_u
  have huU := S.u_le_U
  -- the mass: `B U < w(u)`
  have hfU : ⌊U⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hm := S.mass
  rw [hfU] at hm
  simp only [range_one, sum_singleton, CharP.cast_eq_zero, sub_zero] at hm
  have hD4r : ((C.d 4 : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hD4; push_cast at this; exact this
  have hBr : B < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).2 hB2; push_cast at this; rw [← hBq]; exact this
  set Ua : ℝ := 1 / (1 - 2 * B) with hUa
  rcases le_total U Ua with hUa1 | hUa1
  · -- `w(u) ≤ F(u) ≤ D_4 (u-1) ≤ (U-1)/2 ≤ B U`
    have hc := S.capD 4 u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4) hu1
    have hpos : 0 < 1 - 2 * B := by linarith
    have : U * (1 - 2 * B) ≤ 1 := by
      rw [hUa, le_div_iff₀ hpos] at hUa1; linarith
    have hd0 : 0 ≤ ((C.d 4 : ℚ) : ℝ) := by exact_mod_cast (Cnn 4).2.1
    nlinarith [mul_le_mul_of_nonneg_right hD4r (show 0 ≤ u - 1 by linarith)]
  · simp only [endpointOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hep
    obtain ⟨hea, heb⟩ := hep
    by_cases hL : L = 7
    · simp only [hL, ite_true, decide_eq_true_eq] at hea heb
      have ea : ((max (1 / 4) (C.d 6 * (1 / (1 - 2 * Bq) - 1)) : ℚ) : ℝ) ≤ ((Bq * (1 / (1 - 2 * Bq)) : ℚ) : ℝ) := by
        exact_mod_cast hea
      have eb : ((max (1 / 4) (C.d 6 * (2 - 1)) : ℚ) : ℝ) ≤ ((Bq * 2 : ℚ) : ℝ) := by exact_mod_cast heb
      push_cast at ea eb
      rw [hBq, ← hUa] at ea; rw [hBq] at eb
      set D6 : ℝ := ((C.d 6 : ℚ) : ℝ)
      have hD6 : 0 ≤ D6 := Rat.cast_nonneg.2 (Cnn 6).2.1
      have hp := S.period 4 u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4)
      have i1 : (1 / 4 : ℝ) ≤ B * U := by
        have := affine_interp (α := -B) (β := 1 / 4) hUa1 hU2.le
          (by linarith [le_max_left (1 / 4 : ℝ) (D6 * (Ua - 1))]) (by linarith [le_max_left (1 / 4 : ℝ) (D6 * (2 - 1))])
        linarith
      have i2 : D6 * (U - 1) ≤ B * U := by
        have := affine_interp (α := D6 - B) (β := -D6) hUa1 hU2.le
          (by linarith [le_max_right (1 / 4 : ℝ) (D6 * (Ua - 1))]) (by linarith [le_max_right (1 / 4 : ℝ) (D6 * (2 - 1))])
        linarith
      have : wf u ≤ B * U := by
        refine le_trans hp (max_le (by linarith) ?_)
        refine le_trans (min_le_right _ _) ?_
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ u - 1)]
        nlinarith
      linarith
    · simp only [hL, ite_false, decide_eq_true_eq] at hea heb
      obtain ⟨ha1, ha2⟩ := hea
      obtain ⟨hb1, hb2⟩ := heb
      have ea1 := (Rat.cast_le (K := ℝ)).2 ha1
      have ea2 := (Rat.cast_le (K := ℝ)).2 ha2
      have eb1 := (Rat.cast_le (K := ℝ)).2 hb1
      have eb2 := (Rat.cast_le (K := ℝ)).2 hb2
      push_cast at ea1 ea2 eb1 eb2
      rw [hHq, hBq, ← hUa] at ea1 ea2
      rw [hHq] at eb1; rw [hHq, hBq] at eb2
      set D7 : ℝ := ((C.d 7 : ℚ) : ℝ)
      have hD7 : 0 ≤ D7 := Rat.cast_nonneg.2 (Cnn 7).2.1
      set r : ℝ := (H * U + 1) / 5 with hr
      have i0 : r ≤ U := by
        have := affine_interp (α := H / 5 - 1) (β := 1 / 5) hUa1 hU2.le (by linarith) (by linarith)
        rw [hr]; linarith
      have i1 : 1 / 5 + (U - r) / 2 ≤ B * U := by
        have := affine_interp (α := 1 / 2 - H / 10 - B) (β := 1 / 5 - 1 / 10) hUa1 hU2.le
          (by linarith [le_max_left (1 / 5 : ℝ) (D7 * ((H * Ua + 1) / 5 - 1))])
          (by linarith [le_max_left (1 / 5 : ℝ) (D7 * ((H * 2 + 1) / 5 - 1))])
        rw [hr]; linarith
      have i2 : D7 * (r - 1) + (U - r) / 2 ≤ B * U := by
        have := affine_interp (α := D7 * H / 5 + 1 / 2 - H / 10 - B) (β := D7 * (1 / 5 - 1) - 1 / 10) hUa1 hU2.le
          (by linarith [le_max_right (1 / 5 : ℝ) (D7 * ((H * Ua + 1) / 5 - 1))])
          (by linarith [le_max_right (1 / 5 : ℝ) (D7 * ((H * 2 + 1) / 5 - 1))])
        rw [hr]; linarith
      -- the shortened time `s' = u - (U - r)` carries five legal copies
      set s' : ℝ := u - (U - r) with hs'
      have hrel := S.relax 5 (by omega)
      have hleg5 : ((5 : ℕ) : ℝ) * s' ≤ h * u + 1 := by
        push_cast at hrel ⊢; rw [hs', hr]; linarith
      have hp := S.period 5 s' (by norm_num) (by norm_num) (by linarith) (Or.inr hleg5)
      have hsl := (S.slope 4 s' u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4) (by linarith)).1
      have hper : wf s' ≤ max (1 / 5) (D7 * (r - 1)) := by
        refine le_trans hp (max_le (le_max_left _ _) ?_)
        refine le_trans (min_le_right _ _) ?_
        rcases le_total r 1 with hr1 | hr1
        · rw [max_eq_left (by linarith : s' - 1 ≤ 0), mul_zero]
          exact le_trans (by norm_num) (le_max_left (1 / 5 : ℝ) _)
        · refine le_trans ?_ (le_max_right _ _)
          apply mul_le_mul_of_nonneg_left _ hD7
          exact max_le (by linarith) (by linarith)
      have hD4n : ((C.d 4 : ℚ) : ℝ) * (u - s') ≤ (U - r) / 2 := by
        have : u - s' = U - r := by rw [hs']; ring
        rw [this]; nlinarith [mul_le_mul_of_nonneg_right hD4r (show 0 ≤ U - r by linarith)]
      have : wf u ≤ B * U := by
        have hmx : max (1 / 5) (D7 * (r - 1)) + (U - r) / 2 ≤ B * U := by
          rcases le_total (1 / 5 : ℝ) (D7 * (r - 1)) with hh | hh
          · rw [max_eq_right hh]; exact i2
          · rw [max_eq_left hh]; exact i1
        linarith
      linarith

end Endpoint

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Tail
section
/-! # W8LOW: the tail `U ≥ K` of Proposition 8.158 (`tail`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- primitive of the step function `τ ↦ w ⌊τ⌋` (`τ ≥ 0`) -/
noncomputable def Gf (w : ℕ → ℝ) (τ : ℝ) : ℝ := ∑ j ∈ range ⌊τ⌋₊, w j + (τ - ⌊τ⌋₊) * w ⌊τ⌋₊

theorem Gf_nat (w : ℕ → ℝ) (j : ℕ) : Gf w j = ∑ s ∈ range j, w s := by
  simp [Gf]

theorem Gf_inc (w : ℕ → ℝ) (hnn : ∀ j, 0 ≤ w j) (hanti : ∀ i j, i ≤ j → w j ≤ w i)
    {τ1 τ2 : ℝ} (h0 : 0 ≤ τ1) (h12 : τ1 ≤ τ2) :
    Gf w τ2 - Gf w τ1 ≤ (τ2 - τ1) * w ⌊τ1⌋₊ ∧ Gf w τ1 ≤ Gf w τ2 := by
  have hab : ⌊τ1⌋₊ ≤ ⌊τ2⌋₊ := Nat.floor_le_floor h12
  have ha1 : (⌊τ1⌋₊ : ℝ) ≤ τ1 := Nat.floor_le h0
  have ha2 : τ1 < ⌊τ1⌋₊ + 1 := Nat.lt_floor_add_one τ1
  have hb1 : (⌊τ2⌋₊ : ℝ) ≤ τ2 := Nat.floor_le (by linarith)
  unfold Gf
  generalize ⌊τ1⌋₊ = a at hab ha1 ha2 ⊢
  generalize ⌊τ2⌋₊ = b at hab hb1 ⊢
  have hwa := hnn a
  rcases Nat.eq_or_lt_of_le hab with he | hlt
  · subst he
    constructor
    · nlinarith
    · nlinarith
  · have hs : ∑ j ∈ range b, w j = ∑ j ∈ range a, w j + w a + ∑ j ∈ Ico (a + 1) b, w j := by
      rw [← sum_range_add_sum_Ico _ hlt.le, sum_eq_sum_Ico_succ_bot hlt]; ring
    have hI : ∑ j ∈ Ico (a + 1) b, w j ≤ ∑ j ∈ Ico (a + 1) b, w a :=
      sum_le_sum fun j hj => hanti a j (by simp only [mem_Ico] at hj; omega)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)] at hI
    push_cast at hI
    have hI0 : 0 ≤ ∑ j ∈ Ico (a + 1) b, w j := sum_nonneg fun j _ => hnn j
    have hwb : w b ≤ w a := hanti a b hab
    have hb0 := hnn b
    have hbnat : ((a : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hlt
    rw [hs]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hwb (show 0 ≤ τ2 - b by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ τ2 - b by linarith) hb0]

theorem floorN_cast (x : ℚ) : ⌊(x : ℝ)⌋₊ = floorN x := by
  unfold floorN
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- `U·(a/K) ≤ a` for `a ≤ 0`, `0 < K ≤ U` -/
theorem scale_K {U K a : ℝ} (hK : 0 < K) (hKU : K ≤ U) (ha : a ≤ 0) : U * (a / K) ≤ a := by
  have h1 : 1 ≤ U / K := (one_le_div hK).2 hKU
  have : U * (a / K) = a * (U / K) := by ring
  rw [this]; nlinarith

/-- the support bound of the tail is below the true one -/
theorem tail_rank (M : ℕ) {t y Br Yr vr U : ℝ} (hv : 0 < vr) (hU : 0 < U) (ht : t ≤ U * vr)
    (hy : y = U * (Br - Yr)) (ht1 : 0 < y → 1 < t) :
    max 0 (2 * (Br - Yr) / vr - 1 / M) ≤ rankR M t y := by
  rcases le_or_gt (Br - Yr) 0 with h | h
  · have h1 : 2 * (Br - Yr) / vr ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le
    have h2 : (0 : ℝ) ≤ 1 / M := by positivity
    rw [max_eq_left (by linarith)]; exact rankR_nonneg M t y
  · have hy0 : 0 < y := by rw [hy]; positivity
    have ht1' := ht1 hy0
    unfold rankR
    rw [if_neg (by linarith)]
    apply max_le_max le_rfl
    refine le_trans ?_ (le_max_left _ _)
    have h1 : 2 * (Br - Yr) / vr ≤ 2 * y / t := by
      rw [div_le_div_iff₀ hv (by linarith), hy]
      nlinarith [mul_le_mul_of_nonneg_left ht (le_of_lt (mul_pos two_pos h))]
    have h2 : max 0 (1 - 2 / t) / M ≤ 1 / M := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      apply max_le (by norm_num)
      have : 0 < 2 / t := by positivity
      linarith
    linarith

/-- invariant after `i` segments of the tail loop (`w_j = wf(u-j)`, segment `s` has first index `⌊U s/N⌋`) -/
def TInv (M : ℕ) (u U : ℝ) (wf Fs : ℝ → ℝ) (N i : ℕ) (st : TSt) : Prop :=
  (st.done = true → False) ∧ (st.done = false →
    st.W.length = i ∧ st.RR.length = i ∧
    (∀ s < i, wf (u - ⌊U * ((s : ℝ) / N)⌋₊) ≤ (st.W.getD s 0 : ℝ)) ∧
    (∀ s < i, ∃ y : ℝ, y ≤ Fs (u - ⌊U * ((s : ℝ) / N)⌋₊) ∧
      ((st.RR.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - ⌊U * ((s : ℝ) / N)⌋₊) y) ∧
    Gf (fun j : ℕ => wf (u - j)) (U * ((i : ℝ) / N)) ≤ U * st.Y ∧
    st.Y = ∑ s ∈ range i, st.W.getD s 0 / N)

section Tail

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

theorem w_anti (S : Sys C M L H B u h U wf Fs) : ∀ i j : ℕ, i ≤ j → wf (u - j) ≤ wf (u - i) := by
  intro i j hij
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact S.mono _ _ (by linarith) (by linarith)

/-- the mass in primitive form -/
theorem Gf_mass (S : Sys C M L H B u h U wf Fs) : B * U < Gf (fun j : ℕ => wf (u - j)) U := by
  have hz : wf (u - ⌊U⌋₊) = 0 := by
    apply (S.zero _ _).1
    have := Nat.lt_floor_add_one U
    linarith [S.u_le_U]
  unfold Gf
  simp only []
  rw [hz, mul_zero, add_zero]
  exact S.mass

theorem Gf_score (S : Sys C M L H B u h U wf Fs) (j : ℕ) :
    Gf (fun j : ℕ => wf (u - j)) U - Gf (fun j : ℕ => wf (u - j)) j ≤ Fs (u - j) := by
  have hz : wf (u - ⌊U⌋₊) = 0 := by
    apply (S.zero _ _).1
    have := Nat.lt_floor_add_one U
    linarith [S.u_le_U]
  rw [Gf_nat]
  unfold Gf
  simp only []
  rw [hz, mul_zero, add_zero]
  exact score_lb S _ j

theorem tail_step_inv (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {K N : ℕ} (hK1 : 1 ≤ K) (hKU : (K : ℝ) ≤ U) (hN : 0 < N)
    (i : ℕ) (hi : i < N) (st : TSt) (hI : TInv M u U wf Fs N i st) :
    TInv M u U wf Fs N (i + 1) (tailStep C M Hq Bq N K st i) := by
  obtain ⟨hdone, hrest⟩ := hI
  cases hst : st.done
  swap
  · exact absurd hst hdone
  obtain ⟨hWl, hRl, hW, hR, hG, hY⟩ := hrest hst
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hUpos : 0 < U := lt_of_lt_of_le hKpos hKU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hθ1 : (i : ℝ) / N < 1 := by rw [div_lt_one hNpos]; exact_mod_cast hi
  set θ : ℝ := (i : ℝ) / N with hθ
  set jj : ℕ := ⌊U * θ⌋₊ with hjj
  have hjj1 : (jj : ℝ) ≤ U * θ := Nat.floor_le (by positivity)
  have hjj2 : U * θ < jj + 1 := Nat.lt_floor_add_one _
  have hfl : ⌊H⌋₊ = floorN Hq := by rw [← hHq]; exact floorN_cast Hq
  have hh03 : 3 ≤ floorN Hq := by rw [← hfl]; exact Nat.le_floor (by exact_mod_cast hH3)
  -- the score lower bound `y = U (B - Y) ≤ Fs(t)`
  set y : ℝ := U * (B - st.Y) with hy
  have hyF : y ≤ Fs (u - jj) := by
    have h1 := Gf_score S jj
    have h2 := (Gf_inc (fun j : ℕ => wf (u - j)) (fun j => S.wf_nn _) (w_anti S) (Nat.cast_nonneg jj) hjj1).2
    have h3 := Gf_mass S
    rw [hy]; nlinarith
  unfold tailStep
  simp only [hst, Bool.false_eq_true, ite_false]
  generalize hvd : (1 - (i : ℚ) / N + 1 / (K : ℚ)) = v
  have hvr : (v : ℝ) = 1 - θ + 1 / K := by rw [← hvd, hθ]; push_cast; ring
  have hv0 : (0 : ℝ) < v := by
    rw [hvr]; have : (0 : ℝ) < 1 / K := by positivity
    linarith
  have ht : u - (jj : ℝ) ≤ U * v := by
    rw [hvr]
    have : U * (1 / K) ≥ 1 := by rw [mul_one_div, ge_iff_le, one_le_div hKpos]; exact hKU
    nlinarith [S.u_le_U]
  have hRt : ((max 0 (2 * (Bq - st.Y) / v - 1 / (M : ℚ)) : ℚ) : ℝ) ≤ rankR M (u - jj) y := by
    push_cast
    rw [hBq]
    refine tail_rank M hv0 hUpos ht hy (fun hy0 => ?_)
    by_contra hc
    push Not at hc
    have := (S.zero _ hc).2
    linarith
  generalize hRd : max 0 (2 * (Bq - st.Y) / v - 1 / (M : ℚ)) = R at hRt ⊢
  by_cases hR1 : 1 < R
  · rw [if_pos hR1]
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have h1 := S.rank_le _ _ (by have : (0 : ℝ) ≤ jj := Nat.cast_nonneg jj; linarith) hyF
    have h2 : (1 : ℝ) < R := by exact_mod_cast hR1
    linarith
  rw [if_neg hR1]
  generalize hkd : min 60 (max (floorN Hq) (floorN ((Hq + 1 / (K : ℚ)) / v))) = k
  have hk3 : 3 ≤ k := by rw [← hkd]; omega
  have hk60 : k ≤ 60 := by rw [← hkd]; omega
  -- legality of `k` copies at the true time
  have hleg : k ≤ ⌊H⌋₊ ∨ (k : ℝ) * (u - jj) ≤ h * u + 1 := by
    by_cases hkH : k ≤ ⌊H⌋₊
    · exact Or.inl hkH
    · have hkk : k ≤ floorN ((Hq + 1 / (K : ℚ)) / v) := by rw [← hkd] at hkH ⊢; omega
      have hk0 : k ≠ 0 := by omega
      have hkq : (k : ℚ) ≤ (Hq + 1 / (K : ℚ)) / v := (Nat.le_floor_iff' hk0).1 hkk
      have hkr : (k : ℝ) * v ≤ H + 1 / K := by
        have := (Rat.cast_le (K := ℝ)).2 hkq
        push_cast at this
        rw [le_div_iff₀ hv0, hHq] at this; linarith
      have hL := legal_transfer S le_rfl k (k * jj) (by
        rw [hvr] at hkr
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have e1 : (k : ℝ) * (1 - θ) - H ≤ (1 - k) / K := by
          have : (k : ℝ) * (1 - θ + 1 / K) = k * (1 - θ) + k / K := by ring
          have : (1 - (k : ℝ)) / K = 1 / K - k / K := by ring
          linarith
        have e2 := mul_le_mul_of_nonneg_left e1 hUpos.le
        have e3 := scale_K hKpos hKU (show 1 - (k : ℝ) ≤ 0 by linarith)
        have e4 : (k : ℝ) * (U * θ - 1) ≤ k * jj := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith)
      rcases hL with h1 | h1
      · exact Or.inl h1
      · right; linarith
  have hcap : wf (u - jj) ≤ ((if R ≤ C.p k then C.p k else C.f k : ℚ) : ℝ) := by
    split_ifs with hRP
    · exact S.capP k _ (by omega) hk60 (by have : (0 : ℝ) ≤ jj := Nat.cast_nonneg jj; linarith) hleg
    · apply S.rank_P0 k _ y (by omega) hk60 (by have : (0 : ℝ) ≤ jj := Nat.cast_nonneg jj; linarith) hleg hyF
      have : (C.p k : ℚ) < R := lt_of_not_ge hRP
      have : ((C.p k : ℚ) : ℝ) < R := by exact_mod_cast this
      linarith
  generalize hcd : (if R ≤ C.p k then C.p k else C.f k) = cap at hcap ⊢
  refine ⟨fun h => by simp at h, fun _ => ⟨by simp [hWl], by simp [hRl], ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    rw [getD_snoc, hWl]
    rcases Nat.lt_or_ge s i with h1 | h1
    · rw [if_pos h1]; exact hW s h1
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact hcap
  · intro s hs
    rw [getD_snoc, hRl]
    rcases Nat.lt_or_ge s i with h1 | h1
    · rw [if_pos h1]; exact hR s h1
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact ⟨y, hyF, hRt⟩
  · have hle : U * θ ≤ U * (((i + 1 : ℕ) : ℝ) / N) := by
      apply mul_le_mul_of_nonneg_left _ hUpos.le
      rw [hθ]; apply div_le_div_of_nonneg_right _ hNpos.le; push_cast; linarith
    have hinc := (Gf_inc (fun j : ℕ => wf (u - j)) (fun j => S.wf_nn _) (w_anti S)
      (by positivity) hle).1
    have hdiff : U * (((i + 1 : ℕ) : ℝ) / N) - U * θ = U / N := by
      rw [hθ]; push_cast; field_simp; ring
    rw [hdiff] at hinc
    have hUN : (0 : ℝ) ≤ U / N := by positivity
    have := mul_le_mul_of_nonneg_left hcap hUN
    rw [← hjj] at hinc
    show Gf _ (U * (((i + 1 : ℕ) : ℝ) / N)) ≤ U * ((st.Y + cap / N : ℚ) : ℝ)
    rw [Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
    have e : U * ((st.Y : ℝ) + (cap : ℝ) / N) = U * st.Y + U / N * cap := by ring
    rw [e]
    linarith
  · show st.Y + cap / N = ∑ s ∈ range (i + 1), (st.W ++ [cap]).getD s 0 / N
    rw [sum_range_succ, hY, getD_snoc, hWl, if_neg (lt_irrefl i), if_pos rfl]
    congr 1
    apply sum_congr rfl
    intro s hs
    rw [getD_snoc, hWl, if_pos (mem_range.1 hs)]

theorem tailZ_cast (L : List ℕ) (J : ℕ → ℕ) (Wq Cq : ℕ → ℚ) (N : ℕ) (hN : 0 < N) (z : ℚ) :
    ((L.foldl (fun z i => z - max 0 (Wq i + Wq (J i) - Cq i) / (if i = J i then 2 else 1) / N) z : ℚ) : ℝ) * N
      = L.foldl (fun z i => z - max 0 ((Wq i : ℝ) + Wq (J i) - Cq i) / (if i = J i then 2 else 1)) ((z : ℝ) * N) := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  induction L generalizing z with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    split_ifs <;> push_cast <;> field_simp

/-- the block pairs of the tail bound the primitive -/
theorem tail_block (S : Sys C M L H B u h U wf Fs) (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    {K N : ℕ} (hK1 : 1 ≤ K) (hKU : (K : ℝ) ≤ U) (hN : 0 < N) (st : TSt) (hWl : st.W.length = N)
    (hW : ∀ s < N, wf (u - ⌊U * ((s : ℝ) / N)⌋₊) ≤ (st.W.getD s 0 : ℝ))
    (hR : ∀ s < N, ∃ y : ℝ, y ≤ Fs (u - ⌊U * ((s : ℝ) / N)⌋₊) ∧
      ((st.RR.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - ⌊U * ((s : ℝ) / N)⌋₊) y)
    (hY : st.Y = ∑ s ∈ range N, st.W.getD s 0 / N) (m : ℕ) (hm : m ∈ mRange L) :
    Gf (fun j : ℕ => wf (u - j)) U * N ≤ U * ((tailZ C M Hq L N K st m : ℚ) : ℝ) * N := by
  obtain ⟨hm2, hm6⟩ := mem_mRange hm
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hUpos : 0 < U := lt_of_lt_of_le hKpos hKU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set G := Gf (fun j : ℕ => wf (u - j)) with hGdef
  set jj : ℕ → ℕ := fun s => ⌊U * ((s : ℝ) / N)⌋₊ with hjj
  set r : ℤ := ceilQ ((2 - (Hq + 1 / (K : ℚ)) / m + 2 / (K : ℚ)) * N) with hr
  have hrge : (2 - (Hq + 1 / (K : ℚ)) / m + 2 / (K : ℚ)) * N ≤ (r : ℚ) := Int.le_ceil _
  set J : ℕ → ℕ := fun i => (r - i).toNat with hJ
  set C0 : ℚ := C.bnd M L m m / m with hC0
  set Cq : ℕ → ℚ := fun i => if st.RR.getD i 0 + st.RR.getD (J i) 0 > C0 then 1 / (m : ℚ) else C0 with hCq
  have hZ : tailZ C M Hq L N K st m =
      (pairIdx N r).foldl (fun z i => z - max 0 (st.W.getD i 0 + st.W.getD (J i) 0 - Cq i) /
        (if i = J i then 2 else 1) / N) st.Y := rfl
  -- segment averages
  set ws : ℕ → ℝ := fun s => (N / U) * (G (U * (((s + 1 : ℕ) : ℝ) / N)) - G (U * ((s : ℝ) / N))) with hws
  have hws_le : ∀ s, ws s ≤ wf (u - jj s) := by
    intro s
    have hle : U * ((s : ℝ) / N) ≤ U * (((s + 1 : ℕ) : ℝ) / N) := by
      apply mul_le_mul_of_nonneg_left _ hUpos.le
      apply div_le_div_of_nonneg_right _ hNpos.le; push_cast; linarith
    have hinc := (Gf_inc (fun j : ℕ => wf (u - j)) (fun j => S.wf_nn _) (w_anti S) (by positivity) hle).1
    have hdiff : U * (((s + 1 : ℕ) : ℝ) / N) - U * ((s : ℝ) / N) = U / N := by
      push_cast; field_simp; ring
    rw [hdiff] at hinc
    have hNU : (0 : ℝ) ≤ N / U := by positivity
    have := mul_le_mul_of_nonneg_left hinc hNU
    have e : (N : ℝ) / U * (U / N * wf (u - ⌊U * ((s : ℝ) / N)⌋₊)) = wf (u - ⌊U * ((s : ℝ) / N)⌋₊) := by
      field_simp
    simp only [hws, hjj]
    linarith
  have hsum : ∑ s ∈ range N, ws s = (N / U) * G U := by
    simp only [hws]
    rw [← mul_sum]
    congr 1
    rw [sum_range_sub (fun s : ℕ => G (U * ((s : ℝ) / N)))]
    have e1 : U * ((N : ℝ) / N) = U := by field_simp
    have e0 : U * (((0 : ℕ) : ℝ) / N) = 0 := by simp
    rw [e1, e0, hGdef, show ((0 : ℝ)) = ((0 : ℕ) : ℝ) by simp, Gf_nat]
    simp
  -- pair indices
  have hJn : ∀ i ∈ pairIdx N r, i ≤ J i ∧ J i < N ∧ ((J i : ℕ) : ℤ) = r - i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_pairIdx hi
    have e : ((J i : ℕ) : ℤ) = r - i := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_, e⟩ <;> omega
  have hpairw : ∀ i ∈ pairIdx N r, wf (u - jj i) + wf (u - jj (J i)) ≤ ((Cq i : ℚ) : ℝ) := by
    intro i hi
    obtain ⟨hiJ, hJlt, e⟩ := hJn i hi
    have hilt : i < N := by omega
    have hsumq : ((i : ℕ) : ℚ) + ((J i : ℕ) : ℚ) = (r : ℚ) := by
      exact_mod_cast (by omega : (i : ℤ) + (J i : ℤ) = r)
    have hsumr : ((i : ℕ) : ℝ) + ((J i : ℕ) : ℝ) = ((r : ℚ) : ℝ) := by exact_mod_cast hsumq
    have hrr : ((2 - (Hq + 1 / (K : ℚ)) / m + 2 / (K : ℚ)) * N : ℚ) ≤ (r : ℚ) := hrge
    have hrr' : (2 - (H + 1 / K) / m + 2 / K) * (N : ℝ) ≤ ((r : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hrr
      push_cast at this; rw [hHq] at this; exact this
    -- floors
    have hj1 : U * ((i : ℝ) / N) < jj i + 1 := Nat.lt_floor_add_one _
    have hj2 : U * (((J i : ℕ) : ℝ) / N) < jj (J i) + 1 := Nat.lt_floor_add_one _
    have hΘ : (2 - (H + 1 / K) / m + 2 / K) ≤ ((i : ℝ) + (J i : ℝ)) / N := by
      rw [le_div_iff₀ hNpos, hsumr]; exact hrr'
    have hleg' : ((2 * m : ℕ) : ℝ) * U - (m * ((jj i : ℝ) + (jj (J i) : ℝ))) ≤ H * U + 1 := by
      -- `2m - H - m Θ ≤ (1 - 2m)/K`
      have e1 : (2 * (m : ℝ)) - H - m * (((i : ℝ) + (J i : ℝ)) / N) ≤ (1 - 2 * m) / K := by
        have := mul_le_mul_of_nonneg_left hΘ hm0.le
        have e2 : (m : ℝ) * (2 - (H + 1 / K) / m + 2 / K) = 2 * m - H - 1 / K + 2 * m / K := by
          field_simp; ring
        have e3 : (1 - 2 * (m : ℝ)) / K = 1 / K - 2 * m / K := by ring
        rw [e2] at this
        linarith
      have e4 := mul_le_mul_of_nonneg_left e1 hUpos.le
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have e5 := scale_K hKpos hKU (show 1 - 2 * (m : ℝ) ≤ 0 by linarith)
      have f1 : (m : ℝ) * (U * ((i : ℝ) / N) - 1) ≤ m * (jj i) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
      have f2 : (m : ℝ) * (U * (((J i : ℕ) : ℝ) / N) - 1) ≤ m * (jj (J i)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0.le
      have e6 : U * (2 * (m : ℝ) - H - m * (((i : ℝ) + (J i : ℝ)) / N)) =
          2 * m * U - H * U - (m * (U * ((i : ℝ) / N)) + m * (U * (((J i : ℕ) : ℝ) / N))) := by ring
      push_cast
      linarith
    have hjjU : ∀ s, s < N → ((jj s : ℕ) : ℝ) ≤ U := by
      intro s hs
      have h1 : ((jj s : ℕ) : ℝ) ≤ U * ((s : ℝ) / N) := Nat.floor_le (by positivity)
      have h2 : (s : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hs.le
      nlinarith
    have hj0 : (0 : ℝ) ≤ (jj i : ℕ) := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ (jj (J i) : ℕ) := Nat.cast_nonneg _
    have hL := legal_pair_clip S le_rfl m m hj0 hJ0 (hjjU i hilt) (hjjU (J i) hJlt)
      (by push_cast at hleg'; linarith)
    have hiu : u - (jj i : ℕ) ≤ u := by linarith
    have hJu : u - (jj (J i) : ℕ) ≤ u := by linarith
    have hP := S.pairC m m _ _ (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL
    have hC0r : ((C0 : ℚ) : ℝ) = (C.bnd M L m m : ℝ) / m := by rw [hC0]; push_cast; rfl
    simp only [hCq]
    split_ifs with hgt
    · obtain ⟨yi, hyi, hRi⟩ := hR i hilt
      obtain ⟨yj, hyj, hRj⟩ := hR (J i) hJlt
      have h1 := S.pair1 m m _ _ yi yj (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL hyi hyj (by
        have h2 : ((C0 : ℚ) : ℝ) < ((st.RR.getD i 0 + st.RR.getD (J i) 0 : ℚ) : ℝ) := by exact_mod_cast hgt
        rw [hC0r] at h2; push_cast at h2
        rw [div_lt_iff₀ hm0] at h2
        nlinarith)
      push_cast
      rw [le_div_iff₀ hm0]; linarith
    · rw [hC0r, le_div_iff₀ hm0]; linarith
  have hWv : ∀ s < N, ws s ≤ ((st.W.getD s 0 : ℚ) : ℝ) := fun s hs => le_trans (hws_le s) (hW s hs)
  have hst := block_sound N J ws (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (fun i => ((Cq i : ℚ) : ℝ))
    (pairIdx N r) (pairIdx_sorted N r) (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩)
    (fun i hi i' hi' hlt => by
      have := (hJn i hi).2.2; have := (hJn i' hi').2.2; omega)
    hWv
    (fun i hi => ⟨fun _ => le_trans (add_le_add (hws_le i) (hws_le (J i))) (hpairw i hi), fun he => by
      have h1 := hpairw i hi
      have h2 := hws_le i
      rw [← he] at h1; linarith⟩)
    ((st.Y : ℝ) * N) (by
      have := block_start N J ws (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (pairIdx N r)
        (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩) hWv
      have e : (st.Y : ℝ) * N = ∑ s ∈ range N, ((st.W.getD s 0 : ℚ) : ℝ) := by
        rw [hY]; push_cast; rw [sum_mul]; apply sum_congr rfl; intro s _; field_simp
      rw [e]; exact this)
  rw [hZ, mul_assoc, tailZ_cast _ _ _ _ N hN]
  calc G U * N = U * (N / U * G U) := by field_simp
    _ = U * ∑ s ∈ range N, ws s := by rw [hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hst hUpos.le

/-- **tail is sound**: an accepted tail check admits no window system with `U ≥ K`. -/
theorem tail_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {K N : ℕ} (hK1 : 1 ≤ K) (hKU : (K : ℝ) ≤ U) (hN : 0 < N)
    (ht : tail C M Hq Bq L N K = true) : False := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hUpos : 0 < U := lt_of_lt_of_le hKpos hKU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hInv := foldl_range_inv (tailStep C M Hq Bq N K) (TInv M u U wf Fs N) ⟨[], [], 0, false⟩ N
    ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, fun s hs => by omega, fun s hs => by omega, by
      show Gf _ (U * (((0 : ℕ) : ℝ) / N)) ≤ U * ((0 : ℚ) : ℝ)
      rw [Nat.cast_zero, zero_div, mul_zero, show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, Gf_nat]; simp,
      by simp⟩⟩
    (fun i st hi h => tail_step_inv S Hq Bq hHq hBq hH3 Cnn hK1 hKU hN i hi st h)
  unfold tail at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
  generalize (List.range N).foldl (tailStep C M Hq Bq N K) ⟨[], [], 0, false⟩ = st at hInv ht
  obtain ⟨hd, hrest⟩ := hInv
  cases hst : st.done
  swap
  · exact hd hst
  obtain ⟨hWl, -, hW, hR, hG, hY⟩ := hrest hst
  rw [hst] at ht
  have hmass := Gf_mass S
  have eN : U * ((N : ℝ) / N) = U := by field_simp
  rw [eN] at hG
  rcases ht with (ht | ht) | ⟨m, hm, ht⟩
  · simp at ht
  · have : (st.Y : ℝ) ≤ Bq := by exact_mod_cast ht
    rw [hBq] at this
    nlinarith
  · have h1 := tail_block S Hq hHq hK1 hKU hN st hWl hW hR hY m hm
    have h2 : ((tailZ C M Hq L N K st m : ℚ) : ℝ) ≤ Bq := by exact_mod_cast ht
    rw [hBq] at h2
    have h3 : U * ((tailZ C M Hq L N K st m : ℚ) : ℝ) ≤ U * B := mul_le_mul_of_nonneg_left h2 hUpos.le
    have h4 : Gf (fun j : ℕ => wf (u - j)) U ≤ U * B := by
      have := mul_le_mul_of_nonneg_right h3 hNpos.le
      have h5 := le_trans h1 this
      exact le_of_mul_le_mul_right h5 hNpos
    linarith

end Tail

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Row
section
/-! # W8LOW: soundness of one parameter row of `p8final` (all `U ≥ first`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- a row together with the computed side conditions used by the soundness proof -/
def rowOK (M : ℕ) (H B : ℚ) (L first deep : ℕ) : Bool :=
  go M H B L first deep && decide (3 ≤ H) && decide (0 ≤ B) && decide (B < 1 / 2) &&
    decide (first < rowK H) &&
    match mkCoef M L (floorN H) with
    | some C => coefNN C && decide (C.d 4 ≤ 1 / 2)
    | none => false

theorem row_sound {M L : ℕ} {Hq Bq : ℚ} {first deep : ℕ} (hrow : rowOK M Hq Bq L first deep = true)
    {C : Coef} (hC : mkCoef M L (floorN Hq) = some C)
    {u h U : ℝ} {wf Fs : ℝ → ℝ} (S : Sys C M L (Hq : ℝ) (Bq : ℝ) u h U wf Fs) (hfirst : (first : ℝ) ≤ U) :
    False := by
  simp only [rowOK, hC, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨hgo, hH3⟩, hB0⟩, hB2⟩, hfK⟩, hnn, hD4⟩ := hrow
  have Cnn := coefNN_sound hnn
  have hH3r : (3 : ℝ) ≤ Hq := by exact_mod_cast hH3
  have hB0r : (0 : ℝ) ≤ Bq := by exact_mod_cast hB0
  by_cases hK : U ≤ rowK Hq
  · by_cases hend : U < 2 ∧ floorN Hq = 4
    · -- the endpoint segment is inside the row's range only for `first = 1`
      have hf1 : first ≤ 1 := by
        have : (first : ℝ) < 2 := lt_of_le_of_lt hfirst hend.1
        have : first < 2 := by exact_mod_cast this
        omega
      have hgo' := hgo
      unfold go at hgo'
      rw [hC] at hgo'
      simp only [Bool.and_eq_true, List.all_eq_true] at hgo'
      have hmem : 1 ∈ List.range' first (rowK Hq - first) := by
        rw [List.mem_range'_1]
        have : first < rowK Hq := hfK
        unfold rowK at this ⊢
        constructor
        · by_contra hc
          have : first = 0 := by omega
          subst this
          have h1 : (1 : ℝ) ≤ U := le_trans S.one_le_u S.u_le_U
          omega
        · omega
      have := hgo'.2 1 hmem
      rw [if_pos ⟨rfl, hend.2⟩] at this
      exact endpoint_sound S Hq Bq rfl rfl hB0r hB2 hend.2 hD4 Cnn hend.1 this
    · exact go_mid_sound Hq Bq first deep hgo hC hnn S rfl rfl hH3r hB0r hfirst hK hfK hend
  · push Not at hK
    have hgo' := hgo
    unfold go at hgo'
    rw [hC] at hgo'
    simp only [Bool.and_eq_true] at hgo'
    have hK1 : 1 ≤ rowK Hq := by unfold rowK; omega
    exact tail_sound S Hq Bq rfl rfl hH3r Cnn (K := rowK Hq) (N := tailN Hq) hK1 hK.le (Nat.succ_pos _) hgo'.1

end Shortcut.W8LOW.P8
end

-- Shortcut.W8LOW.P8.Parts
section
/-! Check the common tail once and partition the exact finite window. -/
namespace Shortcut.W8LOW.P8
def capOK (M : ℕ) (H B : ℚ) (L first : ℕ) : Bool :=
  match mkCoef M L (floorN H) with
  | none => false
  | some C => tail C M H B L (tailN H) (rowK H) &&
    decide (3 ≤ H) && decide (0 ≤ B) && decide (B < 1 / 2) &&
    decide (first < rowK H) && (coefNN C && decide (C.d 4 ≤ 1 / 2))

def partOK (M : ℕ) (H B : ℚ) (L : ℕ) (ns : List ℕ) : Bool :=
  match mkCoef M L (floorN H) with
  | none => false
  | some C => ns.all fun n =>
    if n = 1 ∧ floorN H = 4 then endpointOK C H B L
    else planned C M H B L n 7

theorem joinParts {M : ℕ} {H B : ℚ} {L : ℕ} {as bs : List ℕ}
    (ha : partOK M H B L as = true) (hb : partOK M H B L bs = true) :
    partOK M H B L (as ++ bs) = true := by
  unfold partOK at *
  cases h : mkCoef M L (floorN H) <;> simp only [h, List.all_append, Bool.and_eq_true, Bool.false_eq_true] at ha hb ⊢
  · exact ⟨ha,hb⟩

theorem assemble {M : ℕ} {H B : ℚ} {L first : ℕ} {ns : List ℕ}
    (ha : capOK M H B L first = true) (hb : partOK M H B L ns = true)
    (he : ns = List.range' first (rowK H - first)) :
    rowOK M H B L first 7 = true := by
  subst ns
  unfold capOK at ha
  unfold partOK at hb
  unfold rowOK go
  cases h : mkCoef M L (floorN H) <;> simp only [h, Bool.and_eq_true, Bool.false_eq_true] at ha hb ⊢
  · exact ⟨⟨⟨⟨⟨⟨ha.1.1.1.1.1, hb⟩,ha.1.1.1.1.2⟩,ha.1.1.1.2⟩,ha.1.1.2⟩,ha.1.2⟩,ha.2⟩

end Shortcut.W8LOW.P8
end
