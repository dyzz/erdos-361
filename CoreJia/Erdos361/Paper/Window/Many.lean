module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5: the six remaining corners, many windows

(Z2) with `u = a`, `p = ⌊L/D⌋` and reflection bound `G D` by `G s - G (p a)`, `s = L - p D`.
This difference is at most `max 0 (s - p a)`, and at most the bound of a low corner right of `s`.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- (Z2) at `u = a`, reflected; the coefficient is taken at some `K ≤ N`. -/
private theorem many_core (hw : Win L a G T) (hZ : Z2 L a G) {N p K : ℕ} {D s : ℝ}
    (hK : 2 ≤ K) (hKN : K ≤ N) (hp : 0 < p) (hs : p * D + s = L) (hs0 : 0 ≤ s)
    (h1 : N * a ≤ D) (h2 : D ≤ (N + 1) * a) :
    p * (p - (p - 1) / K) * G D ≤ p * D - L / 2 + G s - G (p * a) := by
  have h := hZ N p D a (hK.trans hKN) hp h1 h2 (by linarith) le_rfl (by linarith)
  have hr := hw.refl s
  rw [show L - s = p * D by linarith] at hr
  rw [hw.low le_rfl, mul_zero, add_zero] at h
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hc : ((p : ℝ) - 1) / N ≤ (p - 1) / K :=
    div_le_div_of_nonneg_left (by linarith) hK0 (by exact_mod_cast hKN)
  have : (p : ℝ) * (p - (p - 1) / K) * G D ≤ p * (p - (p - 1) / N) * G D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (hw.nonneg D)
  linarith

/-- The low corner bound at `s`. -/
private theorem many_low (hw : Win L a G T) (hl : LowCorners L G) (n : ℕ) (hn : 7 ≤ n) {s q : ℝ}
    (hs : s ≤ L * (n / ((n - 1) * (n - 2)))) (hq : L * (1 / ((n - 1) * (n - 2))) ≤ q) : G s ≤ q :=
  (hw.mono hs).trans ((hl n hn).trans hq)

/-- `N = K`: the left end of the range of `a`. -/
private theorem many_left {N : ℕ} {D : ℝ} (K : ℕ) (hN : N = K) (h2 : D ≤ (N + 1) * a) :
    D ≤ (K + 1) * a := by rwa [hN] at h2

theorem many1 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 3 ≤ N → Row 280 79 70 14 N := by
  intro N hN a G T hw hl _ h1 h2
  rcases hN.eq_or_lt with h | h
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 3) (s := 43) (by norm_num) hN (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have l := many_left 3 h.symm h2
    push_cast at c l
    have m := hw.mono (by linarith : (43 : ℝ) ≤ 3 * a)
    norm_num at c
    linarith
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 3) (s := 43) (by norm_num) h (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have m := many_low hw hl 8 (by norm_num) (s := 43) (q := 20 / 3) (by norm_num) (by norm_num)
    have := hw.nonneg ((3 : ℕ) * a)
    norm_num at c this
    linarith

theorem many2 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 4 ≤ N → Row 3080 921 880 165 N := by
  intro N hN a G T hw hl _ h1 h2
  rcases hN.eq_or_lt with h | h
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 3) (s := 317) (by norm_num) hN (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have l := many_left 4 h.symm h2
    push_cast at c l
    have m := hw.mono (by linarith : (317 : ℝ) ≤ 3 * a)
    norm_num at c
    linarith
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 3) (s := 317) (by norm_num) h (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have m := many_low hw hl 12 (by norm_num) (s := 317) (q := 28) (by norm_num) (by norm_num)
    have := hw.nonneg ((3 : ℕ) * a)
    norm_num at c this
    linarith

theorem many3 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 5 ≤ N → Row 220 67 66 12 N := by
  intro N hN a G T hw hl _ h1 h2
  have c := many_core hw (hZ _ _ _ _ hw) (p := 3) (s := 19) (by norm_num) hN (by norm_num)
    (by norm_num) (by norm_num) h1 h2
  have m := many_low hw hl 13 (by norm_num) (s := 19) (q := 5 / 3) (by norm_num) (by norm_num)
  have := hw.nonneg ((3 : ℕ) * a)
  norm_num at c this
  linarith

theorem many4 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 4 ≤ N → Row 60 23 20 5 N := by
  intro N hN a G T hw hl _ h1 h2
  rcases hN.eq_or_lt with h | h
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 2) (s := 14) (by norm_num) hN (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have l := many_left 4 h.symm h2
    have l' : (4 : ℕ) * a ≤ 23 := by rw [h]; exact h1
    push_cast at c l l'
    -- `4 W(14) ≤ a`
    have z := hw.Z1 [14, 14, 14, 14] (by norm_num)
    rw [max_eq_left (by norm_num; linarith)] at z
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z
    norm_num at c
    rcases le_total (14 - a) (2 * a) with hc | hc
    · have m := hw.mono hc
      linarith
    · have m := hw.lip hc
      linarith
  · have c := many_core hw (hZ _ _ _ _ hw) (p := 2) (s := 14) (by norm_num) h (by norm_num)
      (by norm_num) (by norm_num) h1 h2
    have m := many_low hw hl 7 (by norm_num) (s := 14) (q := 2) (by norm_num) (by norm_num)
    have := hw.nonneg ((2 : ℕ) * a)
    norm_num at c this
    linarith

theorem many5 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 4 ≤ N → Row 140 59 56 14 N := by
  intro N hN a G T hw hl _ h1 h2
  have core := fun K hK hKN => many_core hw (hZ _ _ _ _ hw) (K := K) (p := 2) (s := 22) hK hKN
    (by norm_num) (by norm_num) (by norm_num) h1 h2
  rcases (by omega : N = 4 ∨ N = 5 ∨ 6 ≤ N) with h | h | h
  · have c := core 4 (by norm_num) h.ge
    have l := many_left 4 h h2
    push_cast at c l
    have m := hw.mono (by linarith : (22 : ℝ) ≤ 2 * a)
    norm_num at c
    linarith
  · have c := core 5 (by norm_num) h.ge
    have l := many_left 5 h h2
    push_cast at c l
    norm_num at c
    rcases le_total 22 (2 * a) with hc | hc
    · have m := hw.mono hc
      linarith
    · have m := hw.lip hc
      linarith
  · have c := core 6 (by norm_num) h
    have m := many_low hw hl 9 (by norm_num) (s := 22) (q := 5 / 2) (by norm_num) (by norm_num)
    have := hw.nonneg ((2 : ℕ) * a)
    norm_num at c this
    linarith

theorem many6 (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    ∀ N : ℕ, 5 ≤ N → Row 84 37 36 9 N := by
  intro N hN a G T hw hl _ h1 h2
  have core := fun K hK hKN => many_core hw (hZ _ _ _ _ hw) (K := K) (p := 2) (s := 10) hK hKN
    (by norm_num) (by norm_num) (by norm_num) h1 h2
  rcases (by omega : N = 5 ∨ N = 6 ∨ 7 ≤ N) with h | h | h
  · have c := core 5 (by norm_num) h.ge
    have l := many_left 5 h h2
    push_cast at c l
    have m := hw.mono (by linarith : (10 : ℝ) ≤ 2 * a)
    norm_num at c
    linarith
  · have c := core 6 (by norm_num) h.ge
    have l := many_left 6 h h2
    push_cast at c l
    have m := hw.mono (by linarith : (10 : ℝ) ≤ 2 * a)
    norm_num at c
    linarith
  · have c := core 7 (by norm_num) h
    have m := many_low hw hl 10 (by norm_num) (s := 10) (q := 7 / 6) (by norm_num) (by norm_num)
    have := hw.nonneg ((2 : ℕ) * a)
    norm_num at c this
    linarith

end Erdos361.Paper.Window
end
