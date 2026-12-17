module
public import Erdos361.Paper.Window.Rows
public import Erdos361.Paper.NumBasic
public import Erdos361.Layered.Interface.ScalarCandidates

@[expose] public section


/-!
# §5, conclusion: formula (U) and the window lemma

`Corners F`: `F D ≤ B` at all corners of §2.  Lower bounds for `S` give `F ≤ S` from `Corners F`
(`Corners.le_envelope`); the rows give `Corners G` for a completed family (`corners_of_rows`).
-/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract Erdos361.W0Foundations
namespace Erdos361.Paper.Window

structure Corners (F : ℝ → ℝ) : Prop where
  low : ∀ n : ℕ, 7 ≤ n → F (n / ((n - 1) * (n - 2))) ≤ 1 / ((n - 1) * (n - 2))
  c1 : F (79 / 280) ≤ 1 / 20
  c2 : F (921 / 3080) ≤ 3 / 56
  c3 : F (67 / 220) ≤ 3 / 55
  c4 : F (23 / 60) ≤ 1 / 12
  c5 : F (59 / 140) ≤ 1 / 10
  c6 : F (37 / 84) ≤ 3 / 28

/-- §2: the lower half of (U) on one segment. -/
private theorem seg_le {e f D B : ℝ} (h0 : 0 ≤ e) (he : B ≤ envelope e)
    (hf : B + (f - D) ≤ envelope f) {F : ℝ → ℝ} (hm : ∀ x y, x ≤ y → F x ≤ F y)
    (hl : ∀ x y, x ≤ y → F y ≤ F x + (y - x)) (hD : F D ≤ B) {d : ℝ} (h1 : e ≤ d) (h2 : d ≤ f) :
    F d ≤ envelope d := by
  rcases le_total d D with h | h
  · exact (hm _ _ h).trans (hD.trans (he.trans (envelope_mono h1)))
  · have := Num.envelope_lip (h0.trans h1) h2
    linarith [hl _ _ h]

theorem Corners.le_envelope {F : ℝ → ℝ} (h : Corners F) (hm : ∀ x y, x ≤ y → F x ≤ F y)
    (hl : ∀ x y, x ≤ y → F y ≤ F x + (y - x)) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    F d ≤ envelope d := by
  rcases le_or_gt d (1 / 4) with h4 | h4
  · -- `1/(m+1) ≤ d ≤ 1/m`, `m ≥ 4`
    set m := ⌊1 / d⌋₊ with hmd
    have hm4 : 4 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hd]; push_cast; linarith)
    have a1 : (m : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have a2 : 1 < ((m : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hkr : (m : ℝ) = k + 1 := by rw [hk]; push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have b1 := Erdos361.W0SmallCutoff.first_band_lower (k + 1) (d := 1 / ((m : ℝ) + 1))
      (by positivity) (by rw [hkr]; push_cast; rfl)
    have b2 := Erdos361.W0SmallCutoff.first_band_lower k (d := 1 / (m : ℝ)) (by positivity)
      (by rw [hkr])
    have hc := h.low (m + 3) (by omega)
    have e1 : ((m + 3 : ℕ) : ℝ) - 1 = k + 3 := by push_cast; rw [hkr]; ring
    have e2 : ((m + 3 : ℕ) : ℝ) - 2 = k + 2 := by push_cast; rw [hkr]; ring
    have e3 : ((m + 3 : ℕ) : ℝ) = k + 4 := by push_cast; rw [hkr]; ring
    rw [e1, e2, e3] at hc
    refine seg_le (e := 1 / ((m : ℝ) + 1)) (f := 1 / (m : ℝ)) (by positivity) ?_ ?_ hm hl hc ?_ ?_
    · refine le_trans (le_of_eq ?_) b1; push_cast; ring
    · refine le_trans (le_of_eq ?_) b2; rw [hkr]; field_simp; ring
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by rw [hkr]; positivity)]; linarith
  have s1 := Num.S_one_four
  have s2 := Num.S_two_seven
  have s3 := Num.S_three_ten
  have s4 := Num.S_one_three
  have s5 := Num.S_two_five
  have s6 := Num.S_three_seven
  have s7 := Num.S_one_two
  rcases le_total d (2 / 7) with h5 | h5
  · exact seg_le (by norm_num) s1 (by norm_num; linarith) hm hl h.c1 h4.le h5
  rcases le_total d (3 / 10) with h6 | h6
  · exact seg_le (by norm_num) s2 (by norm_num; linarith) hm hl h.c2 h5 h6
  rcases le_total d (1 / 3) with h7 | h7
  · exact seg_le (by norm_num) s3 (by norm_num; linarith) hm hl h.c3 h6 h7
  rcases le_total d (2 / 5) with h8 | h8
  · exact seg_le (by norm_num) s4 (by norm_num; linarith) hm hl h.c4 h7 h8
  rcases le_total d (3 / 7) with h9 | h9
  · exact seg_le (by norm_num) s5 (by norm_num; linarith) hm hl h.c5 h8 h9
  · exact seg_le (by norm_num) s6 (by norm_num; linarith) hm hl h.c6 h9 hd2

/-! ## The corners of a completed family -/

/-- The single band bound, proved in `Window/Low.lean`. -/
def SingleBand (L a : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ (d : ℝ) (r : ℕ), 2 ≤ r → 0 ≤ d → d ≤ L / 2 → d ≤ 2 * a →
    G d ≤ max (L / (r * (r + 1))) (d - L / r)

private theorem corner {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win 1 a G T) (hSB : SingleBand 1 a G)
    (hlow : LowCorners 1 G) {L D e B : ℝ} (hL : 0 < L) (hD : 0 < D) (hDL : D ≤ L / 2)
    (hrow : ∀ N, 2 ≤ N → Row L D e B N) (he : G (e / L) ≤ B / L) (r : ℕ) (hr : 2 ≤ r)
    (hr1 : 1 / ((r : ℝ) * (r + 1)) ≤ B / L) (hr2 : D / L - 1 / r ≤ B / L) : G (D / L) ≤ B / L := by
  rcases le_or_gt (D / L) (2 * a) with h2 | h2
  · refine (hSB (D / L) r hr (by positivity) ?_ h2).trans (max_le hr1 hr2)
    rw [div_le_div_iff₀ hL two_pos]; linarith
  have hLa : 0 < L * a := mul_pos hL h.a_pos
  have hN2 : 2 ≤ ⌊D / (L * a)⌋₊ := Nat.le_floor (by
    rw [lt_div_iff₀ hL] at h2
    rw [le_div_iff₀ hLa]; push_cast; linarith)
  have hw := h.scale hL
  have hl := hlow.scale hL
  rw [mul_one] at hw hl
  have := hrow _ hN2 (L * a) _ _ hw hl
    (by change L * G (e / L) ≤ B; rw [le_div_iff₀ hL] at he; linarith)
    ((le_div_iff₀ hLa).mp (Nat.floor_le (by positivity)))
    ((div_lt_iff₀ hLa).mp (Nat.lt_floor_add_one _)).le
  change L * G (D / L) ≤ B at this
  rw [le_div_iff₀ hL]; linarith

theorem corners_of_rows
    (r1 : ∀ N, 2 ≤ N → Row 280 79 70 14 N) (r2 : ∀ N, 2 ≤ N → Row 3080 921 880 165 N)
    (r3 : ∀ N, 2 ≤ N → Row 220 67 66 12 N) (r4 : ∀ N, 2 ≤ N → Row 60 23 20 5 N)
    (r5 : ∀ N, 2 ≤ N → Row 140 59 56 14 N) (r6 : ∀ N, 2 ≤ N → Row 84 37 36 9 N)
    {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win 1 a G T) (hSB : SingleBand 1 a G)
    (hlow : LowCorners 1 G) : Corners G := by
  have c0 := hlow 7 le_rfl
  norm_num at c0
  have c1 : G (79 / 280) ≤ 14 / 280 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r1 (by have := h.lip (show (7 : ℝ) / 30 ≤ 70 / 280 by norm_num); linarith)
    4 (by norm_num) (by norm_num) (by norm_num)
  have c2 : G (921 / 3080) ≤ 165 / 3080 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r2
    (by have := h.lip (show (79 : ℝ) / 280 ≤ 880 / 3080 by norm_num); linarith)
    4 (by norm_num) (by norm_num) (by norm_num)
  have c3 : G (67 / 220) ≤ 12 / 220 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r3 (by have := h.lip (show (921 : ℝ) / 3080 ≤ 66 / 220 by norm_num); linarith)
    4 (by norm_num) (by norm_num) (by norm_num)
  have c4 : G (23 / 60) ≤ 5 / 60 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r4 (by have := h.lip (show (67 : ℝ) / 220 ≤ 20 / 60 by norm_num); linarith)
    3 (by norm_num) (by norm_num) (by norm_num)
  have c5 : G (59 / 140) ≤ 14 / 140 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r5 (by have := h.lip (show (23 : ℝ) / 60 ≤ 56 / 140 by norm_num); linarith)
    3 (by norm_num) (by norm_num) (by norm_num)
  have c6 : G (37 / 84) ≤ 9 / 84 := corner h hSB hlow (by norm_num) (by norm_num)
    (by norm_num) r6 (by have := h.lip (show (59 : ℝ) / 140 ≤ 36 / 84 by norm_num); linarith)
    3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun n hn => by simpa using hlow n hn, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Erdos361.Paper.Window
end
