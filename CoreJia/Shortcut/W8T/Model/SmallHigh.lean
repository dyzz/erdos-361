module
public import Shortcut.W8LOW.Low.ThirdLong
public import Shortcut.W8LOW.Low.Rows

@[expose] public section


/-!
# `prop:cj-smallidx`, case `x ≥ 1/2` (class level)

`smallidx_high`: first clock `(a,σ)`, `a ≥ d/2`, a half-full `H ∋ σ` of index `≥ 8`, minimal among the
`ν`-avoiding half-full `σ`-subgroups, `3 ≤ m ≤ 6`, `m ≤ 1/d ≤ m+1`, `b ≥ max(d/n, d - 1/(m+1), 1/((m+1)(m+2)))`
⇒ `F(d) ≤ b`. Windows: `m` copies of `d` and one `s = min(d, 1+a-md)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- two-variable step: `m M + N ≤ G`, `0 ≤ N ≤ M` ⇒ `M p + N q ≤ max(G p/m, G(p+q)/(m+1))` -/
theorem two_var {m M N G p q b : ℝ} (hm : 0 < m) (hN : 0 ≤ N) (hNM : N ≤ M) (hG : m * M + N ≤ G)
    (hp : 0 ≤ p) (h1 : G * p ≤ m * b) (h2 : G * (p + q) ≤ (m + 1) * b) : M * p + N * q ≤ b := by
  -- `(M,N) = (M-N)(1,0) + N(1,1)`
  have hb1 : 0 ≤ b := by
    have : 0 ≤ G := by nlinarith
    have := mul_nonneg this hp
    by_contra h; push Not at h; nlinarith
  rcases (show 0 ≤ G by nlinarith).eq_or_lt with h0 | hG0
  · have hM : M = 0 := by nlinarith
    have hN0 : N = 0 := by linarith
    rw [hM, hN0]; linarith
  have e1 : (M - N) * (G * p) ≤ (M - N) * (m * b) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have e2 : N * (G * (p + q)) ≤ N * ((m + 1) * b) := mul_le_mul_of_nonneg_left h2 hN
  have e3 : (m * M + N) * b ≤ G * b := mul_le_mul_of_nonneg_right hG hb1
  have : G * (M * p + N * q) ≤ G * b := by nlinarith
  exact le_of_mul_le_mul_left this hG0

theorem smallidx_high (C : Clock Ω ν σ a d) (hx : d ≤ 2 * a) {H : AddSubgroup Q} {y : Q ⧸ H}
    (hy : HalfFull Ω a d H y) (hn8 : 8 ≤ H.index)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k, ¬ HalfFull Ω a d K k)
    (hidx : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → 7 ≤ K.index)
    {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) (hmd : (m : ℝ) * d ≤ 1) (hmd1 : 1 ≤ ((m : ℝ) + 1) * d) {b : ℝ}
    (hb1 : d ≤ H.index * b) (hb2 : d - 1 / ((m : ℝ) + 1) ≤ b) (hb3 : 1 / (((m : ℝ) + 1) * (m + 2)) ≤ b) :
    prefixMass Ω d ≤ b := by
  have ha := C.ha
  have hd : 0 < d := ha.trans_le C.had
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm6R : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
  have hn8R : (8 : ℝ) ≤ H.index := by exact_mod_cast hn8
  set n : ℝ := (H.index : ℝ) with hn
  -- `x ≤ 2/3`
  have hx23 : 3 * a ≤ 2 * d := by
    have h1 := (rows_b C y).1
    have h2 := (rows_b C y).2 hy
    have h3 := le_birth C y
    linarith
  -- cleared budget rows
  have hb2' : ((m : ℝ) + 1) * d - 1 ≤ ((m : ℝ) + 1) * b := by
    have := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    rwa [mul_sub, mul_one_div_cancel (by positivity)] at this
  have hb3' : 1 ≤ ((m : ℝ) + 1) * ((m + 2) * b) := by
    have := mul_le_mul_of_nonneg_left hb3 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * (m + 2))
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have hb4 : d ≤ ((m : ℝ) + 3) * b := by
    have : ((m : ℝ) + 1) * d ≤ (m + 1) * ((m + 3) * b) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hb0 : 0 ≤ b := by nlinarith
  set s := min d (1 + a - m * d) with hs
  have hsd : s ≤ d := min_le_left _ _
  have has : a ≤ s := le_min C.had (by linarith)
  have hleg : (m : ℝ) * d + (1 : ℕ) * s ≤ 1 + a := by
    have := min_le_right d (1 + a - m * d); push_cast; linarith
  have hw0 : ∀ t, t ≤ d → a * wq Ω a t = prefixMass Ω t := fun t ht => by
    rw [aw_eq C.adm ha t, (field_zero C.adm ha C.least (v := t - a) (by linarith)).2, sub_zero]
  by_cases hw : 1 < (m : ℝ) * wq Ω a d + (1 : ℕ) * wq Ω a s
  · obtain ⟨K, hσK, hνK, hcard⟩ := window_pair C.adm ha C.root hd.le (ha.le.trans has) hleg hw
    have hK7 := hidx K hσK hνK
    have hI0 : (0 : ℝ) < K.index := index_pos K
    have hcardR : (m : ℝ) * (cls Ω d K).card + (cls Ω s K).card ≤ K.index + m - 1 := by
      have : ((m * (cls Ω d K).card + 1 * (cls Ω s K).card + 2 : ℕ) : ℝ) ≤ ((K.index + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      push_cast at this; linarith
    have hKn : H.index ≤ K.index := by
      by_contra hlt
      push Not at hlt
      have hnh := hmin K hσK hνK hlt
      have h1 := wq_le_cls_half C.adm ha K hd le_rfl hnh
      have h2 := wq_le_cls_half C.adm ha K (ha.trans_le has) hsd hnh
      have hK7R : (7 : ℝ) ≤ K.index := by exact_mod_cast hK7
      have h3 : (m : ℝ) * ((cls Ω d K).card / (2 * K.index)) + (cls Ω s K).card / (2 * K.index) ≤ 1 := by
        rw [mul_div_assoc', ← add_div, div_le_one (by positivity)]; linarith
      have h4 := mul_le_mul_of_nonneg_left h1 hm0.le
      push_cast at hw; linarith
    have hKnR : n ≤ K.index := by rw [hn]; exact_mod_cast hKn
    have hmass := mass_two C.adm C.least K has hsd
    set I : ℝ := (K.index : ℝ)
    set M : ℝ := (cls Ω d K).card / I
    set N : ℝ := (cls Ω s K).card / I
    have hNM : N ≤ M := div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (cls_mono hsd)) hI0.le
    have hG : m * M + N ≤ 1 + (m - 1) / n := by
      have : (m : ℝ) * M + N ≤ 1 + (m - 1) / I := by
        simp only [M, N]
        rw [mul_div_assoc', ← add_div, div_le_iff₀ hI0, add_mul, div_mul_cancel₀ _ hI0.ne']; linarith
      refine this.trans ?_
      gcongr; linarith
    have hMI : M * I = (cls Ω d K).card := div_mul_cancel₀ _ hI0.ne'
    have hNI : N * I = (cls Ω s K).card := div_mul_cancel₀ _ hI0.ne'
    have hF : prefixMass Ω d ≤ M * (d - s) + N * (s - a) := by
      refine le_of_mul_le_mul_left (hmass.trans (le_of_eq ?_)) hI0
      rw [← hMI, ← hNI]; ring
    refine hF.trans (two_var hm0 (by positivity) hNM hG (by linarith) ?_ ?_)
    · -- `G (d - s) ≤ m b`
      rcases min_cases d (1 + a - m * d) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [hs, h, sub_self, mul_zero]; positivity
      · rw [hs, h]
        have hG1 : 1 + ((m : ℝ) - 1) / n ≤ (m + 7) / 8 := by
          have : ((m : ℝ) - 1) / n ≤ (m - 1) / 8 := by gcongr; linarith
          linarith
        have hp : d - (1 + a - m * d) ≤ (m + 1 / 2) * d - 1 := by linarith
        rcases le_total ((m + 1 / 2 : ℝ) * d - 1) 0 with h0 | h0
        · have h9 : d - (1 + a - m * d) ≤ 0 := by linarith
          have : 0 ≤ 1 + ((m : ℝ) - 1) / n := by
            have : 0 ≤ ((m : ℝ) - 1) / n := div_nonneg (by linarith) (by linarith)
            linarith
          have := mul_nonpos_of_nonneg_of_nonpos this h9
          have := mul_nonneg hm0.le hb0
          linarith
        · calc (1 + ((m : ℝ) - 1) / n) * (d - (1 + a - m * d)) ≤ (m + 7) / 8 * ((m + 1 / 2) * d - 1) := by
                gcongr
            _ ≤ m * b := by
              interval_cases m <;> norm_num at hb2' hmd hmd1 h0 ⊢ <;> linarith
    · -- `G (d - a) ≤ (m+1) b`
      have hda : d - s + (s - a) ≤ d / 2 := by linarith
      have hG0 : 0 ≤ 1 + ((m : ℝ) - 1) / n := by
        have : 0 ≤ ((m : ℝ) - 1) / n := div_nonneg (by linarith) (by linarith)
        linarith
      refine (mul_le_mul_of_nonneg_left hda hG0).trans ?_
      have hn0 : 0 < n := by linarith
      rw [← sub_nonneg]
      have : 0 ≤ n * ((m + 1) * b - (1 + (m - 1) / n) * (d / 2)) := by
        have e : n * ((m + 1) * b - (1 + (m - 1) / n) * (d / 2)) = n * ((m + 1) * b) - (n + (m - 1)) * (d / 2) := by
          field_simp
        rw [e]
        rcases le_total n (m + 3) with h | h
        · have h5 : (n + (m - 1)) * (d / 2) ≤ (2 * (m + 1)) * (d / 2) := by gcongr; linarith
          have h6 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
          linarith
        · have h5 : (n + (m - 1)) * (d / 2) ≤ (n + (m - 1)) * ((m + 3) * b / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h6 : 0 ≤ ((m : ℝ) - 1) * (n - (m + 3)) * b :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hb0
          linarith
      exact nonneg_of_mul_nonneg_right (by linarith) hn0
  · push Not at hw
    have h1 := mul_le_mul_of_nonneg_left hw ha.le
    have h2 : (m : ℝ) * prefixMass Ω d + prefixMass Ω s ≤ a := by
      rw [← hw0 d le_rfl, ← hw0 s hsd]; push_cast at h1; linarith
    have h3 := F_lip (Ω := Ω) s d hsd
    have h4 : (m + 1) * prefixMass Ω d ≤ (m + 1) * b := by
      rcases min_cases d (1 + a - m * d) with ⟨h, _⟩ | ⟨h, _⟩
      · have : s = d := h
        nlinarith
      · have : s = 1 + a - m * d := h
        linarith
    exact le_of_mul_le_mul_left h4 (by positivity)

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.smallidx_high
