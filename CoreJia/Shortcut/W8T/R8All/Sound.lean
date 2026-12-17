module
public import Shortcut.W8T.R8All.Defs

@[expose] public section


/-! # W8T: meaning of a passed `checkN` (one `n` of the table of Proposition 8.188)

If `checkN n tab = true`, then for every `y` (`y j = w_j` for `j < n`, `y n = δ`) in the unit box with
`0 ≤ δ ≤ 1`: if on every table interval `[α,β] ∋ δ` the plain rows hold and every legal word satisfies the
dichotomy (`∑_W w ≤ 1`, or the right rows of `W` hold), then `∑_{j<n} w_j - pδ ≤ pn`. -/

set_option autoImplicit false

namespace Shortcut.W8T.R8All
open Shortcut.W8T.Q

theorem contiguous_cover (t : ℝ) (ht1 : t ≤ 1) :
    ∀ (tab : List (ℚ × ℚ × Tree)) (cut : ℚ), contiguous cut tab = true → (cut : ℝ) ≤ t → tab ≠ [] →
      ∃ e ∈ tab, (e.1 : ℝ) ≤ t ∧ t ≤ (e.2.1 : ℝ) := by
  intro tab
  induction tab with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons e rest ih =>
    intro cut hc hcut _
    obtain ⟨a, b, tr⟩ := e
    simp only [contiguous, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, _⟩, _⟩, hrest⟩ := hc
    by_cases htb : t ≤ (b : ℝ)
    · exact ⟨(a, b, tr), List.mem_cons_self .., hcut, htb⟩
    · push_neg at htb
      cases rest with
      | nil =>
        simp only [contiguous, beq_iff_eq] at hrest
        subst hrest
        norm_num at htb; linarith
      | cons e' rest' =>
        obtain ⟨e'', he'', h1, h2⟩ := ih b hrest htb.le (List.cons_ne_nil _ _)
        exact ⟨e'', List.mem_cons_of_mem _ he'', h1, h2⟩

theorem checkN_sound {n : ℕ} {tab : List (ℚ × ℚ × Tree)} (h : checkN n tab = true) (y : ℕ → ℝ)
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hplain : ∀ a b : ℚ, (a : ℝ) ≤ y n → y n ≤ (b : ℝ) → ∀ d r, plainRow n a b d = some r → r.Holds y)
    (hdich : ∀ a b : ℚ, (a : ℝ) ≤ y n → y n ≤ (b : ℝ) →
      ∀ W, legal n b W = true → (zRow W).Holds y ∨ ∀ d r, rightRow n b W d = some r → r.Holds y) :
    (goal n).ev y + ((-(pp * n) : ℚ) : ℝ) ≤ 0 := by
  unfold checkN at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hc, hall⟩ := h
  have hne : tab ≠ [] := by rintro rfl; simp [contiguous] at hc
  obtain ⟨⟨a, b, t⟩, he, ha, hb⟩ := contiguous_cover (y n) (hy1 n) tab 0 hc (by simpa using hy0 n) hne
  exact checkTree_sound n a b y hy0 hy1 (hplain a b ha hb) (hdich a b ha hb) t [] [] (hall _ he)
    (by simp) (by simp)

end Shortcut.W8T.R8All
