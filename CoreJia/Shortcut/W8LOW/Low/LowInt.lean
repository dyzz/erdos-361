module
public import Shortcut.W8LOW.Low.S8Table

@[expose] public section


/-! # W8LOW: integer screen of prop:cj-lowcut for `n ≥ 8`

From (L1) `J ≥ (n-2)(r-1)+2t`, (L2) `2J < (n+3)(r+e)`, (L3) (`e = 1`, `r < n+3` ⇒
`(n+1)(n+2) < 2((n+3)r - J)`) and (L4) with `h ≤ h_*`:
* `8 ≤ n ≤ 12` ⇒ `(e,r,J,t) ∈ rows n` (`s8_table`);
* `n ≥ 13` ⇒ `e = 0`, `r = 2` (and then `n ≤ J ≤ n+2`). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- the general case `n ≥ 13` -/
theorem lowcut_int_big {n e r J t : ℕ} (hn : 13 ≤ n) (he : e ≤ 1) (hr : 2 ≤ r) (ht1 : 1 ≤ t)
    (hL1 : (n - 2) * (r - 1) + 2 * t ≤ J) (hL2 : 2 * J < (r + e) * (n + 3))
    (hL3 : e = 1 → r < n + 3 → (n + 1) * (n + 2) < 2 * ((n + 3) * r - J)) :
    e = 0 ∧ r = 2 ∧ n ≤ J ∧ J ≤ n + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have h1 : (m + 11) * (s + 1) + 2 ≤ J := by
    have : m + 13 - 2 = m + 11 := by omega
    have : s + 2 - 1 = s + 1 := by omega
    simp_all; omega
  -- `(n-7) r < 2n - 8 + e(n+3)`
  have hL2' : 2 * J < (s + 2 + e) * (m + 16) := hL2
  have key : (m + 6) * s < 6 + e * (m + 16) := by nlinarith
  rcases Nat.lt_or_ge e 1 with he0 | he1
  · have he0 : e = 0 := by omega
    subst he0
    have hs : s = 0 := by
      by_contra hs
      have : 1 ≤ s := Nat.one_le_iff_ne_zero.2 hs
      nlinarith
    subst hs
    refine ⟨rfl, rfl, by omega, by omega⟩
  · have he1 : e = 1 := by omega
    subst he1
    exfalso
    have hs : s ≤ 3 := by
      by_contra hs; push Not at hs
      nlinarith
    have hlt : s + 2 < m + 13 + 3 := by omega
    have h3 := hL3 rfl hlt
    -- `(n+3) r - J ≤ 5r + n - 4`
    have hX : (m + 13 + 3) * (s + 2) - J ≤ 5 * s + m + 19 := by
      have : (m + 13 + 3) * (s + 2) ≤ (m + 11) * (s + 1) + 2 + (5 * s + m + 19) := by
        ring_nf; omega
      omega
    have h3' : (m + 14) * (m + 15) < 2 * ((m + 13 + 3) * (s + 2) - J) := by
      have e1 : m + 13 + 1 = m + 14 := by omega
      have e2 : m + 13 + 2 = m + 15 := by omega
      rw [e1, e2] at h3; exact h3
    nlinarith

/-- **integer screen of prop:cj-lowcut for `n ≥ 8`** -/
theorem lowcut_int {n e r J t : ℕ} (hn : 8 ≤ n) (he : e ≤ 1) (hr : 2 ≤ r) (ht1 : 1 ≤ t) (htr : t ≤ r)
    (hL1 : (n - 2) * (r - 1) + 2 * t ≤ J) (hL2 : 2 * J < (r + e) * (n + 3))
    (hL3 : e = 1 → r < n + 3 → (n + 1) * (n + 2) < 2 * ((n + 3) * r - J))
    (hL4 : 4 * J < (n + 3) * (r + 2 * t + hstar n r J) ∨ 8 * J < (n + 3) * (3 * r + t)) :
    (n ≤ 12 ∧ (e, r, J, t) ∈ rows n) ∨ (13 ≤ n ∧ e = 0 ∧ r = 2 ∧ n ≤ J ∧ J ≤ n + 2) := by
  rcases Nat.lt_or_ge n 13 with hn13 | hn13
  · left
    refine ⟨by omega, s8_table (by omega) (by omega) ?_⟩
    have hr18 : r ≤ 18 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      have h1 : (m + 6) * (s + 1) + 2 ≤ J := by
        have : m + 8 - 2 = m + 6 := by omega
        have : s + 2 - 1 = s + 1 := by omega
        simp_all; omega
      by_contra hs; push Not at hs
      nlinarith
    unfold candB
    simp only [decide_eq_true_eq]
    have hn6 : n ≠ 6 := by omega
    refine ⟨he, hr, hr18, ht1, htr, by simpa [hn6] using hL1, by linarith, hL3, by omega, hL4⟩
  · right
    exact ⟨hn13, lowcut_int_big hn13 he hr ht1 hL1 hL2 hL3⟩

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.lowcut_int
