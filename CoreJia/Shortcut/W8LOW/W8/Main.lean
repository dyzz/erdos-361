module
public import Shortcut.W8LOW.W8.Group
public import Shortcut.W8LOW.W8.Check24_12
public import Shortcut.W8LOW.W8.Check25_5
public import Shortcut.W8LOW.W8.Check27_3
public import Shortcut.W8LOW.W8.Check27_9

@[expose] public section


/-! # W8LOW: the finite part of Lemma 8.157 (`w8check.py`), proved

For the four target orbits `(n,c)` and `k ∈ {4,5}`: an active set `A ∋ 0` generating `ℤ/n`, a half-full set
`Z ⊆ A` with `|Z| ≥ 3`, `|A| ≥ ⌊2n/(k+3)⌋` and `c ∉ 2Z + (k-2)A`, together with the constraint rows `Hyp`,
force `∑_{i∈A} f_i ≤ nB` (the contradiction of the paper, since the model has `∑ f_i = n·score/d > nB`). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

theorem w8_finite {n : ℕ} [NeZero n] (c : ℕ)
    (hnc : (n = 24 ∧ c = 12) ∨ (n = 25 ∧ c = 5) ∨ (n = 27 ∧ c = 3) ∨ (n = 27 ∧ c = 9))
    (k : ℕ) (hk : k = 4 ∨ k = 5) (A Z : Finset (ZMod n)) (h0 : (0 : ZMod n) ∈ A) (hZA : Z ⊆ A)
    (hZ3 : 3 ≤ Z.card) (hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ a ∈ A, ¬ g ∣ a.val)
    (hcard : 2 * n / (k + 3) ≤ A.card)
    (havoid : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), l.length + 2 = k → (∀ a ∈ l, a ∈ A) →
      z + z' + l.sum ≠ (c : ZMod n))
    {h x B : ℝ} {w u f : ZMod n → ℝ} (H : Hyp n (c : ZMod n) k A Z h x B w u f) :
    (∑ i ∈ A, f i) ≤ n * B := by
  rcases hnc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Cut.all_faces Cut.hits24_12 Cut.repOK24_12 Z hZ3 k hk A h0 hZA hgen hcard havoid H
  · exact Cut.all_faces Cut.hits25_5 Cut.repOK25_5 Z hZ3 k hk A h0 hZA hgen hcard havoid H
  · exact Cut.all_faces Cut.hits27_3 Cut.repOK27_3 Z hZ3 k hk A h0 hZA hgen hcard havoid H
  · exact Cut.all_faces Cut.hits27_9 Cut.repOK27_9 Z hZ3 k hk A h0 hZA hgen hcard havoid H

end Shortcut.W8LOW.W8

#print axioms Shortcut.W8LOW.W8.w8_finite
