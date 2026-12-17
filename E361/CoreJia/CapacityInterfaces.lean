module

public import CoreJia.RootDebt

@[expose] public section





/-!
Purely algebraic steps of the §281 capacity construction.

These lemmas discharge the truncation and grade arithmetic only.  They do not
assert Kneser's theorem, the existence of a suspension or a birth-price model,
CYL-PRICE, or `CoreJia.RootCapacityBound`.
-/

noncomputable section

namespace CoreJia.Capacity





/-- The zero summand already pays `d / p` in the original staircase. -/
theorem div_le_stair {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 0 ≤ d) :
    d / (p : ℝ) ≤ Erdos361.Final.stair p d := by
  unfold Erdos361.Final.stair
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  apply (div_le_div_iff_of_pos_right hp0).2
  have hmem : 0 ∈ Finset.range (p - 1) := by simp; omega
  have hs := Finset.single_le_sum
    (s := Finset.range (p - 1))
    (f := fun j : ℕ => max 0 (d - (j : ℝ) / (p - 1 : ℕ)))
    (fun j _ => le_max_left 0 (d - (j : ℝ) / (p - 1 : ℕ))) hmem
  simpa [max_eq_right hd] using hs


end CoreJia.Capacity
