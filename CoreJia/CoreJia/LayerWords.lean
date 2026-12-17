module
public import CoreJia.Basic

@[expose] public section


@[expose] public section


noncomputable section
open Set
open scoped BigOperators
namespace CoreJia
open Model Erdos361.Final Erdos361.W0Contract

theorem cap_add (m i k : ℕ) :
    min (min (k * i) m + i) m = min ((k + 1) * i) m := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Every repetition is permitted by the original capped addition law,
including the empty word and zero-time atoms. -/
theorem repeated_point {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    {i : ℕ} (hi : i ≤ ℓ - 1) {g : ZMod q} {t : ℝ}
    (ht : t ∈ X.layers i g) (k : ℕ) :
    (k : ℝ) * t ∈ X.layers (min (k * i) (ℓ - 1)) (k • g) := by
  induction k with
  | zero => simpa using X.valid.origin
  | succ k ih =>
    have h := X.valid.additive (min (k * i) (ℓ - 1)) i (Nat.min_le_right _ _) hi
      (k • g) g ((k : ℝ) * t) t ih ht
    simpa [cap_add, Nat.succ_eq_add_one, add_nsmul, Nat.cast_add, add_mul] using h

/-- Paper TWO's physical step: actual TOP emptiness excludes even isolated
lower-layer points when their repeated word reaches TOP within that window.
The TOP-empty premise is explicit, not inferred from TOP mass zero. -/
theorem no_point_of_top_empty {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    {i k : ℕ} (hi : i ≤ ℓ - 1) (hk : ℓ - 1 ≤ k * i)
    {T : ℝ} (hempty : ∀ g t, 0 ≤ t → t ≤ T → t ∉ X.layers (ℓ - 1) g)
    {g : ZMod q} {t : ℝ} (htop : (k : ℝ) * t ≤ T) : t ∉ X.layers i g := by
  intro ht
  have hn := X.valid.nonnegative i hi g t ht
  have hword := repeated_point X hi ht k
  rw [min_eq_right hk] at hword
  exact hempty (k • g) ((k : ℝ) * t) (mul_nonneg (Nat.cast_nonneg _) hn) htop hword







end CoreJia
