module
public import Erdos361.Layered.Upper.Basic

@[expose] public section


/-!
# Vocabulary of the paper (E361_Unified)

The relative capacity `R⁺_G(ν;d)` of §6 is `CoreJiaR7.relSup ν d`; a *source* is a
`CoreJiaR7.RelSource`, its safe part `J_ν(M)` is `CoreJiaR7.safe M ν`, and the counted layers
`X_i, Y_i` of a kernel are `CoreJiaR7Counted.layer π M i`, `CoreJiaR7Counted.layer π (safe M ν) i`
with prefix masses `CoreJiaR7Counted.L`, `CoreJiaR7Counted.V`.

This file adds
* `Pays ν d B`: the number `B` dominates the budget `B_G(ν;d)` of §3;
* `Phi x u = ∑_{j ≥ 0} (u - j x)₊` (§4);
* `Rows`: the normalised numerical facts about the two columns of layers of a prime kernel
  (time and mass divided by `d`, `r = 1/d`, `W = 2B/d`), used in §§7, 8, 10, 11, 12;
* `UpperRows`, `LowRows`: the additional facts in the windows `2 ≤ r ≤ 3` and `3 < r`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup RelSource safe)

namespace Erdos361.Paper

/-- `B` dominates the budget `B_G(ν;d)`: the interval staircase `S(d)`, all indices of subgroups
avoiding the target, and all prime staircases `P_p(d)` with `p ∣ |G|`, `ν ∉ pG`. -/
structure Pays {G : Type*} [AddCommGroup G] [Fintype G] (ν : G) (d B : ℝ) : Prop where
  env : envelope d ≤ B
  index : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B
  prime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ¬ InMul p ν → stair p d ≤ B

/-- `Φ_x(u) = ∑_{j ≥ 0} (u - j x)₊`, as a finite sum (all other terms vanish for `x > 0`). -/
def Phi (x u : ℝ) : ℝ := ∑ j ∈ Finset.range ⌈u / x⌉₊, max 0 (u - (j : ℝ) * x)

/-- Normalised rows of the two columns `l i = L_i / d`, `v i = V_i / d` for a kernel of prime order
`p`, with `r = 1/d ≥ 2` and `W = 2B/d`, in a hypothetical counterexample.  `A` is the proposition
`ν ∈ pG`.  `β i` is the vacancy of `X_i` up to time `r`. -/
structure Rows (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ) : Prop where
  prime : p.Prime
  two_le_r : 2 ≤ r
  l_nonneg : ∀ i, 0 ≤ l i
  v_nonneg : ∀ i, 0 ≤ v i
  v_le_l : ∀ i, v i ≤ l i
  l_anti : Antitone l
  v_anti : Antitone v
  l_le_one : ∀ i, l i ≤ 1
  l_zero : ∀ i, p ≤ i → l i = 0
  /-- `V_m = 0`, `m = p - 1` -/
  v_top : ∀ i, p - 1 ≤ i → v i = 0
  /-- transfer (T): `L_0 > W` -/
  l0 : W < l 0
  v0 : 0 < v 0
  /-- the interval staircase is paid -/
  env : 2 * (r * envelope (1 / r)) ≤ W
  /-- the prime staircase is paid when `ν ∉ pG` -/
  active : ¬ A → 2 * (r * stair p (1 / r)) ≤ W
  /-- short reflection, when `ν ∈ pG` -/
  short : A → l 0 + v 0 ≤ max 1 (2 - r / p)
  /-- (L): a word of `k = w.length + 1 ≥ 2` positive layers, one of them safe, with index sum at
  least `m`. -/
  word : ∀ (j : ℕ) (w : List ℕ), w ≠ [] → 0 < v j → (∀ i ∈ w, 0 < l i) → p - 1 ≤ j + w.sum →
    v j + (w.map l).sum ≤
      Phi (l 0) (1 - l 0) + (((w.length : ℝ) + 1) - r) / 2 + max 0 (((w.length : ℝ) + 1) - r) / 2
  /-- marked transfer: every hitting word has at least `n + 1` terms when `n ≤ r` -/
  transfer : ∀ i j n : ℕ, i ≤ j → 0 < v j → (n : ℝ) ≤ r → p - 1 ≤ n * i + j → l i + v j ≤ W
  beta_nonneg : ∀ i, 0 ≤ β i
  beta_mono : Monotone β
  /-- (1) applied to `X_i + k X_0 ⊆ X_i` -/
  beta_le : ∀ i, 0 < l i → β i ≤ Phi (l 0) (1 - l i)
  /-- capped addition -/
  beta_add : ∀ i j, i + j ≤ p - 1 → β (i + j) ≤ β i + β j
  /-- reflection of a point of `Y_j` -/
  beta_reflect : ∀ i j k, 0 < v j → i + j + k = p - 1 → r - 1 + v j ≤ β i + β k
  /-- (R), `n` copies of an unsafe layer and one safe layer -/
  center : 1 / 2 < l 0 → ∀ n i j : ℕ, 2 ≤ n → 0 < l i → 0 < v j → p - 1 ≤ n * i + j →
    v j ≤ max 0 (2 - 2 * l 0 - n * l i) + max 0 (n + 1 - r - n * l i)
  /-- (R), `n` copies of a safe layer and one unsafe layer -/
  center' : 1 / 2 < l 0 → ∀ n i j : ℕ, 2 ≤ n → 0 < l i → 0 < v j → p - 1 ≤ n * j + i →
    l i ≤ max 0 (2 - 2 * l 0 - n * v j) + max 0 (n + 1 - r - n * v j)
  /-- (R), `n` copies of a safe layer -/
  center_self : 1 / 2 < l 0 → ∀ n j : ℕ, 2 ≤ n → 0 < v j → p - 1 ≤ n * j →
    n * v j ≤ max (2 - 2 * l 0) (n - r)

/-- Extra rows for `2 ≤ r ≤ 3` (§§7–8), for orders prime to 6. -/
structure UpperRows (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ) : Prop extends
    Rows p r W A l v β where
  r_le : r ≤ 3
  five_le : 5 ≤ p
  /-- §7: the sharp bound for a doubly positive complementary pair -/
  pair : 1 / 2 < l 0 → ∀ i j, 0 < l i → 0 < v j → p - 1 ≤ i + j →
    l i + v j ≤ max 0 (max ((1 - l 0) - 2 * (r - 2) / 3) (3 * (2 * (1 - l 0) - (r - 2)) / 7))
  /-- §8: the phase estimate -/
  phase : ∀ j k : ℕ, 0 < v j → 0 < k → j + k + 1 = p - 1 →
    ∑ i ∈ Finset.Icc 1 k, l i ≤ k * max (1 - r / 4) ((7 - r) / 12)

/-- Extra rows for `3 < r` (§§10–12). -/
structure LowRows (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ) : Prop extends
    Rows p r W A l v β where
  lt_r : 3 < r
  /-- §10, short reflection for `q = r/p ≥ 1`, with `k = ⌊q⌋ + 1` -/
  short_low : A → 3 ≤ p → (p : ℝ) ≤ r → p * W < l 0 + v 0 →
    l 0 + v 0 ≤ 2 * (2 * ((⌊r / p⌋₊ : ℝ) + 1) - r / p) /
      (((⌊r / p⌋₊ : ℝ) + 1) * ((⌊r / p⌋₊ : ℝ) + 2))

end Erdos361.Paper
end
