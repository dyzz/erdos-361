module
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section


set_option autoImplicit false

namespace Erdos361.Final.UnitST

/-- The ordering in §2 of 655(A), as a permutation of the actual cyclic
representatives. The least significant digit becomes the first comparison. -/
def digitRank (p : ℕ) : (e : ℕ) → Fin (p ^ e) ≃ Fin (p ^ e)
  | 0 => Equiv.refl _
  | e + 1 =>
    (finCongr (Nat.pow_succ p e)).trans
      ((finProdFinEquiv : Fin (p ^ e) × Fin p ≃ Fin (p ^ e * p)).symm.trans
        ((Equiv.prodCongr (digitRank p e) (Equiv.refl (Fin p))).trans
          ((Equiv.prodComm (Fin (p ^ e)) (Fin p)).trans
            ((finProdFinEquiv : Fin p × Fin (p ^ e) ≃ Fin (p * p ^ e)).trans
              (finCongr ((Nat.mul_comm p (p ^ e)).trans (Nat.pow_succ p e).symm))))))

theorem digitRank_lt_of_mod_lt {p e : ℕ} {x y : Fin (p ^ (e + 1))}
    (h : x.val % p < y.val % p) : digitRank p (e + 1) x < digitRank p (e + 1) y := by
  let a : Fin (p ^ e) := (finCongr (Nat.pow_succ p e) x).divNat
  let b : Fin (p ^ e) := (finCongr (Nat.pow_succ p e) y).divNat
  change (digitRank p e a).val + p ^ e * (x.val % p) <
    (digitRank p e b).val + p ^ e * (y.val % p)
  calc
    _ < p ^ e + p ^ e * (x.val % p) := Nat.add_lt_add_right (digitRank p e a).isLt _
    _ = p ^ e * (x.val % p + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ p ^ e * (y.val % p) := Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.le_add_left _ _


/-- Numerical rank before restricting to the canonical cyclic representatives. -/
def reverseDigits (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, a => p ^ e * (a % p) + reverseDigits p e (a / p)

@[simp] theorem reverseDigits_zero (p e : ℕ) : reverseDigits p e 0 = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [reverseDigits, ih]

theorem reverseDigits_last {p : ℕ} (hp : 0 < p) (e : ℕ) :
    reverseDigits p e (p ^ e - 1) = p ^ e - 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hm : p ^ (e + 1) - 1 = (p - 1) + p * (p ^ e - 1) := by
      rw [Nat.pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm p]
      have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (Nat.pow_pos hp : 0 < p ^ e))
      omega
    have hmod : (p ^ (e + 1) - 1) % p = p - 1 := by
      rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    have hdiv : (p ^ (e + 1) - 1) / p = p ^ e - 1 := by
      rw [hm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.zero_add]
    rw [reverseDigits, hmod, hdiv, ih, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.pow_succ]
    have h := Nat.mul_le_mul_left (p ^ e) (Nat.succ_le_of_lt hp)
    have he : 0 < p ^ e := Nat.pow_pos hp
    omega

theorem digitRank_eq_reverseDigits {p e : ℕ} (a : Fin (p ^ e)) :
    (digitRank p e a).val = reverseDigits p e a.val := by
  induction e with
  | zero =>
    change a.val = 0
    have ha := a.isLt
    simp at ha
    omega
  | succ e ih =>
    let l := (finCongr (Nat.pow_succ p e) a).divNat
    change (digitRank p e l).val + p ^ e * (a.val % p) =
      p ^ e * (a.val % p) + reverseDigits p e (a.val / p)
    rw [ih l]
    exact Nat.add_comm ..

private theorem reverseDigits_lt {p : ℕ} (hp : 0 < p) (e a : ℕ) :
    reverseDigits p e a < p ^ e := by
  induction e generalizing a with
  | zero => simp [reverseDigits]
  | succ e ih =>
    rw [reverseDigits, Nat.pow_succ]
    calc
      _ < p ^ e * (a % p) + p ^ e := Nat.add_lt_add_left (ih (a / p)) _
      _ = p ^ e * (a % p + 1) := by rw [Nat.mul_succ]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ hp)

private theorem reverseDigits_succ_div {p e j a : ℕ} (hp : 0 < p) (hj : j ≤ e) :
    reverseDigits p (e + 1) a / p ^ j =
      p ^ (e - j) * (a % p) + reverseDigits p e (a / p) / p ^ j := by
  have he : p ^ e = p ^ j * p ^ (e - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le hj]
  rw [reverseDigits, he, Nat.mul_assoc,
    Nat.add_comm (p ^ j * (p ^ (e - j) * (a % p))),
    Nat.add_mul_div_left _ _ (Nat.pow_pos hp)]
  exact Nat.add_comm ..

/-- The block-rank upper bound in the proof of §2. For a carry in the
first digit, the remaining rank is smaller than one whole block. Without
a carry, the higher digits are the cyclic sum in the smaller modulus. -/
theorem reverseDigits_div_add_le {p : ℕ} (hp : 0 < p) (e j a b : ℕ) (hj : j ≤ e) :
    reverseDigits p e ((a + b) % p ^ e) / p ^ j ≤
      reverseDigits p e a / p ^ j + reverseDigits p e b / p ^ j := by
  induction e generalizing j a b with
  | zero => simp [reverseDigits]
  | succ e ih =>
    by_cases hje : j ≤ e
    · let c := (a + b) % p ^ (e + 1)
      have hmod : c % p = (a % p + b % p) % p := by
        dsimp [c]
        rw [Nat.mod_mod_of_dvd _ (by rw [Nat.pow_succ]; exact dvd_mul_left p _), Nat.add_mod]
      simp only [reverseDigits_succ_div hp hje]
      change p ^ (e - j) * (c % p) + reverseDigits p e (c / p) / p ^ j ≤
        (p ^ (e - j) * (a % p) + reverseDigits p e (a / p) / p ^ j) +
          (p ^ (e - j) * (b % p) + reverseDigits p e (b / p) / p ^ j)
      by_cases hcarry : p ≤ a % p + b % p
      · have htail : reverseDigits p e (c / p) / p ^ j < p ^ (e - j) := by
          apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp)).mpr
          rw [← Nat.pow_add, Nat.sub_add_cancel hje]
          exact reverseDigits_lt hp _ _
        have hcarry' : c % p + 1 ≤ a % p + b % p :=
          (Nat.mod_lt _ hp : c % p < p).trans_le hcarry
        calc
          _ ≤ p ^ (e - j) * (c % p + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ p ^ (e - j) * (a % p + b % p) := Nat.mul_le_mul_left _ hcarry'
          _ ≤ _ := by
            rw [Nat.mul_add]
            exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · have hnc := lt_of_not_ge hcarry
        have hdiv : c / p = (a / p + b / p) % p ^ e := by
          dsimp [c]
          rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mod_mul_right_div_self,
            Nat.add_div_eq_of_add_mod_lt hnc]
        rw [hmod, Nat.mod_eq_of_lt hnc, hdiv, Nat.mul_add]
        have ht := ih j (a / p) (b / p) hje
        omega
    · have hj' : j = e + 1 := by omega
      rw [hj', Nat.div_eq_of_lt (reverseDigits_lt hp _ _)]
      exact Nat.zero_le _

/-- The inclusion needed for additive compression, measured against any
one of the Kneser ceiling bounds. -/
theorem reverseDigits_add_lt_ceiling_bound {p : ℕ} (hp : 0 < p) {e j a b u v : ℕ}
    (hj : j ≤ e) (ha : reverseDigits p e a < u) (hb : reverseDigits p e b < v) :
    reverseDigits p e ((a + b) % p ^ e) < p ^ j * (u ⌈/⌉ p ^ j + v ⌈/⌉ p ^ j - 1) := by
  have hp' : 0 < p ^ j := Nat.pow_pos hp
  have hu : u ≤ p ^ j * (u ⌈/⌉ p ^ j) := (ceilDiv_le_iff_le_mul hp').mp le_rfl
  have hv : v ≤ p ^ j * (v ⌈/⌉ p ^ j) := (ceilDiv_le_iff_le_mul hp').mp le_rfl
  have hau : reverseDigits p e a / p ^ j < u ⌈/⌉ p ^ j :=
    (Nat.div_lt_iff_lt_mul hp').mpr (by rw [Nat.mul_comm]; exact ha.trans_le hu)
  have hbv : reverseDigits p e b / p ^ j < v ⌈/⌉ p ^ j :=
    (Nat.div_lt_iff_lt_mul hp').mpr (by rw [Nat.mul_comm]; exact hb.trans_le hv)
  have h := reverseDigits_div_add_le hp e j a b hj
  rw [Nat.mul_comm (p ^ j)]
  apply (Nat.div_lt_iff_lt_mul hp').mp
  omega

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.digitRank_lt_of_mod_lt
#print axioms Erdos361.Final.UnitST.reverseDigits_add_lt_ceiling_bound
