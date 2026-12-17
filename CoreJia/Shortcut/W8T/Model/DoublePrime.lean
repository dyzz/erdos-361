module
public import Shortcut.W8T.Model.Setup
public import Shortcut.W8T.Model.DoublePrimeCore

@[expose] public section


/-!
# `lem:cj-doubleprime` (double prime indices) at model level

For an unpaid model with the clauses `RC` of a reduced counterexample and `d ≤ 1/3`, no subgroup `H ∋ σ`, `ν ∉ H` of
index `14, 22` is half-full. (The paper's minimality hypothesis is not needed: merging two classes would give a
half-full subgroup of prime index `p`, excluded by `lem:cj-primeidx`.) If the index is `2p`, then `ℓ = p`: the target is
nonzero in the quotient of order `p`, which for `p ≠ ℓ` contradicts the prime condition.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.W8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem sum_range_shift (d m : ℝ) (j : ℕ) :
    ∑ i ∈ range j, (d - (i : ℝ) / m) = j * d - j * ((j : ℝ) - 1) / 2 / m := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- the prime stair in units of `d`: `ℓB ≥ j - j(j-1)h/(2(ℓ-1))` -/
theorem B_stair (X : Model q ℓ) {j : ℕ} (hj : j < ℓ) :
    (j : ℝ) - j * (j - 1) * (1 / X.d) / (2 * (ℓ - 1)) ≤ ℓ * (X.bound / X.d) := by
  have hd := X.positive
  have hℓ5 := X.large
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < ℓ := by exact_mod_cast (by omega : 1 < ℓ)
    linarith
  have h := (stair_ge ℓ j (by omega) (by omega) X.d).trans (stair_le_bound X)
  have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc, sum_range_shift, div_le_iff₀ hℓ0] at h
  rw [show (ℓ : ℝ) * (X.bound / X.d) = X.bound * ℓ / X.d by ring, le_div_iff₀ hd]
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- **lem:cj-doubleprime** (8.180), model level -/
theorem doubleprime {X : Model q ℓ} {a : ℝ} {ρ : ZMod q} (R : RC X a ρ) (hd3 : X.d ≤ 1 / 3) {p : ℕ}
    (hp : p = 7 ∨ p = 11) (H : AddSubgroup (ZMod q × ZMod ℓ))
    (hσH : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H) (hνH : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (hidx : H.index = 2 * p)
    (y : (ZMod q × ZMod ℓ) ⧸ H) : ¬ HalfFull (lift X) a X.d H y := by
  intro hy
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hp2 : p % 2 = 1 := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨_, ⟨e⟩⟩ := exists_coord X H hidx
  set c := e (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H) with hcdef
  have hc0 : c ≠ 0 := coord_ne_zero e hνH
  have hc2 : 2 ∣ c.val := R.dvd_small hd3 H e 2 ⟨p, rfl⟩ (by norm_num)
  have hcp : ¬ p ∣ c.val := by
    intro h
    have h2p : 2 * p ∣ c.val := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_two hpp).2 (by omega)) hc2 h
    have := Nat.eq_zero_of_dvd_of_lt h2p (ZMod.val_lt c)
    exact hc0 ((ZMod.val_eq_zero c).1 this)
  -- `p = ℓ`
  have hpl : ℓ = p := by
    have hK : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ (psi e p ⟨2, by ring⟩).ker := by
      rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hcp
    have hi := psi_index e p ⟨2, by ring⟩
    by_contra hne
    refine no_sqfree X R.div _ hK ?_ (by rw [hi]; exact prime_sqfree hpp)
    rw [hi]
    intro h
    rcases (Nat.dvd_prime hpp).1 h with h1 | h1
    · have := X.large; omega
    · exact hne h1
  have C := R.clock
  obtain ⟨K, L, T⟩ := trows C (lift_hz X R.z0) hσH hd3 e
  have hZ : (halfZ (lift X) a X.d H e).Nonempty := ⟨e y, by simpa [halfZ] using hy⟩
  have hc : c = 2 • ((c.val / 2 : ℕ) : ZMod (2 * p)) := by
    obtain ⟨r, hr⟩ := hc2
    have h1 : ((2 * r : ℕ) : ZMod (2 * p)) = c := by rw [← hr, ZMod.natCast_zmod_val]
    rw [show c.val / 2 = r by omega]
    exact h1.symm.trans (by rw [two_nsmul, Nat.cast_mul, Nat.cast_two]; ring)
  have hinj : ∀ z ∈ halfZ (lift X) a X.d H e, ∀ z' ∈ halfZ (lift X) a X.d H e,
      z.val % p = z'.val % p → z = z' := fun z hz z' hz' h =>
    halfZ_inj C hσH hidx rfl e hcp (fun K hσK hνK hK k => primeidx X R.ha R.had R.root R.top hd3 R.div K hσK hνK
      (hK ▸ hpp) k) hz hz' h
  have hS := doubleprime_scalar hp hc T hZ hinj (B_quarter X hd3) (fun j _ hj => by
    subst hpl; exact B_stair X hj)
  exact absurd hS (not_le.2 (R.score_gt hidx))

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.doubleprime
