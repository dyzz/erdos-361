module
public import Erdos361.Paper.Abelian
public import Erdos361.Paper.Selection

@[expose] public section

/-!
# Direct products and the layered bound

In an abelian group a subgroup missing a sum misses at least one summand.
Pulling back along the corresponding inclusion can only decrease its index.
For a prime obstruction, divisibility is checked in each coordinate.
These two observations, applied to the finite abelian extremal theorem, give
an exact product formula.  The cyclic layer coordinate need not have prime
order or order coprime to the other factor.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul)

namespace Erdos361.Paper
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {d : ℝ}

private theorem index_pullback (f : G →+ H) (J : AddSubgroup H) {a : G}
    (ha : f a ∉ J) (hd : 0 ≤ d) : d / (J.index : ℝ) ≤ ordinarySup a d := by
  have hdv : (J.comap f).index ∣ J.index := by
    rw [J.index_comap f]
    exact J.relIndex_dvd_index_of_normal _
  have hle := Nat.le_of_dvd (AddSubgroup.index_pos (H := J)) hdv
  have hpos : 0 < (J.comap f).index := AddSubgroup.index_pos
  exact (div_le_div_of_nonneg_left hd (by exact_mod_cast hpos) (by exact_mod_cast hle)).trans
    (Shortcut.W8UP.index_le_ordinarySup (J.comap f) (ν := a) ha hd)

/-- Ordinary capacity carries finite binary products to maxima. -/
theorem ordinarySup_prod (a : G) (b : H) (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup (a,b) d = max (ordinarySup a d) (ordinarySup b d) := by
  refine le_antisymm ?_ (max_le
    (CoreJia.Ordinary.ordinarySup_le_comap (AddMonoidHom.fst G H) Prod.fst_surjective (a,b) hd.le)
    (CoreJia.Ordinary.ordinarySup_le_comap (AddMonoidHom.snd G H) Prod.snd_surjective (a,b) hd.le))
  rw [ordinarySup_eq_budget (a,b) hd hd2]
  refine max_le ((CoreJia.Ordinary.envelope_le_ordinarySup a hd.le).trans (le_max_left _ _))
    (Real.sSup_le ?_ ((CoreJia.Ordinary.ordinarySup_nonneg a hd.le).trans (le_max_left _ _)))
  rintro x (⟨J, hJ, rfl⟩ | ⟨p, hp, -, h, rfl⟩)
  · by_cases ha : (a, (0 : H)) ∈ J
    · have hb : ((0 : G), b) ∉ J := fun hb => hJ (by simpa using J.add_mem ha hb)
      exact (index_pullback (AddMonoidHom.inr G H) J (a := b) hb hd.le).trans (le_max_right _ _)
    · exact (index_pullback (AddMonoidHom.inl G H) J (a := a) ha hd.le).trans (le_max_left _ _)
  · have hd1 : d ≤ 1 := hd2.trans (by norm_num)
    by_cases ha : InMul p a
    · have hb : ¬ InMul p b := by
        rintro ⟨v, hv⟩
        obtain ⟨u, hu⟩ := ha
        exact h ⟨(u,v), Prod.ext hu hv⟩
      exact (stair_le_ordinarySup hp hb hd.le hd1).trans (le_max_right _ _)
    · exact (stair_le_ordinarySup hp ha hd.le hd1).trans (le_max_left _ _)

/-- The least prime factor controls every index and prime in the cyclic budget.
Reduction modulo that factor witnesses the reverse inequality. -/
theorem ordinarySup_negOne (m : ℕ) [NeZero m] (hm : 2 ≤ m) (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup (-1 : ZMod m) d = max (envelope d) (stair m.minFac d) := by
  have hp := Nat.minFac_prime (n := m) (by omega)
  have hd1 : d ≤ 1 := hd2.trans (by norm_num)
  have miss : ¬ InMul m.minFac (-1 : ZMod m) := by
    have : Fact (1 < m.minFac) := ⟨hp.one_lt⟩
    rintro ⟨x, hx⟩
    have h := congrArg (ZMod.castHom (Nat.minFac_dvd m) (ZMod m.minFac)) hx
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_neg, map_one] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  refine le_antisymm ?_ (max_le (CoreJia.Ordinary.envelope_le_ordinarySup _ hd.le)
      (stair_le_ordinarySup hp miss hd.le hd1))
  rw [ordinarySup_eq_budget _ hd hd2]
  refine max_le (le_max_left _ _) (Real.sSup_le ?_ ((Erdos361.W0Foundations.envelope_nonneg d).trans (le_max_left _ _)))
  rintro x (⟨J, hJ, rfl⟩ | ⟨p, hpr, hpm, -, rfl⟩)
  · have ht : J ≠ ⊤ := fun ht => hJ (by rw [ht]; trivial)
    have hi : 2 ≤ J.index := J.one_lt_index_of_ne_top ht
    have hj : J.index ∣ m := by simpa [Nat.card_eq_fintype_card, ZMod.card] using J.index_dvd_card
    exact ((div_le_stair hi hd.le).trans (stair_anti hp.two_le
      (Nat.minFac_le_of_dvd hi hj) hd1)).trans (le_max_right _ _)
  · rw [ZMod.card] at hpm
    exact (stair_anti hp.two_le (Nat.minFac_le_of_dvd hpr.two_le hpm) hd1).trans (le_max_right _ _)

/-- Exact value in the group into which one lifts a layered family. -/
theorem ordinarySup_grade (a : G) (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup (a, (-1 : ZMod m)) d = max (stair m.minFac d) (ordinarySup a d) := by
  rw [ordinarySup_prod a _ hd hd2, ordinarySup_negOne m hm hd hd2, ← max_assoc,
    max_eq_left (CoreJia.Ordinary.envelope_le_ordinarySup a hd.le), max_comm]

/-- The original layer bound extends to arbitrary finite abelian labels and
all layer counts at least two, using the least prime factor in the composite case. -/
theorem layered_minFac {a : G} {m : ℕ} (hm : 2 ≤ m) {D : ℕ → G → Set ℝ}
    (hD : Layered (m-1) a D) (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    layerMass (m-1) D d ≤ max (stair m.minFac d) (ordinarySup a d) := by
  have hi : 2 ≤ m - 1 + 1 := by omega
  have h := (CoreJiaR7.layerMass_le_ordinarySup hD hd.le).trans_eq
    (ordinarySup_grade a (m-1+1) hi hd hd2)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h

end Erdos361.Paper

/-- Original CoreJia interface. Neither coprimality nor the lower cutoff seven
is needed once the layer coordinate has prime order. -/
theorem Shortcut.W8ASM.original : Erdos361.Final.CoreJia := by
  intro q p _ hp _ _ a D hD d hd hd2
  simpa only [hp.minFac_eq] using Erdos361.Paper.layered_minFac hp.two_le hD hd hd2

end
