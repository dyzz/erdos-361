module
public import CRPrimeFibre
public import UnitSTKneser
public import UnitSTOrder

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set
open scoped Pointwise

namespace Erdos361.Final.UnitST
open Erdos361.W0Contract

variable {M : Type*} [AddCommGroup M] {p e : ℕ} [NeZero (p ^ e)]

/-- The order used to compress the pointwise cyclic fibres in 655(A) §2. -/
def cyclicDigitRank (p e : ℕ) [NeZero (p ^ e)] : ZMod (p ^ e) ≃ Fin (p ^ e) :=
  (ZMod.finEquiv (p ^ e)).toEquiv.symm.trans (digitRank p e)

private theorem finEquiv_symm_val {n : ℕ} [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem cyclicDigitRank_val (z : ZMod (p ^ e)) :
    (cyclicDigitRank p e z).val = reverseDigits p e z.val := by
  rw [cyclicDigitRank, Equiv.trans_apply, digitRank_eq_reverseDigits]
  congr 1
  exact finEquiv_symm_val z

theorem val_neg_one {n : ℕ} [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.val_neg_one n

/-- At every time and cofactor label, keep the count of actual labels and
replace the occupied positions by the least-digit-first initial segment. -/
def compress (Ω : M × ZMod (p ^ e) → Set ℝ) (x : M × ZMod (p ^ e)) : Set ℝ :=
  occupancyLayers Ω (cyclicDigitRank p e x.2).val x.1

omit [AddCommGroup M] in
theorem mem_compress {Ω : M × ZMod (p ^ e) → Set ℝ}
    {g : M} {z : ZMod (p ^ e)} {t : ℝ} :
    t ∈ compress Ω (g, z) ↔ reverseDigits p e z.val < (occupied Ω g t).card := by
  change (cyclicDigitRank p e z).val < _ ↔ _
  rw [cyclicDigitRank_val]

theorem compress_admissible {Ω : M × ZMod (p ^ e) → Set ℝ} {ν : M}
    (hp : p.Prime) (hΩ : TargetAdmissible Ω (ν, -1)) :
    TargetAdmissible (compress Ω) (ν, -1) := by
  classical
  refine ⟨?_, fun x => occupancyLayers_closed hΩ.closed _ x.1, ?_, ?_, ?_⟩
  · rintro ⟨g, z⟩ t ht
    have ht' := mem_compress.mp ht
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht')
    exact hΩ.nonnegative (g, k) t ((mem_occupied Ω g t k).mp hk)
  · change (0 : ℝ) ∈ compress Ω (0, 0)
    rw [mem_compress, ZMod.val_zero, reverseDigits_zero]
    exact Finset.card_pos.mpr ⟨0, (mem_occupied Ω 0 0 0).mpr hΩ.origin⟩
  · rintro ⟨g, z⟩ ⟨h, w⟩ s t hs ht
    have hs' := mem_compress.mp hs
    have ht' := mem_compress.mp ht
    have hsub : occupied Ω g s + occupied Ω h t ⊆ occupied Ω (g + h) (s + t) := by
      intro k hk
      obtain ⟨z', hz', w', hw', rfl⟩ := Finset.mem_add.mp hk
      exact (mem_occupied Ω _ _ _).mpr
        (hΩ.additive (g, z') (h, w') s t
          ((mem_occupied Ω g s z').mp hz') ((mem_occupied Ω h t w').mp hw'))
    obtain ⟨j, hj, hcard⟩ := primePower_kneser_ceiling hp (occupied Ω g s) (occupied Ω h t)
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hs')) (Finset.card_pos.mp (Nat.zero_lt_of_lt ht'))
    change s + t ∈ compress Ω (g + h, z + w)
    rw [mem_compress, ZMod.val_add]
    exact (reverseDigits_add_lt_ceiling_bound hp.pos hj hs' ht').trans_le
      (hcard.trans (Finset.card_le_card hsub))
  · intro ht
    have hr := mem_compress.mp ht
    rw [val_neg_one, reverseDigits_last hp.pos] at hr
    have hproper : occupied Ω ν 1 ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr (fun h => hΩ.avoids
        ((mem_occupied Ω ν 1 (-1)).mp (by rw [h]; exact Finset.mem_univ _)))
    have hcard := Finset.card_lt_card hproper
    rw [Finset.card_univ, ZMod.card] at hcard
    omega

omit [AddCommGroup M] in
theorem compress_mass [Fintype M] {Ω : M × ZMod (p ^ e) → Set ℝ}
    (hclosed : ∀ x, IsClosed (Ω x)) (d : ℝ) :
    prefixMass (compress Ω) d = prefixMass Ω d := by
  have hf (g : M) :
      (∑ z : ZMod (p ^ e), intervalMass (compress Ω (g, z)) d) =
        ∑ z : ZMod (p ^ e), intervalMass (Ω (g, z)) d := by
    calc
      _ = ∑ i : Fin (p ^ e), intervalMass (occupancyLayers Ω i.val g) d :=
        (cyclicDigitRank p e).sum_comp (fun i => intervalMass (occupancyLayers Ω i.val g) d)
      _ = ∑ i ∈ Finset.range (p ^ e), intervalMass (occupancyLayers Ω i g) d :=
        Fin.sum_univ_eq_sum_range (fun i => intervalMass (occupancyLayers Ω i g) d) _
      _ = _ := sum_occupancy_intervalMass hclosed g d
  rw [prefixMass, prefixMass, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hf]

omit [AddCommGroup M] [NeZero (p ^ e)] in
theorem compress_lower_digit {Ω : M × ZMod (p ^ (e + 1)) → Set ℝ}
    [NeZero (p ^ (e + 1))] {g : M} {t : ℝ} {a b : ZMod (p ^ (e + 1))}
    (ht : t ∈ compress Ω (g, a)) (hb : b.val % p < a.val % p) :
    t ∈ compress Ω (g, b) := by
  change (cyclicDigitRank p (e + 1) b).val < (occupied Ω g t).card
  apply lt_trans _ ht
  apply digitRank_lt_of_mod_lt
  change ((ZMod.finEquiv (p ^ (e + 1))).symm b).val % p <
    ((ZMod.finEquiv (p ^ (e + 1))).symm a).val % p
  rwa [finEquiv_symm_val, finEquiv_symm_val]

theorem compress_trivial_zero {Ω : M × ZMod (p ^ e) → Set ℝ}
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0) (x : M × ZMod (p ^ e))
    (hx : (0 : ℝ) ∈ compress Ω x) : x = 0 := by
  classical
  obtain ⟨g, z⟩ := x
  have hx' := mem_compress.mp hx
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hx')
  have hg : g = 0 := congrArg Prod.fst (hzero (g, k) ((mem_occupied Ω g 0 k).mp hk))
  have hsub : occupied Ω g 0 ⊆ {0} := by
    intro w hw
    exact Finset.mem_singleton.mpr
      (congrArg Prod.snd (hzero (g, w) ((mem_occupied Ω g 0 w).mp hw)))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  have hz : (cyclicDigitRank p e z).val = 0 := by rw [cyclicDigitRank_val]; omega
  have h₀ : (cyclicDigitRank p e 0).val = 0 := by
    rw [cyclicDigitRank_val, ZMod.val_zero, reverseDigits_zero]
  exact Prod.ext hg ((cyclicDigitRank p e).injective (Fin.ext (hz.trans h₀.symm)))

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.compress_admissible
#print axioms Erdos361.Final.UnitST.compress_mass
#print axioms Erdos361.Final.UnitST.compress_trivial_zero
