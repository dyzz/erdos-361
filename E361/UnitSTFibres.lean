module
public import UnitSTDigits

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set
open scoped Pointwise

namespace Erdos361.Final.UnitST
open Erdos361.W0Contract

variable {L p : ℕ} [NeZero L] [NeZero p] [NeZero (L * p)]

def project (L p : ℕ) : ZMod (L * p) →+ ZMod L :=
  (ZMod.castHom (dvd_mul_right L p) (ZMod L)).toAddMonoidHom

omit [NeZero L] [NeZero p] in
private theorem project_val (a : ZMod (L * p)) : (project L p a).val = a.val % L := by
  rw [show project L p a = (a.val : ZMod L) from ZMod.cast_eq_val a, ZMod.val_natCast]

/-- Representatives of the actual kernel fibres. The second coordinate
is the height in the fibre over the first. -/
def fibrePoint (z : ZMod L) (i : ZMod p) : ZMod (L * p) :=
  ((z.val + L * i.val : ℕ) : ZMod (L * p))

omit [NeZero (L * p)] in
private theorem fibrePoint_val (z : ZMod L) (i : ZMod p) :
    (fibrePoint z i).val = z.val + L * i.val := by
  apply ZMod.val_natCast_of_lt
  calc
    z.val + L * i.val < L * (i.val + 1) := by
      rw [Nat.mul_succ]
      rw [Nat.add_comm (L * i.val) L]
      exact Nat.add_lt_add_right z.val_lt _
    _ ≤ L * p := Nat.mul_le_mul_left _ i.val_lt

@[simp] theorem project_fibrePoint (z : ZMod L) (i : ZMod p) :
    project L p (fibrePoint z i) = z := by
  apply ZMod.val_injective L
  rw [project_val, fibrePoint_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt]

omit [NeZero (L * p)] in
theorem fibrePoint_height (z : ZMod L) (i : ZMod p) :
    (fibrePoint z i).val / L = i.val := by
  rw [fibrePoint_val, Nat.add_mul_div_left _ _ (NeZero.pos L),
    Nat.div_eq_of_lt z.val_lt, Nat.zero_add]

theorem fibrePoint_decompose (a : ZMod (L * p)) :
    fibrePoint (project L p a) (a.val / L : ZMod p) = a := by
  apply ZMod.val_injective (L * p)
  have hi : a.val / L < p := (Nat.div_lt_iff_lt_mul (NeZero.pos L)).mpr
    (a.val_lt.trans_eq (Nat.mul_comm L p))
  rw [fibrePoint_val, project_val, ZMod.val_natCast_of_lt hi, Nat.mod_add_div]

def fibreEquiv (L p : ℕ) [NeZero L] [NeZero p] [NeZero (L * p)] :
    ZMod L × ZMod p ≃ ZMod (L * p) where
  toFun x := fibrePoint x.1 x.2
  invFun a := (project L p a, (a.val / L : ZMod p))
  left_inv x := Prod.ext (project_fibrePoint x.1 x.2)
    (by
      change (↑((fibrePoint x.1 x.2).val / L) : ZMod p) = x.2
      rw [fibrePoint_height, ZMod.natCast_zmod_val])
  right_inv := fibrePoint_decompose

omit [NeZero (L * p)] in
private theorem fibrePoint_split (z : ZMod L) (i : ZMod p) :
    fibrePoint z i = fibrePoint z 0 + fibrePoint 0 i := by
  simp [fibrePoint]

omit [NeZero L] in
private theorem fibrePoint_kernel_add (i j : ZMod p) :
    fibrePoint (0 : ZMod L) (i + j) = fibrePoint 0 i + fibrePoint 0 j := by
  have hk : ∀ k : ℕ, fibrePoint (0 : ZMod L) (k : ZMod p) =
      ((L * k : ℕ) : ZMod (L * p)) := by
    intro k
    simp only [fibrePoint, ZMod.val_zero, Nat.zero_add, ZMod.val_natCast]
    apply ZMod.val_injective (L * p)
    simp only [ZMod.val_natCast]
    simp only [Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add, hk, hk, hk, Nat.mul_add,
    Nat.cast_add]

private theorem fibrePoint_add_shift (z w : ZMod L) :
    ∃ k : ZMod p, ∀ i j : ZMod p,
      fibrePoint z i + fibrePoint w j = fibrePoint (z + w) (i + j + k) := by
  let a : ZMod (L * p) := fibrePoint z (0 : ZMod p) + fibrePoint w (0 : ZMod p)
  have ha : project L p a = z + w := by simp [a, map_add]
  let k : ZMod p := (a.val / L : ℕ)
  have h : fibrePoint (z + w) k = a := by rw [← ha]; exact fibrePoint_decompose a
  refine ⟨k, fun i j => ?_⟩
  calc
    _ = a + (fibrePoint 0 i + fibrePoint 0 j) := by
      conv_lhs => rw [fibrePoint_split z i, fibrePoint_split w j]
      dsimp [a]
      abel
    _ = fibrePoint (z + w) k + (fibrePoint 0 i + fibrePoint 0 j) := by rw [h]
    _ = _ := by
      rw [fibrePoint_split (z + w) k, fibrePoint_split (z + w) (i + j + k),
        fibrePoint_kernel_add (i + j) k, fibrePoint_kernel_add i j]
      abel

variable {M : Type*} [AddCommGroup M]

def heightSource (Ω : M × ZMod (L * p) → Set ℝ)
    (y : (M × ZMod L) × ZMod p) : Set ℝ :=
  Ω (y.1.1, fibrePoint y.1.2 y.2)

def projectedLayers (Ω : M × ZMod (L * p) → Set ℝ) (i : ℕ)
    (x : M × ZMod L) : Set ℝ :=
  occupancyLayers (heightSource Ω) i x

omit [AddCommGroup M] in
theorem projectedLayers_ground {Ω : M × ZMod (L * p) → Set ℝ}
    (x : M × ZMod L) (t : ℝ) :
    t ∈ projectedLayers Ω 0 x ↔ ∃ a, project L p a = x.2 ∧ t ∈ Ω (x.1, a) := by
  change 0 < (occupied (heightSource Ω) x t).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨fibrePoint x.2 i, project_fibrePoint _ _,
      (mem_occupied (heightSource Ω) x t i).mp hi⟩
  · rintro ⟨a, ha, ht⟩
    refine ⟨(a.val / L : ℕ), (mem_occupied _ _ _ _).mpr ?_⟩
    change t ∈ Ω (x.1, fibrePoint x.2 (a.val / L : ℕ))
    rwa [← ha, fibrePoint_decompose]

omit [AddCommGroup M] in
theorem projectedLayers_full {Ω : M × ZMod (L * p) → Set ℝ}
    (x : M × ZMod L) (t : ℝ) :
    t ∈ projectedLayers Ω (p - 1) x ↔ ∀ a, project L p a = x.2 → t ∈ Ω (x.1, a) := by
  change p - 1 < (occupied (heightSource Ω) x t).card ↔ _
  constructor
  · intro hc a ha
    have hf : occupied (heightSource Ω) x t = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [ZMod.card]
      have h := Finset.card_le_univ (occupied (heightSource Ω) x t)
      rw [ZMod.card] at h
      have hp := NeZero.pos p
      omega
    have ht := (mem_occupied (heightSource Ω) x t (a.val / L : ℕ)).mp
      (by rw [hf]; exact Finset.mem_univ _)
    change t ∈ Ω (x.1, fibrePoint x.2 (a.val / L : ℕ)) at ht
    rwa [← ha, fibrePoint_decompose] at ht
  · intro h
    have hf : occupied (heightSource Ω) x t = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun i =>
        (mem_occupied _ _ _ _).mpr (h _ (project_fibrePoint _ _)))
    rw [hf, Finset.card_univ, ZMod.card]
    exact Nat.sub_one_lt (NeZero.ne p)

/-- Cauchy–Davenport on the actual translated order-`p` fibres supplies
the capped addition law. The translation in an output fibre does not
affect its cardinality. -/
theorem projectedLayers_admissible {Ω : M × ZMod (L * p) → Set ℝ}
    {ν : M × ZMod (L * p)} (hp : p.Prime) (hΩ : TargetAdmissible Ω ν) :
    Layered (p - 1) (ν.1, project L p ν.2) (projectedLayers Ω) := by
  classical
  refine ⟨?_, fun i _ x => occupancyLayers_closed (fun y => hΩ.closed _) i x, ?_, ?_, ?_, ?_⟩
  · intro i _ g t ht
    have h : i < (occupied (heightSource Ω) g t).card := ht
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
    exact hΩ.nonnegative _ t ((mem_occupied (heightSource Ω) g t z).mp hz)
  · intro i j hij _ g t ht
    exact lt_of_le_of_lt hij ht
  · apply (projectedLayers_ground (0 : M × ZMod L) 0).mpr
    exact ⟨0, map_zero _, hΩ.origin⟩
  · intro i j _ _ g h s t hs ht
    let A := occupied (heightSource Ω) g s
    let B := occupied (heightSource Ω) h t
    let C := occupied (heightSource Ω) (g + h) (s + t)
    have hs' : i < A.card := hs
    have ht' : j < B.card := ht
    obtain ⟨k, hk⟩ := fibrePoint_add_shift (p := p) g.2 h.2
    let shift : ZMod p ↪ ZMod p := ⟨fun i => i + k, fun _ _ h => add_right_cancel h⟩
    have hsub : (A + B).map shift ⊆ C := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨i', hi, j', hj, rfl⟩ := Finset.mem_add.mp hv
      apply (mem_occupied _ _ _ _).mpr
      change s + t ∈ Ω (g.1 + h.1, fibrePoint (g.2 + h.2) (i' + j' + k))
      rw [← hk]
      exact hΩ.additive _ _ _ _ ((mem_occupied (heightSource Ω) g s i').mp hi)
        ((mem_occupied (heightSource Ω) h t j').mp hj)
    have hcd := ZMod.cauchy_davenport hp
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hs')) (Finset.card_pos.mp (Nat.zero_lt_of_lt ht'))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    have hb := hcd.trans hcard
    have hp0 := hp.pos
    change min (i + j) (p - 1) < C.card
    omega
  · intro h
    exact hΩ.avoids ((projectedLayers_full _ _).mp h ν.2 rfl)

omit [AddCommGroup M] in
theorem projectedLayers_mass [Fintype M] {Ω : M × ZMod (L * p) → Set ℝ}
    (hclosed : ∀ x, IsClosed (Ω x)) (d : ℝ) :
    layerMass (p - 1) (projectedLayers Ω) d = prefixMass Ω d := by
  have hp : p - 1 + 1 = p := by have := NeZero.pos p; omega
  have hsum :
      (∑ z : (M × ZMod L) × ZMod p, intervalMass (heightSource Ω z) d) =
        ∑ z : M × ZMod (L * p), intervalMass (Ω z) d :=
    ((Equiv.prodAssoc M (ZMod L) (ZMod p)).trans
      (Equiv.prodCongr (Equiv.refl M) (fibreEquiv L p))).sum_comp
      (fun x => intervalMass (Ω x) d)
  unfold layerMass prefixMass
  rw [hp, ← Finset.sum_div, Finset.sum_comm]
  have hf (x : M × ZMod L) :=
    sum_occupancy_intervalMass (Ω := heightSource Ω) (fun y => hclosed _) x d
  simp_rw [projectedLayers, hf]
  rw [Fintype.sum_prod_type] at hsum
  rw [hsum]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, div_div]
  rw [mul_assoc]

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.projectedLayers_admissible
#print axioms Erdos361.Final.UnitST.projectedLayers_mass
