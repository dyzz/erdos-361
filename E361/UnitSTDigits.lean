module
public import UnitSTBuffer

@[expose] public section


set_option autoImplicit false

open Set

namespace Erdos361.Final.UnitST

variable {M A B : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]

/-- The least significant digit case of the carry argument in §3 of
655(A). A carry in this digit forces the entire output fibre to be full.
The cofactor label stays fixed in each of the two source replacements. -/
theorem phase_additive_off_full_of_compression {p : ℕ} [NeZero p]
    (π : A →+ B) (r : B →+ ZMod p) (hsurj : Function.Surjective (r.comp π))
    {Ω : M × A → Set ℝ} {ν : M × A} (hΩ : TargetAdmissible Ω ν)
    (hlow : ∀ g t a b, t ∈ Ω (g, a) → (r (π b)).val < (r (π a)).val → t ∈ Ω (g, b))
    {D : ℕ → M × B → Set ℝ}
    (hground : ∀ x t, t ∈ D 0 x ↔ ∃ a, π a = x.2 ∧ t ∈ Ω (x.1, a))
    (hfull : ∀ x t, t ∈ D (p - 1) x ↔ ∀ a, π a = x.2 → t ∈ Ω (x.1, a)) :
    PhaseAdditiveOffFull (p - 1) D (fun x => (r x.2).val) := by
  intro x y s t hx hy hnotFull
  obtain ⟨a, ha, hsa⟩ := (hground x s).mp hx
  obtain ⟨b, hb, htb⟩ := (hground y t).mp hy
  have hxlt := (r x.2).val_lt
  have hylt := (r y.2).val_lt
  by_cases hcarry : p ≤ (r x.2).val + (r y.2).val
  · exfalso
    apply hnotFull
    apply (hfull _ _).mpr
    intro c hc
    obtain ⟨b', hb'⟩ := hsurj (r x.2 + r y.2)
    change r (π b') = r x.2 + r y.2 at hb'
    have hcb : r (π c) = r x.2 + r y.2 := by
      rw [hc]
      change r (x.2 + y.2) = _
      exact map_add ..
    have hfirst : r (π (c - b')) = 0 := by rw [map_sub, map_sub, hcb, hb', sub_self]
    have hass : (r (π (c - b'))).val < (r (π a)).val := by
      rw [hfirst, ZMod.val_zero, ha]
      omega
    have hbss : (r (π b')).val < (r (π b)).val := by
      rw [hb', hb, ZMod.val_add_of_le hcarry]
      omega
    have hsum := hΩ.additive (x.1, c - b') (y.1, b') s t
      (hlow _ _ _ _ hsa hass) (hlow _ _ _ _ htb hbss)
    simpa only [Prod.mk_add_mk, Prod.fst_add, sub_add_cancel] using hsum
  · have hdigit : (r (x + y).2).val = (r x.2).val + (r y.2).val := by
      change (r (x.2 + y.2)).val = _
      rw [map_add, ZMod.val_add_of_lt (lt_of_not_ge hcarry)]
    simp only [phase, hdigit, Nat.cast_add]
    ring

/-- The compressed-source consumer on the actual product quotient. The
threshold fibres must come from that source and its ordinary projection. -/
theorem layerMass_le_ordinarySup_of_compression [Fintype M] [Fintype B]
    {p : ℕ} [NeZero p] (hp : 1 < p)
    (π : A →+ B) (r : B →+ ZMod p) (hsurj : Function.Surjective (r.comp π))
    {Ω : M × A → Set ℝ} {ν : M × A} (hΩ : TargetAdmissible Ω ν)
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0)
    (hν : (r (π ν.2)).val = p - 1)
    (hlow : ∀ g t a b, t ∈ Ω (g, a) → (r (π b)).val < (r (π a)).val → t ∈ Ω (g, b))
    {D : ℕ → M × B → Set ℝ} (hD : Layered (p - 1) (ν.1, π ν.2) D)
    (hground : ∀ x t, t ∈ D 0 x ↔ ∃ a, π a = x.2 ∧ t ∈ Ω (x.1, a))
    (hfull : ∀ x t, t ∈ D (p - 1) x ↔ ∀ a, π a = x.2 → t ∈ Ω (x.1, a))
    {d : ℝ} (hd : 0 ≤ d) : layerMass (p - 1) D d ≤ ordinarySup (ν.1, π ν.2) d := by
  apply layerMass_le_ordinarySup (m := p - 1) (by omega) hD
    (digit := fun x => (r x.2).val) hν _
    (phase_additive_off_full_of_compression π r hsurj hΩ hlow hground hfull) hd
  intro x hx
  obtain ⟨a, ha, ht⟩ := (hground x 0).mp hx
  have ha₀ : a = 0 := congrArg Prod.snd (hzero (x.1, a) ht)
  rw [← ha, ha₀, map_zero, map_zero, ZMod.val_zero]

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.phase_additive_off_full_of_compression
#print axioms Erdos361.Final.UnitST.layerMass_le_ordinarySup_of_compression
