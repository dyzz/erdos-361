module
public import CoreJiaR7Bridge

@[expose] public section


/-!
# Round 7 W* classification, restricted to cyclic groups (2026-11-12)

Same induction as `CoreJiaR7.classify_of_obligations`, with every group quantifier restricted
to `IsAddCyclic`. Quotients of cyclic groups are cyclic (`isAddCyclic_of_surjective`), and the
actual grade lift `ZMod q × ZMod ℓ` is cyclic because the model contract has `gcd(q,ℓ)=1`
(`ZMod.chineseRemainder`). This lets the stable / large / active-seven fields consume the
cyclic B5 bound (`corejia-cyclic-gap-audit-20261112`) instead of all-group B5.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final

namespace CoreJiaR7

/-- `R7Obligations` with the kernel fields restricted to cyclic `G` (`active5` too since
2026-11-12 round 2, so that it can be fed by the cyclic extension). -/
structure R7ObligationsCyc : Prop where
  stable : ∀ (p : ℕ), (p = 5 ∨ p = 7) → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
    Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ), WStar d →
    InMul p ν → relSup ν d = relSup (π ν) d
  large : ∀ (p : ℕ), p.Prime → 11 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
    Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ), WStar d →
    relSup ν d = relSup (π ν) d
  active5 : ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G →
    Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G) (d : ℝ), WStar d → ¬ InMul 5 ν → relSup ν d = P5 d ∧ ordinarySup ν d = P5 d
  active7 : ∀ (G : Type) [AddCommGroup G] [Fintype G] (b : ℕ), IsAddCyclic G →
    Fintype.card G = 7 ^ b →
    ∀ (ν : G) (d : ℝ), WStar d → ¬ InMul 7 ν → relSup ν d = P7 d ∧ ordinarySup ν d = P7 d
  trivial : ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = 1 →
    ∀ (ν : G) (d : ℝ), WStar d → relSup ν d = 1 / 10 ∧ ordinarySup ν d = 1 / 10



theorem isAddCyclic_of_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H] [IsAddCyclic G]
    (π : G →+ H) (hπ : Function.Surjective π) : IsAddCyclic H :=
  isAddCyclic_of_surjective π hπ

theorem isAddCyclic_zmod_prod {q ℓ : ℕ} (h : Nat.Coprime q ℓ) : IsAddCyclic (ZMod q × ZMod ℓ) :=
  isAddCyclic_of_surjective (ZMod.chineseRemainder h) (ZMod.chineseRemainder h).surjective






end CoreJiaR7

