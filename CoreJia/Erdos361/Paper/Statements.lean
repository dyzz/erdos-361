module
public import Erdos361.Paper.Defs

@[expose] public section


/-!
# Statements of the paper's main results (E361_Unified §§3–12)

Every result is a `def … : Prop`; nothing is asserted here.  As in the paper, the groups are
arbitrary finite abelian groups (in `Type`).
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted (L V)

namespace Erdos361.Paper

/-! ## §5 -/

/-- §5, the zero-target theorem (all finite abelian label groups): `F(d) ≤ S(d)`. -/
def ZeroTarget : Prop :=
  ∀ (Q : Type) [Fintype Q] [AddCommGroup Q], W0 Q

/-! ## §6 -/

/-- §6, the relative bound on the trivial group: `F(d) + T(d) ≤ 2 S(d)`. -/
def ScalarRelative : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → relSup (0 : Unit) d ≤ envelope d

/-! ## §§7–8 -/

open scoped Classical in
/-- §§7–8: a kernel of prime order `p ≥ 5` in the upper window, orders prime to 6. -/
def UpperKernel : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), Function.Surjective π →
    Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ),
    1 / 3 ≤ d → d ≤ 1 / 2 →
    relSup ν d ≤ max (relSup (π ν) d) (if InMul p ν then envelope d else stair p d)

/-! ## §9 -/

/-- §9, ordinary families in the upper window. -/
def UpperOrdinary : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∀ (ν : G) (d B : ℝ),
    1 / 3 ≤ d → d ≤ 1 / 2 → Pays ν d B →
    ∀ Ω : G → Set ℝ, TargetAdmissible Ω ν → prefixMass Ω d ≤ B

/-- §9, the relative capacity in the upper window for `ν ∈ 6G`. -/
def UpperRelative : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∀ (ν : G) (d B : ℝ),
    1 / 3 ≤ d → d ≤ 1 / 2 → Pays ν d B → InMul 6 ν → relSup ν d ≤ max B (d / 2 - 1 / 9)

/-! ## §§10–12 -/

/-- §10, the main induction: `R⁺_G(ν;d) ≤ B_G(ν;d)` for `0 < d < 1/3`. -/
def LowRelative : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∀ (ν : G) (d B : ℝ),
    0 < d → d < 1 / 3 → Pays ν d B → relSup ν d ≤ B

/-- One kernel step of the induction of §10 for the primes satisfying `P`: the bound passes from
the quotient `H` to `G`. -/
def LowKernel (P : ℕ → Prop) : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (π : G →+ H),
    Function.Surjective π → (Nat.card π.ker).Prime → P (Nat.card π.ker) →
    ∀ (ν : G) (d B : ℝ), 0 < d → d < 1 / 3 → Pays ν d B → relSup (π ν) d ≤ B → relSup ν d ≤ B

/-- §10, the kernel of order 2.  It uses the upper window for the half target at cutoff `2d` or
`1 - 2d`, and the induction hypothesis on the quotient at cutoff `2d < 1/3`. -/
def LowKernelTwo : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (π : G →+ H),
    Function.Surjective π → Nat.card π.ker = 2 →
    (∀ (θ : H) (d B : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → Pays θ d B → InMul 6 θ →
      relSup θ d ≤ max B (d / 2 - 1 / 9)) →
    (∀ (θ : H) (d B : ℝ), 0 < d → d < 1 / 3 → Pays θ d B → relSup θ d ≤ B) →
    ∀ (ν : G) (d B : ℝ), 0 < d → d < 1 / 3 → Pays ν d B → relSup ν d ≤ B

/-- §10, the kernel of order 3. -/
def LowKernelThree : Prop := LowKernel (· = 3)

/-- §12, kernels of order 5 and 7. -/
def LowKernelFiveSeven : Prop := LowKernel (fun p => p = 5 ∨ p = 7)

/-- §11, kernels of prime order at least 11. -/
def LowKernelLarge : Prop := LowKernel (11 ≤ ·)

/-! ## The rows: geometric input of §§7–12 -/

/-- A failure of the bound `B` for the source `M` produces the normalised rows.  The labels of the
bottom layer up to `d` are assumed to generate the quotient. -/
def RowsOfFailure : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (π : G →+ H),
    Function.Surjective π → (Nat.card π.ker).Prime →
    ∀ (ν : G) (d B : ℝ), 0 < d → d ≤ 1 / 2 → envelope d ≤ B →
    (¬ InMul (Nat.card π.ker) ν → stair (Nat.card π.ker) d ≤ B) → relSup (π ν) d ≤ B →
    ∀ M : G → Set ℝ, RelSource M → 0 < prefixMass (safe M ν) d →
      2 * B < prefixMass M d + prefixMass (safe M ν) d →
      Shortcut.W8UP.labels (CoreJiaR7Counted.layer π M 0) d = ⊤ →
      ∃ β : ℕ → ℝ, Rows (Nat.card π.ker) (1 / d) (2 * B / d) (InMul (Nat.card π.ker) ν)
        (fun i => L π M d i / d) (fun i => V π M ν d i / d) β

/-- The extra rows of the upper window, for orders prime to 6. -/
def UpperRowsOfFailure : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (π : G →+ H),
    Function.Surjective π → (Nat.card π.ker).Prime → Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G) (d B : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → envelope d ≤ B →
    (¬ InMul (Nat.card π.ker) ν → stair (Nat.card π.ker) d ≤ B) → relSup (π ν) d ≤ B →
    ∀ M : G → Set ℝ, RelSource M → 0 < prefixMass (safe M ν) d →
      2 * B < prefixMass M d + prefixMass (safe M ν) d →
      ∃ β : ℕ → ℝ, UpperRows (Nat.card π.ker) (1 / d) (2 * B / d) (InMul (Nat.card π.ker) ν)
        (fun i => L π M d i / d) (fun i => V π M ν d i / d) β

/-- The extra rows below the upper window. -/
def LowRowsOfFailure : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (π : G →+ H),
    Function.Surjective π → (Nat.card π.ker).Prime →
    ∀ (ν : G) (d B : ℝ), 0 < d → d < 1 / 3 → Pays ν d B → relSup (π ν) d ≤ B →
    ∀ M : G → Set ℝ, RelSource M → 0 < prefixMass (safe M ν) d →
      2 * B < prefixMass M d + prefixMass (safe M ν) d →
      ∃ β : ℕ → ℝ, LowRows (Nat.card π.ker) (1 / d) (2 * B / d) (InMul (Nat.card π.ker) ν)
        (fun i => L π M d i / d) (fun i => V π M ν d i / d) β

/-! ## The rows: numerical output of §§7–12 -/

/-- §§7–8, numerical part. -/
def UpperCount : Prop :=
  ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ), UpperRows p r W A l v β →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W

/-- §§10–12, numerical part, for the primes satisfying `P`. -/
def LowCount (P : ℕ → Prop) : Prop :=
  ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ), P p → LowRows p r W A l v β →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W

end Erdos361.Paper
end
