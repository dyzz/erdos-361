module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section


/-!
The target statement, NOT a proof of W0. No placeholder theorem, axiom or sorry.
Finite labels are represented by separate real fibers; closedness is fiberwise,
equivalent to product closedness with the discrete topology on a finite group.
The integer k in gamma starts at 0 and represents the paper's index k+1.
Review the definitions before accepting any future theorem `W0 Q`.
-/
noncomputable section
open MeasureTheory

namespace Erdos361.W0Contract

def intervalMass (A : Set ℝ) (d : ℝ) : ℝ :=
  (volume (A ∩ Set.Icc 0 d)).toReal

def gamma (k : ℕ) : Set ℝ :=
  ⋃ j : ℕ, Set.Ioo (((j : ℝ) + 1) / ((k : ℝ) + 2))
    (((j : ℝ) + 1) / ((k : ℝ) + 1))

def envelope (d : ℝ) : ℝ :=
  sSup (Set.range (fun k : ℕ => intervalMass (gamma k) d))

def prefixMass {Q : Type*} [Fintype Q] (Ω : Q → Set ℝ) (d : ℝ) : ℝ :=
  (∑ g : Q, intervalMass (Ω g) d) / (Fintype.card Q : ℝ)

structure Admissible {Q : Type*} [AddCommGroup Q] (Ω : Q → Set ℝ) : Prop where
  nonnegative : ∀ g t, t ∈ Ω g → 0 ≤ t
  closed : ∀ g, IsClosed (Ω g)
  origin : (0 : ℝ) ∈ Ω 0
  additive : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h)
  avoids : (1 : ℝ) ∉ Ω 0

/-- The desired all-finite-abelian-group W0 assertion. Not yet proved. -/
def W0 (Q : Type*) [Fintype Q] [AddCommGroup Q] : Prop :=
  ∀ Ω : Q → Set ℝ, Admissible Ω →
    ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → prefixMass Ω d ≤ envelope d

end Erdos361.W0Contract
