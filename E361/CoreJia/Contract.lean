module

public import Erdos361Final.Models

@[expose] public section





noncomputable section
open Set
open scoped BigOperators
namespace CoreJia
open Erdos361.Final Erdos361.W0Contract

/-- A single original object and scoring cutoff; no new regularity assumptions. -/
structure Model (q ℓ : ℕ) [NeZero q] where
  prime : ℓ.Prime
  large : 7 ≤ ℓ
  coprime : Nat.Coprime q ℓ
  eta : ZMod q
  layers : ℕ → ZMod q → Set ℝ
  valid : Layered (ℓ - 1) eta layers
  d : ℝ
  positive : 0 < d
  half : d ≤ 1 / 2

variable {q ℓ : ℕ} [NeZero q]
namespace Model
def score (X : Model q ℓ) (x : ℝ) : ℝ := layerMass (ℓ - 1) X.layers x
def ordinary (X : Model q ℓ) : ℝ := ordinarySup X.eta X.d
def bound (X : Model q ℓ) : ℝ := max (stair ℓ X.d) X.ordinary
def Paid (X : Model q ℓ) : Prop := X.score X.d ≤ X.bound
def topMass (X : Model q ℓ) : ℝ := prefixMass (X.layers (ℓ - 1)) X.d
def bottomMass (X : Model q ℓ) : ℝ := prefixMass (X.layers 0) X.d
end Model
def AllPaid : Prop := ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), X.Paid

/-- Packaging equivalence to the already existing original contract. -/
theorem allPaid_iff_original : AllPaid ↔ Erdos361.Final.CoreJia := by
  constructor
  · intro h q ℓ inst hp hl hc eta D hD d hd hd2
    exact h q ℓ ⟨hp, hl, hc, eta, D, hD, d, hd, hd2⟩
  · intro h q ℓ inst X
    exact h q ℓ X.prime X.large X.coprime X.eta X.layers X.valid X.d X.positive X.half

end CoreJia
