module
public import CoreJia.Contract
public import Shortcut.W8LOW.Low.RowsH

@[expose] public section


/-! # W8LOW: the class layer at the grade lift of a model (lem:cj-gradelift)

`lift X (g, j) = D_{j}(g)` on `G = ℤ/q × ℤ/ℓ` (the same family as W8RED's `Shortcut.W8.gradeLift` with
`n + 1 = ℓ`; to be identified at integration). It is target-admissible with target `ν = (η, -1)`
(`lift_admissible`); a first clock `(a, ρ)` of the model gives `Clock (lift X) ν (ρ,0) a d` (`lift_clock`), so all
of `Low.Class`, `Low.Rows`, `Low.RowsH`, `Low.IndexRank`, `Low.PrefixRank` apply at the model level. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open CoreJia Erdos361.Final Erdos361.W0Contract

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- the grade lift `Ω_{(g,j)} = D_j(g)` -/
def lift (X : Model q ℓ) : ZMod q × ZMod ℓ → Set ℝ := fun x => X.layers x.2.val x.1

theorem val_le_pred (i : ZMod ℓ) : i.val ≤ ℓ - 1 := by
  have := ZMod.val_lt i; omega

theorem val_neg_one' (X : Model q ℓ) : (-1 : ZMod ℓ).val = ℓ - 1 := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := X.large; omega⟩
  subst hn
  simpa using ZMod.val_neg_one n

/-- **lem:cj-gradelift** (admissibility) -/
theorem lift_admissible (X : Model q ℓ) : TargetAdmissible (lift X) (X.eta, -1) where
  nonnegative := fun x t ht => X.valid.nonnegative _ (val_le_pred x.2) _ _ ht
  closed := fun x => X.valid.closed _ (val_le_pred x.2) _
  origin := by
    show (0 : ℝ) ∈ X.layers (0 : ZMod ℓ).val 0
    rw [ZMod.val_zero]; exact X.valid.origin
  additive := by
    rintro ⟨g, i⟩ ⟨h, j⟩ s t hs ht
    have key := X.valid.additive _ _ (val_le_pred i) (val_le_pred j) _ _ _ _ hs ht
    show s + t ∈ X.layers (i + j).val (g + h)
    rw [ZMod.val_add]
    by_cases hc : i.val + j.val ≤ ℓ - 1
    · rw [Nat.mod_eq_of_lt (by have := NeZero.pos ℓ; omega)]
      rwa [min_eq_left hc] at key
    · have hc' : ℓ - 1 ≤ i.val + j.val := by omega
      rw [min_eq_right hc'] at key
      have hlt : (i.val + j.val) % ℓ ≤ ℓ - 1 := by
        have := Nat.mod_lt (i.val + j.val) (NeZero.pos ℓ); omega
      exact X.valid.nested _ _ hlt le_rfl _ key
  avoids := by
    show (1 : ℝ) ∉ X.layers (-1 : ZMod ℓ).val X.eta
    rw [val_neg_one' X]; exact X.valid.avoids

/-- every lifted fibre lies in the bottom layer -/
theorem lift_sub_bottom (X : Model q ℓ) (x : ZMod q × ZMod ℓ) : lift X x ⊆ X.layers 0 x.1 :=
  X.valid.nested 0 _ (Nat.zero_le _) (val_le_pred x.2) _

/-- a first clock `(a, ρ)` of the model (least positive bottom time, `a ∈ D_0(ρ)`, `a ≤ d`) is a first clock
`(a, (ρ,0))` of the lift -/
theorem lift_clock (X : Model q ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) :
    Clock (lift X) (X.eta, -1) (ρ, 0) a X.d where
  adm := lift_admissible X
  ha := ha
  had := had
  root := by show a ∈ X.layers (0 : ZMod ℓ).val ρ; rw [ZMod.val_zero]; exact hρ
  least := fun x t ht h0 => hleast x.1 t (lift_sub_bottom X x ht) h0

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.lift_admissible
#print axioms Shortcut.W8LOW.Low.lift_clock
