module
public import Shortcut.W8T.Model.ThirdLarge

@[expose] public section


/-!
# Interface to `prop:cj-lowcut` (W8LOW) and the merge of the windows below `1/3` (`prop:cj-merge`)

* `LowCutII`: the exact input needed for the two rows `Q₀ = 25` of `prop:cj-unirec` (`1/8 < d ≤ 1/6`), stated only
  with W8RED/W8LOW constants; `LowCutII_of_paid` derives it from the paper's form "a half-full subgroup of index
  `≤ 24` implies paid";
* `LowCutI`: `prop:cj-lowcut` (i), `d ≤ 1/8`;
* `below_third`: `LowCutI → LowCutII →` every reduced model with `d < 1/3` is paid, in the shape of the argument
  `hL` of `Shortcut.W8.original_of_reduced_split`.
-/

set_option autoImplicit false

noncomputable section

namespace Shortcut.W8T.Model
open CoreJia Shortcut.W8LOW.Low

/-- `prop:cj-lowcut` (i) -/
def LowCutI : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ] (X : Model q ℓ), Shortcut.W8.Reduced X → X.d ≤ 1 / 8 → X.Paid

/-- the part of `prop:cj-lowcut` (ii) used by the rows `Q₀ = 25`: every half-full index is `≥ 25` -/
def LowCutII : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ] (X : Model q ℓ) (a : ℝ) (ρ : ZMod q), Shortcut.W8.Reduced X → ¬ X.Paid →
    1 / 8 < X.d → X.d ≤ 1 / 6 → 0 < a → a ≤ X.d → a ∈ X.layers 0 ρ →
    (∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) →
    ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H → ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H →
      ∀ y, HalfFull (lift X) a X.d H y → 25 ≤ H.index


/-- the window `1/8 < d ≤ 1/6`, conditional on `LowCutII` -/
theorem window_low (h2 : LowCutII) {q ℓ : ℕ} [NeZero q] [NeZero ℓ] {X : Model q ℓ} (hR : Shortcut.W8.Reduced X)
    (hd1 : 1 / 8 < X.d) (hd2 : X.d ≤ 1 / 6) : X.Paid := by
  by_contra hu
  exact hu (window_low_cond hR hd1.le hd2 fun a ρ R H hσ hν y hy =>
    h2 q ℓ X a ρ hR hu hd1 hd2 R.ha R.had R.root R.least H hσ hν y hy)

/-- **all windows below `1/3`**, conditional only on `prop:cj-lowcut` -/
theorem below_third (h1 : LowCutI) (h2 : LowCutII) :
    ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Shortcut.W8.Reduced X → Shortcut.W8.MinimalBelow q →
      X.d < 1 / 3 → X.Paid := by
  intro q ℓ _ X hR ih hd
  have : NeZero ℓ := ⟨X.prime.ne_zero⟩
  rcases le_or_gt X.d (1 / 8) with h | h
  · exact h1 q ℓ X hR h
  rcases le_or_gt X.d (1 / 6) with h' | h'
  · exact window_low h2 hR h h'
  · exact window_sixth_third hR ih h'.le hd

end Shortcut.W8T.Model
