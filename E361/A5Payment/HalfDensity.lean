module
public import A5Payment.FirstReflection
public import A5Payment.AnchorOnset

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

private theorem half_from_onset {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) (hx : d/2≤prefixMass (D 0) d)
    (htop : ∀ g t, t∈D 4 g → 1-2*(d-prefixMass (D 0) d)≤t) :
    layerMass 4 D d≤stair 5 d := by
  let e := d-prefixMass (D 0) d
  have he0 : 0≤e := sub_nonneg.mpr (prefixMass_le _ hd.le)
  have hemax : e≤d/2 := by dsimp [e]; linarith
  have hr := actual_hole_rows hD hd.le hdmax (by linarith : 2*e≤d) rfl htop
  have hs := support_rows hD hd hdmax hemax htop
  have href : 1/4≤d → prefixMass (D 1) d≤max (e/2) (d-1/4) := by
    intro hquarter
    exact first_reflection_row hD hquarter hdmax he0 hemax htop
  have hraw := half_arithmetic hd hdmax he0 hemax
    (prefixMass_nonneg (D 1) d) (prefixMass_nonneg (D 2) d) (prefixMass_nonneg (D 3) d)
    (prefixMass_layer_mono hD (by omega : 2≤3) (by omega) d) hs.1 hs.2.1 href hr.1 hr.2 hs.2.2
  have heq : d-e=prefixMass (D 0) d := by dsimp [e]; ring
  rw [heq] at hraw
  simpa [layerMass,Finset.sum_range_succ,add_assoc] using hraw

/-- Complete half-density payment on the original Layered/prefixMass contract.
All core reflection, growth, hole and first-layer estimates are proved above.
The only induction input is all targets and all models at smaller moduli. -/
theorem half_density {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hx : d/2<prefixMass (D 0) d) : layerMass 4 D d≤stair 5 d := by
  exact half_from_onset hD hd hdmax hx.le (half_top_onset hD ih hd hdmax hx)

/-- Odd companions include the exact half-density boundary. -/
theorem odd_half_density {n : ℕ} [NeZero n] (hodd : ¬2∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hx : d/2≤prefixMass (D 0) d) : layerMass 4 D d≤stair 5 d := by
  exact half_from_onset hD hd hdmax hx (odd_half_top_onset hodd hD ih hd hdmax hx)

#print axioms half_density
#print axioms odd_half_density
end Erdos361.A5Payment
