module
public import W0Lean.CarrierAlgebra
public import W0Lean.PeriodKneser

@[expose] public section


/-! The actual joint-window inequality from the original admissible model.
No assumption that the root label generates the finite abelian group is used. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0WindowSum
open Erdos361.W0RootOrbit Erdos361.W0CarrierAlgebra
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

/-- Joint-window superadditivity, including the endpoint x+y=1. -/
theorem window_sum (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    (prefixMass (completed Ω) x-prefixMass (completed Ω) (x-s))+
      (prefixMass (completed Ω) y-prefixMass (completed Ω) (y-s)) ≤
      prefixMass (completed Ω) (x+y)-prefixMass (completed Ω) (x+y-s) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • σ=0 := card_nsmul_eq_zero
  let T : ℝ := n*s
  have hT : 0<T := mul_pos hnr hs0
  letI : Fact (0<T) := ⟨hT⟩
  let C := windowCarrier T Ω s σ n x
  let D := windowCarrier T Ω s σ n y
  let Y := windowCarrier T Ω s σ n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω s σ n t q) :=
    windowCarrier_measurable hΩ hs0 σ n rfl t q
  have hC : (0:AddCircle T)∈C 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hx
  have hD : (0:AddCircle T)∈D 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hy
  have hadd (g q : Q) (z w : AddCircle T) (hzc : z∈C g) (hwd : w∈D q) :
      z+w∈Y (g+q) := carrier_add hn rfl hnσ hΩ hz hs0 hs hzc hwd
  have hmiss : ((↑(1:ℝ)):AddCircle T)∉Y 0 :=
    carrier_target_not_mem hn rfl hnσ hΩ hz hs0 hs hxy
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C D Y (hm x) (hm y)
    hC hD hadd ((↑(1:ℝ)):AddCircle T) hmiss
  dsimp only [C,D,Y] at hk
  rw [windowCarrier_mass hΩ hs0 σ n rfl x,
    windowCarrier_mass hΩ hs0 σ n rfl y,
    windowCarrier_mass hΩ hs0 σ n rfl (x+y),← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk

/-- Certificate windows may use any positive integer multiple of the root. -/
theorem multiple_window_sum (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha0 : 0<a) (ha : a∈Ω σ) (h : ℕ) (hh : 0<h)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    (prefixMass (completed Ω) x-prefixMass (completed Ω) (x-h*a))+
      (prefixMass (completed Ω) y-prefixMass (completed Ω) (y-h*a)) ≤
      prefixMass (completed Ω) (x+y)-prefixMass (completed Ω) (x+y-h*a) := by
  exact window_sum hΩ hz (mul_pos (by exact_mod_cast hh) ha0)
    (Erdos361.W0Model.multiple_mem hΩ ha h) hx hy hxy

end Erdos361.W0WindowSum
