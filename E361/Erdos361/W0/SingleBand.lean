module
public import Erdos361.W0.ExtendedWindow
public import Erdos361.W0.CentralFilling
public import Erdos361.W0.SmallCutoff

@[expose] public section


/-! The completed family shifted by a centre. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.W0SingleBand
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0CentralFilling Erdos361.W0RootWindows Erdos361.W0ExtendedWindow
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

def shifted (Ω : Q → Set ℝ) (c : ℝ) (q : Q) : Set ℝ :=
  {t | t+c∈completed Ω q}

theorem shifted_measurable (hΩ : Admissible Ω) (c : ℝ) (q : Q) :
    MeasurableSet (shifted Ω c q) :=
  (completed_measurable hΩ q).preimage (measurable_id.add_const c)

theorem shifted_density (c t : ℝ) :
    Erdos361.W0MeasuredFibers.density (shifted Ω c) t=Erdos361.W0ReflectionMass.density Ω (t+c) := by
  classical
  simp only [Erdos361.W0MeasuredFibers.density,Erdos361.W0ReflectionMass.density]
  congr 1

theorem shifted_sums_mem (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (c : ℝ) (n : ℕ)
    {p : ℝ × Q} (hp : p∈sums (shifted Ω c) n) : p.1+n*c∈completed Ω p.2 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p=0 := hp
    subst p
    simpa using completed_origin hΩ
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hp
    have hh := completed_additive hΩ hz hu (ih hv)
    convert hh using 1 <;> simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add,Nat.cast_one] <;> ring

end Erdos361.W0SingleBand
