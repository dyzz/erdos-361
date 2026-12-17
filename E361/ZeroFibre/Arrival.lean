module
public import ZeroFibre.Structure
public import W0Lean.Vendor.Kneser

@[expose] public section


/-! First-arrival label sets of the actual fibers. The only group-theoretic
condition says that the target lies in every nontrivial subgroup. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Pointwise
namespace Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q] {Ω : Q → Set ℝ} {nu : Q}


def arrivals (Ω : Q → Set ℝ) (t : ℝ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun g => ∃ s ∈ Ω g, s ≤ t)

omit [AddCommGroup Q] [DecidableEq Q] in
@[simp] theorem mem_arrivals {g : Q} {t : ℝ} :
    g ∈ arrivals Ω t ↔ ∃ s ∈ Ω g, s ≤ t := by
  classical
  simp [arrivals]

def arrivalCount (Ω : Q → Set ℝ) (t : ℝ) : ℝ :=
  ((arrivals Ω t).card : ℝ) - 1











end Erdos361.ZeroFibre
