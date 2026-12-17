module
public import Erdos361Final.BetaSmallQuarter
public import Erdos361Final.BetaContinuousLongExit
public import Erdos361Final.BetaAllRootBudget

@[expose] public section

-- Erdos361Final.BetaContinuousCore
section
noncomputable section
open Set
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations






end Erdos361.Final
end
end

-- Erdos361Final.BetaSmallThird
section
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.SmallThird
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q:Type*} [Fintype Q] [AddCommGroup Q]




end Erdos361.Final.SmallThird
end
end

-- Erdos361Final.BetaAllRootHoles
section
noncomputable section
open Set MeasureTheory
namespace Erdos361.Final.AllRootHoles
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q:Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω:Q→Set ℝ} {nu:Q}












end Erdos361.Final.AllRootHoles
end
end

-- Erdos361Final.BetaLeastRootShift
section
noncomputable section
open Set MeasureTheory
namespace Erdos361.Final.LeastRoot
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q:Type*} [Fintype Q] [AddCommGroup Q]

def IsLeastPositive (Ω:Q→Set ℝ) (c:ℝ) : Prop :=
  0<c ∧ (∃g,c∈Ω g) ∧ ∀g t,t∈Ω g → 0<t → c≤t

theorem mass_zero_below {Ω:Q→Set ℝ} {nu:Q} (hΩ:TargetAdmissible Ω nu)
    {c t:ℝ} (hc:IsLeastPositive Ω c) (ht:t≤c) : prefixMass Ω t=0 := by
  classical
  have hz (g:Q) : intervalMass (Ω g) t=0 := by
    have hsub : Ω g∩Icc 0 t⊆({0,c}:Set ℝ) := by
      rintro x ⟨hx,hx0,hxt⟩
      by_cases h:x=0
      · simp [h]
      have hp:0<x := lt_of_le_of_ne hx0 (Ne.symm h)
      have he:x=c := le_antisymm (hxt.trans ht) (hc.2.2 g x hx hp)
      simp [he]
    have hv : volume (Ω g∩Icc 0 t)=0 :=
      le_antisymm ((measure_mono hsub).trans_eq (((Set.finite_singleton c).insert 0).measure_zero volume)) zero_le
    simp [intervalMass,hv]
  simp [prefixMass,hz]



end Erdos361.Final.LeastRoot
end
end
