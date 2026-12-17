module
public import Erdos361Final.BetaReturnRoots
public import Erdos361Final.BetaReturnMass
public import Erdos361Final.BetaReturnHalfDensity

@[expose] public section

-- Erdos361Final.BetaReturnParity
section
noncomputable section
open Set
namespace Erdos361.Final.ReturnParity
open Erdos361.Final
variable {e : ℕ} [NeZero (2^e)]

def binaryHom (k : ℕ) (hke : k≤e) : ZMod (2^e) →+ ZMod (2^k) :=
  (ZMod.castHom (Nat.pow_dvd_pow 2 hke) (ZMod (2^k))).toAddMonoidHom

def evenGroup (he : 1≤e) : AddSubgroup (ZMod (2^e)) := (binaryHom 1 he).ker
def fourthGroup (he : 2≤e) : AddSubgroup (ZMod (2^e)) := (binaryHom 2 he).ker

noncomputable instance evenFintype (he : 1≤e) : Fintype (evenGroup he) := Fintype.ofFinite _
noncomputable instance fourthFintype (he : 2≤e) : Fintype (fourthGroup he) := Fintype.ofFinite _

@[simp] theorem hom_natCast (k : ℕ) (hke : k≤e) (n : ℕ) :
    binaryHom k hke (n:ZMod (2^e))=(n:ZMod (2^k)) :=
  map_natCast (ZMod.castHom (Nat.pow_dvd_pow 2 hke) (ZMod (2^k))) n












end Erdos361.Final.ReturnParity

namespace Erdos361.Final.ReturnParity
variable {e:ℕ} [NeZero (2^e)]
end Erdos361.Final.ReturnParity
end
end

-- Erdos361Final.BetaReturnEarly
section
noncomputable section
open Set MeasureTheory
namespace Erdos361.Final.ReturnEarly
open Erdos361.Final Erdos361.Final.ReturnParity Erdos361.Final.ReturnMass
open Erdos361.Final.ReturnCompletion Erdos361.W0Contract Erdos361.W0Foundations
variable {e : ℕ} [NeZero (2^e)] {Ω : ZMod (2^e) → Set ℝ}

theorem completed_masked_mass (he : 3≤e) (hΩ : Erdos361.Final.TargetAdmissible Ω 2)
    {d:ℝ} (hd:d≤1/2) :
    prefixMass (masked (completed Ω 2) (evenGroup (by omega)) 0) d=
      prefixMass (masked Ω (evenGroup (by omega)) 0) d := by
  classical
  unfold prefixMass
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g∈evenGroup (by omega : 1≤e)
  · simp only [masked,sub_zero,hg,if_pos]
    unfold intervalMass
    congr 2
    ext t
    constructor
    · rintro ⟨ht,hr⟩
      have hh : t∈completed Ω 2 g∩Icc 0 (1/2) := ⟨ht,hr.1,hr.2.trans hd⟩
      rw [completed_low hΩ.toZeroFibre] at hh
      exact ⟨hh.1,hr⟩
    · rintro ⟨ht,hr⟩
      exact ⟨completed_contains hΩ.toZeroFibre g ht,hr⟩
  · simp [masked,hg,intervalMass]


end Erdos361.Final.ReturnEarly
end
end
