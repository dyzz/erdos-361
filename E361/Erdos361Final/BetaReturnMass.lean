module
public import Erdos361Final.BetaReturnReflection
public import W0Lean.CertificateProfile
public import Mathlib.GroupTheory.Index

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnMass
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.Final.ReturnCompletion
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def masked (X : Q → Set ℝ) (H : AddSubgroup Q) (c : Q) (g : Q) : Set ℝ :=
  by classical exact if g-c∈H then X g else ∅
def coset (X : Q → Set ℝ) (H : AddSubgroup Q) (c : Q) (g : H) : Set ℝ := X (g+c)






end Erdos361.Final.ReturnMass

namespace Erdos361.Final.ReturnMass
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem mass_integral_all {X : Q → Set ℝ} (hm : ∀q,MeasurableSet (X q))
    (hn : ∀q t,t∈X q→0≤t) (t : ℝ) :
    prefixMass X t=∫x in 0..t,density X x := by
  by_cases ht : 0≤t
  · exact (integral_eq_prefix hm ht).symm
  have ht' : t≤0 := le_of_not_ge ht
  have hz : prefixMass X t=0 := by simp [prefixMass,intervalMass_nonpos _ ht']
  rw [hz]
  have hh : (∫x in 0..t,density X x)=∫_x in 0..t,(0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro hi
    rw [uIoc_of_ge ht'] at hi
    apply density_zero
    intro q hq
    exact (not_le_of_gt (lt_of_le_of_ne hi.2 hx)) (hn q x hq)
  simpa using hh.symm

theorem strip_sum {X : Q → Set ℝ} (hm : ∀q,MeasurableSet (X q))
    (hn : ∀q t,t∈X q→0≤t) {a : ℝ} (ha : 0≤a) (t : ℝ) :
    (∑q:Q,(volume (X q∩Ioc (t-a) t)).toReal)=
      (Fintype.card Q:ℝ)*(prefixMass X t-prefixMass X (t-a)) := by
  have hslice : prefixMass X t-prefixMass X (t-a)=∫x in (t-a)..t,density X x := by
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (density_integrable hm 0 (t-a)) (density_integrable hm (t-a) t)
    rw [← mass_integral_all hm hn,← mass_integral_all hm hn] at hi
    linarith
  have hocc (q:Q) : IntervalIntegrable (occupancy X q) volume (t-a) t := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := t-a) (b := t)).def'.indicator (hm q)
  rw [hslice]
  unfold density
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun q _=>hocc q)]
  have he (q:Q) : (∫x in (t-a)..t,occupancy X q x)=(volume (X q∩Ioc (t-a) t)).toReal := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    unfold occupancy
    rw [setIntegral_indicator (hm q),setIntegral_const]
    simp [Measure.real,Set.inter_comm]
  simp_rw [he]
  field_simp
end Erdos361.Final.ReturnMass

namespace Erdos361.Final.ReturnMass
open Erdos361.W0Contract
variable {Q:Type*} [Fintype Q] [AddCommGroup Q]
end Erdos361.Final.ReturnMass
