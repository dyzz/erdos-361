module

public import CoreJia.HalfPeriod
public import CoreJia.HalfActualBridge

@[expose] public section





/-! Exact rescaling from a genuine positive-period finite cover to the
already checked unit-circle period theorems. The multiplier is the actual
period, rather than an unspecified Haar constant. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfRescale
open Erdos361.W0CompactKneser Erdos361.W0RootOrbit
open HalfActualBridge

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {T : ℝ} [Fact (0 < T)]

def scaleEquiv : AddCircle T ≃+ UnitAddCircle :=
  AddCircle.equivAddCircle T 1 (ne_of_gt (Fact.out : 0 < T)) one_ne_zero

def toUnit (C : Q → Set (AddCircle T)) : Q → Set UnitAddCircle :=
  fun q => scaleEquiv '' C q

theorem volume_rescale (A : Set (AddCircle T)) :
    (volume A).toReal = T*(volume (scaleEquiv '' A)).toReal := by
  obtain ⟨c,hc,hscale⟩ := Erdos361.W0PeriodKneser.rescale_mass (T := T)
  have hfull := hscale (Set.univ : Set (AddCircle T))
  have himg : scaleEquiv '' (Set.univ : Set (AddCircle T)) = Set.univ :=
    Set.image_univ_of_surjective scaleEquiv.surjective
  change (volume (Set.univ : Set (AddCircle T))).toReal =
    c*(volume (scaleEquiv '' (Set.univ : Set (AddCircle T)))).toReal at hfull
  rw [himg,AddCircle.measure_univ] at hfull
  simp only [UnitAddCircle.measure_univ,ENNReal.toReal_one,mul_one,
    ENNReal.toReal_ofReal (le_of_lt (Fact.out : 0 < T))] at hfull
  have hcT : c = T := hfull.symm
  simpa only [hcT,scaleEquiv] using hscale A

omit [AddCommGroup Q] in
theorem family_mass_rescale (C : Q → Set (AddCircle T)) :
    (∑ q : Q, (volume (C q)).toReal) = T*mass (toUnit C) := by
  calc
    (∑ q : Q, (volume (C q)).toReal)
        = ∑ q : Q, T*(volume (scaleEquiv '' C q)).toReal :=
      Finset.sum_congr rfl (fun q _ => volume_rescale (C q))
    _ = T*mass (toUnit C) := (Finset.mul_sum ..).symm

omit [Fintype Q] [AddCommGroup Q] in
theorem toUnit_measurable (C : Q → Set (AddCircle T))
    (hC : ∀ q, MeasurableSet (C q)) : ∀ q, MeasurableSet (toUnit C q) := by
  intro q
  exact (AddCircle.homeomorphAddCircle T 1
    (ne_of_gt (Fact.out : 0 < T)) one_ne_zero).measurableEmbedding.measurableSet_image.mpr (hC q)

omit [Fintype Q] [AddCommGroup Q] in
theorem toUnit_compact (C : Q → Set (AddCircle T))
    (hC : ∀ q, IsCompact (C q)) : ∀ q, IsCompact (toUnit C q) := by
  intro q
  exact (hC q).image (AddCircle.continuous_equivAddCircle T 1
    (ne_of_gt (Fact.out : 0 < T)) one_ne_zero)

omit [Fintype Q] [AddCommGroup Q] in
theorem mem_toUnit_iff (C : Q → Set (AddCircle T)) (q : Q) (z : AddCircle T) :
    scaleEquiv z ∈ toUnit C q ↔ z ∈ C q := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact scaleEquiv.injective he ▸ hx
  · intro hz
    exact ⟨z,hz,rfl⟩

omit [Fintype Q] [AddCommGroup Q] in
theorem toUnit_full_iff (C : Q → Set (AddCircle T)) (q : Q) :
    toUnit C q = univ ↔ C q = univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro z
    apply (mem_toUnit_iff C q z).mp
    rw [h]
    trivial
  · intro h
    dsimp only [toUnit]
    rw [h]
    exact Set.image_univ_of_surjective scaleEquiv.surjective

def circleSum (C D : Q → Set (AddCircle T)) (q : Q) : Set (AddCircle T) :=
  ⋃ g : Q, C g + D (q-g)

omit [Fintype Q] in
theorem toUnit_sum (C D : Q → Set (AddCircle T)) :
    toUnit (circleSum C D) = sumset (toUnit C) (toUnit D) := by
  funext q
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨g,x,hx,y,hy,rfl⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨g,scaleEquiv x,⟨x,hx,rfl⟩,
      scaleEquiv y,⟨y,hy,rfl⟩,(map_add scaleEquiv x y).symm⟩
  · intro hz
    obtain ⟨g,x,⟨u,hu,rfl⟩,y,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨u+v,Set.mem_iUnion.mpr ⟨g,u,hu,v,hv,rfl⟩,map_add scaleEquiv u v⟩

/-- Actual finite-cover sums become exactly the old unit-circle sumsets. -/
theorem carrier_toUnit_sum {h : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ)*h = T) (hnσ : n • σ = 0) (A B : Q → Set ℝ) :
    toUnit (circleOrbit T (physicalSum A B) h σ n) =
      sumset (toUnit (circleOrbit T A h σ n)) (toUnit (circleOrbit T B h σ n)) := by
  rw [show circleOrbit T (physicalSum A B) h σ n =
      circleSum (circleOrbit T A h σ n) (circleOrbit T B h σ n) from
    funext (actualCarrier_sum_eq σ hn hnT hnσ A B)]
  exact toUnit_sum _ _

/-- The finite support remains the complete actual support under rescaling. -/
theorem support_toUnit [DecidableEq Q] (C : Q → Set (AddCircle T)) (q : Q) :
    q ∈ HalfPeriod.support (toUnit C) ↔ (C q).Nonempty := by
  rw [HalfPeriod.mem_support]
  exact Set.image_nonempty


end CoreJia.HalfRescale

#print axioms CoreJia.HalfRescale.volume_rescale
#print axioms CoreJia.HalfRescale.family_mass_rescale
#print axioms CoreJia.HalfRescale.toUnit_measurable
#print axioms CoreJia.HalfRescale.toUnit_compact
#print axioms CoreJia.HalfRescale.mem_toUnit_iff
#print axioms CoreJia.HalfRescale.toUnit_full_iff
#print axioms CoreJia.HalfRescale.toUnit_sum
#print axioms CoreJia.HalfRescale.carrier_toUnit_sum
#print axioms CoreJia.HalfRescale.support_toUnit
