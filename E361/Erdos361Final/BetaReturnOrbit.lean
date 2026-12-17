module
public import W0Lean.CircleProjection
public import Erdos361Final.BetaReturnProjection

@[expose] public section


/-! The finite root-orbit carrier, represented by disjoint real strips before
projection to a circle. Arbitrary root labels are retained in every translate. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnOrbit
open Erdos361.W0CircleProjection Erdos361.Final.ReturnProjection
open Erdos361.W0Contract Erdos361.Final.ReturnCompletion Erdos361.ZeroFibre Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {nu : Q}

def translated (A : Set ℝ) (u : ℝ) : Set ℝ := (fun x => x+u) '' A

theorem translated_measurable {A : Set ℝ} (hA : MeasurableSet A) (u : ℝ) :
    MeasurableSet (translated A u) :=
  (Homeomorph.addRight u).measurableEmbedding.measurableSet_image.mpr hA

theorem translated_volume (A : Set ℝ) (u : ℝ) : volume (translated A u)=volume A := by
  have he : translated A u = (fun x => x+(-u)) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x+(-u),hx,by ring⟩
  rw [he,measure_preimage_add_right]

def realOrbit (A : Q → Set ℝ) (s : ℝ) (σ : Q) (n : ℕ) (q : Q) : Set ℝ :=
  ⋃ j∈Finset.range n, translated (A (q-j • σ)) (j*s)

def circleOrbit (T : ℝ) (A : Q → Set ℝ) (s : ℝ) (σ : Q) (n : ℕ) (q : Q) : Set (AddCircle T) :=
  projected (T := T) (realOrbit A s σ n q)

theorem realOrbit_measurable {A : Q → Set ℝ} (hA : ∀ q,MeasurableSet (A q))
    (s : ℝ) (σ : Q) (n : ℕ) (q : Q) : MeasurableSet (realOrbit A s σ n q) := by
  exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => translated_measurable (hA _) _))

theorem realOrbit_subset {A : Q → Set ℝ} {s t : ℝ} (hs : 0<s)
    (hA : ∀ q,A q⊆Ioc (t-s) t) (σ : Q) (n : ℕ) (q : Q) :
    realOrbit A s σ n q⊆Ioc (t-s) (t-s+n*s) := by
  rintro x hx
  obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hj,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  have hyb := hA _ hy
  have hjn : (j:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
  have hj0 : (0:ℝ)≤j := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hjn hs.le
  have hprod0 := mul_nonneg hj0 hs.le
  constructor <;> dsimp only <;> nlinarith [hyb.1,hyb.2]

private theorem translates_disjoint {A : Q → Set ℝ} {s t : ℝ} (hs : 0<s)
    (hA : ∀ q,A q⊆Ioc (t-s) t) (σ : Q) (q : Q) {i j : ℕ} (hij : i≠j) :
    Disjoint (translated (A (q-i • σ)) (i*s)) (translated (A (q-j • σ)) (j*s)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hxb := hA _ hx
  have hyb := hA _ hy
  rcases lt_or_gt_of_ne hij with hl | hr
  · have hij' : (i:ℝ)+1≤j := by exact_mod_cast Nat.succ_le_iff.mpr hl
    have hprod := mul_le_mul_of_nonneg_right hij' hs.le
    dsimp only at hxz hyz
    nlinarith [hxb.1,hxb.2,hyb.1,hyb.2]
  · have hji' : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_iff.mpr hr
    have hprod := mul_le_mul_of_nonneg_right hji' hs.le
    dsimp only at hxz hyz
    nlinarith [hxb.1,hxb.2,hyb.1,hyb.2]

theorem realOrbit_volume {A : Q → Set ℝ} {s t : ℝ} (hs : 0<s)
    (hAm : ∀ q,MeasurableSet (A q)) (hA : ∀ q,A q⊆Ioc (t-s) t)
    (σ : Q) (n : ℕ) (q : Q) :
    volume (realOrbit A s σ n q)=∑ j∈Finset.range n,volume (A (q-j • σ)) := by
  rw [realOrbit,measure_biUnion_finset
    (fun i _ j _ hij => translates_disjoint hs hA σ q hij)
    (fun j _ => translated_measurable (hAm _) _)]
  simp only [translated_volume]

theorem realOrbit_mass {A : Q → Set ℝ} {s t : ℝ} (hs : 0<s)
    (hAm : ∀ q,MeasurableSet (A q)) (hA : ∀ q,A q⊆Ioc (t-s) t)
    (σ : Q) (n : ℕ) :
    (∑ q : Q,(volume (realOrbit A s σ n q)).toReal)=n*∑ q : Q,(volume (A q)).toReal := by
  have hf (q : Q) : volume (A q)≠⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (hA q))
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  simp_rw [realOrbit_volume hs hAm hA,ENNReal.toReal_sum (fun _ _ => hf _)]
  rw [Finset.sum_comm]
  have hp (j : ℕ) : (∑ q : Q,(volume (A (q-j • σ))).toReal)=∑ q : Q,(volume (A q)).toReal :=
    Equiv.sum_comp (Equiv.subRight (j • σ)) (fun q => (volume (A q)).toReal)
  simp_rw [hp]
  simp

theorem circleOrbit_measurable {T : ℝ} [Fact (0<T)] {A : Q → Set ℝ} {s t : ℝ}
    (hs : 0<s) (hAm : ∀ q,MeasurableSet (A q)) (hA : ∀ q,A q⊆Ioc (t-s) t)
    (σ : Q) (n : ℕ) (hnT : n*s=T) (q : Q) :
    MeasurableSet (circleOrbit T A s σ n q) := by
  apply projected_measurable (realOrbit_measurable hAm s σ n q)
  simpa [hnT] using realOrbit_subset hs hA σ n q

/-- An n-fold carrier has exactly n times the physical strip mass. The label
shift is a permutation for every translate; σ need not generate Q. -/
theorem circleOrbit_mass {T : ℝ} [Fact (0<T)] {A : Q → Set ℝ} {s t : ℝ}
    (hs : 0<s) (hAm : ∀ q,MeasurableSet (A q)) (hA : ∀ q,A q⊆Ioc (t-s) t)
    (σ : Q) (n : ℕ) (hnT : n*s=T) :
    (∑ q : Q,(volume (circleOrbit T A s σ n q)).toReal)=n*∑ q : Q,(volume (A q)).toReal := by
  have hv (q : Q) : volume (circleOrbit T A s σ n q)=volume (realOrbit A s σ n q) := by
    apply projected_volume (realOrbit_measurable hAm s σ n q)
    simpa [hnT] using realOrbit_subset hs hA σ n q
  simp_rw [hv]
  exact realOrbit_mass hs hAm hA σ n

def windowFibers (Ω : Q → Set ℝ) (nu : Q) (s t : ℝ) (q : Q) : Set ℝ :=
  completed Ω nu q ∩ Ioc (t-s) t

def windowCarrier (T : ℝ) (Ω : Q → Set ℝ) (nu : Q) (s : ℝ) (σ : Q) (n : ℕ) (t : ℝ)
    (q : Q) : Set (AddCircle T) := circleOrbit T (windowFibers Ω nu s t) s σ n q

theorem windowCarrier_measurable {T : ℝ} [Fact (0<T)] {Ω : Q → Set ℝ}
    (hΩ : TargetAdmissible Ω nu) {s : ℝ} (hs : 0<s) (σ : Q) (n : ℕ) (hnT : n*s=T)
    (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω nu s σ n t q) := by
  exact circleOrbit_measurable hs
    (fun q => (completed_measurable hΩ q).inter measurableSet_Ioc)
    (fun _ => Set.inter_subset_right) σ n hnT q

/-- Exact mass of the lifted actual window, with the finite-label and orbit
multiplicities explicit. This is the measure equality needed to cancel factors
when applying circle Kneser to three windows of the same root. -/
theorem windowCarrier_mass {T : ℝ} [Fact (0<T)] {Ω : Q → Set ℝ}
    (hΩ : TargetAdmissible Ω nu) {s : ℝ} (hs : 0<s) (σ : Q) (n : ℕ) (hnT : n*s=T) (t : ℝ) :
    (∑ q : Q,(volume (windowCarrier T Ω nu s σ n t q)).toReal) =
      (n:ℝ)*(Fintype.card Q:ℝ)*
        (prefixMass (completed Ω nu) t-prefixMass (completed Ω nu) (t-s)) := by
  have hm := circleOrbit_mass (T := T) (A := windowFibers Ω nu s t) (t := t) hs
    (fun q => (completed_measurable hΩ q).inter measurableSet_Ioc)
    (fun _ => Set.inter_subset_right) σ n hnT
  have hw := strip_mass_eq hΩ hs.le t
  unfold stripMass at hw
  have hq := (div_eq_iff (ne_of_gt (card_pos' (Q := Q)))).mp hw
  change (∑ q : Q,(volume (circleOrbit T (windowFibers Ω nu s t) s σ n q)).toReal) = _
  rw [hm]
  change (n:ℝ)*(∑ q : Q,(volume (completed Ω nu q ∩ Ioc (t-s) t)).toReal) = _
  rw [hq]
  ring

end Erdos361.Final.ReturnOrbit
