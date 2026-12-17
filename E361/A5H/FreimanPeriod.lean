module
public import A5H.FreimanGeometry

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5H
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def subgroupFinset (H : AddSubgroup G) : Finset G :=
  Finset.univ.filter (fun x => x∈H)

@[simp] theorem mem_subgroupFinset (H : AddSubgroup G) (x : G) :
    x∈subgroupFinset H ↔ x∈H := by simp [subgroupFinset]

def periodCoset (H : AddSubgroup G) (a : G) : Finset G :=
  (subgroupFinset H).image (fun h => a+h)

@[simp] theorem mem_periodCoset (H : AddSubgroup G) (a x : G) :
    x∈periodCoset H a ↔ x-a∈H := by
  constructor
  · intro hx
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hx
    simpa using (mem_subgroupFinset H h).mp hh
  · intro hx
    exact Finset.mem_image.mpr ⟨x-a,(mem_subgroupFinset H _).mpr hx,by abel⟩

theorem periodCoset_card (H : AddSubgroup G) (a : G) :
    (periodCoset H a).card=(subgroupFinset H).card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

def integerFibre (f : ℤ →+ G) (H : AddSubgroup G) (A : Finset ℤ) (a : G) : Finset ℤ :=
  A.filter (fun x => f x-a∈H)

theorem integerFibre_nonempty (f : ℤ →+ G) (H : AddSubgroup G)
    (A : Finset ℤ) {a : G} (ha : a∈A.image f) :
    (integerFibre f H A a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,by simp⟩⟩

theorem integerFibre_defect (f : ℤ →+ G) (H : AddSubgroup G)
    (A : Finset ℤ) {a : G} (ha : a∈A.image f) :
    (subgroupFinset H).card ≤ (integerFibre f H A a).card+
      ((A.image f+subgroupFinset H).card-(A.image f).card) := by
  let C := A.image f
  let T := C+subgroupFinset H
  have hCT : C⊆T := by
    intro c hc
    simpa using Finset.add_mem_add hc (show (0 : G)∈subgroupFinset H by simp)
  have hs : periodCoset H a⊆(integerFibre f H A a).image f∪(T\C) := by
    intro x hx
    have hxH := (mem_periodCoset H a x).mp hx
    by_cases hc : x∈C
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨y,Finset.mem_filter.mpr ⟨hy,hxH⟩,rfl⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,hc⟩
      have hh := Finset.add_mem_add ha ((mem_subgroupFinset H _).mpr hxH)
      simpa using hh
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [periodCoset_card,Finset.card_sdiff_of_subset hCT] at hh
  exact hh.trans (Nat.add_le_add_right (Finset.card_image_le) _)

/-- The extra integer income of ONE coset outside the saturated source. This
is the periodic branch of the Lev--Smeliansky proof, with actual lift costs. -/
theorem periodic_lift_income (f : ℤ →+ G) (H : AddSubgroup G)
    {A : Finset ℤ} {L : ℤ} (h0 : 0∈A) (hL : L∈A)
    (hb : ∀ a∈A,0≤a ∧ a≤L) (hfL : f L=0)
    {a b : G} (ha : a∈A.image f) (hbb : b∈A.image f)
    (hout : a+b∉A.image f+subgroupFinset H) :
    (A.image f+A.image f).card+2*A.card+(subgroupFinset H).card ≤
      (A+A).card+(A.image f).card+
        2*((A.image f+subgroupFinset H).card-(A.image f).card)+2 := by
  let C := A.image f
  let Z := integerFibre f H A a+integerFibre f H A b
  let U := endpointBase A L
  let Y := U∪Z
  have hXimg : (A+A).image f=C+C := by
    exact Finset.image_add f
  have hUimg : U.image f=C := endpointBase_image f A hfL
  have hZsub : Z⊆A+A := Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hZcoset : Z.image f⊆periodCoset H (a+b) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    have huH := (Finset.mem_filter.mp hu).2
    have hvH := (Finset.mem_filter.mp hv).2
    apply (mem_periodCoset H _ _).mpr
    simpa only [map_add,add_sub_add_comm] using H.add_mem huH hvH
  have hdisj : Disjoint U Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    have hxC : f x∈C := by rw [←hUimg];exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hxH := (mem_periodCoset H _ _).mp (hZcoset (Finset.mem_image.mpr ⟨x,hz,rfl⟩))
    apply hout
    have he : a+b-f x∈H := by simpa using H.neg_mem hxH
    have hh := Finset.add_mem_add hxC ((mem_subgroupFinset H _).mpr he)
    simpa using hh
  have hYsub : Y⊆A+A := Finset.union_subset (endpointBase_subset h0 hL) hZsub
  have hYcard : Y.card=U.card+Z.card := Finset.card_union_of_disjoint hdisj
  have hYim : (Y.image f).card≤C.card+(subgroupFinset H).card := by
    have hs : Y.image f⊆C∪periodCoset H (a+b) := by
      rw [Finset.image_union,hUimg]
      exact Finset.union_subset_union_right hZcoset
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans_eq (by rw [periodCoset_card]))
  have hZcard := integer_sum_growth (integerFibre f H A a) (integerFibre f H A b)
    (integerFibre_nonempty f H A ha) (integerFibre_nonempty f H A hbb)
  have hAdef := integerFibre_defect f H A ha
  have hBdef := integerFibre_defect f H A hbb
  have hUcard := endpointBase_card h0 hL hb
  have hgain := card_image_gain f hYsub
  rw [hXimg,hYcard] at hgain
  change U.card+1=2*A.card at hUcard
  dsimp only [C,Z,U,Y] at *
  omega

end Erdos361.A5H
