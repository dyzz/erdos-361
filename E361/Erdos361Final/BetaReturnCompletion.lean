module
public import BearingGap.Core

@[expose] public section


/-! Borel reflection completion. This object is deliberately NOT declared closed.
The endpoint remembers the actual zero-time subgroup; no triviality assumption is used. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnCompletion
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

def completed (Ω : Q → Set ℝ) (nu g : Q) : Set ℝ :=
  {t | (t ∈ Ω g ∧ t ≤ 1/2) ∨
    (1/2 < t ∧ t < 1 ∧ 1-t ∉ Ω (nu-g)) ∨
    (t=1 ∧ (0:ℝ) ∉ Ω (nu-g)) ∨ 1<t}

theorem completed_nonnegative (hΩ : TargetAdmissible Ω nu) {g : Q} {t : ℝ}
    (ht : t ∈ completed Ω nu g) : 0 ≤ t := by
  rcases ht with ⟨ht,_⟩ | ⟨h,_,_⟩ | ⟨h,_⟩ | h
  · exact hΩ.nonnegative g t ht
  all_goals linarith

theorem completed_origin (hΩ : TargetAdmissible Ω nu) : 0 ∈ completed Ω nu 0 :=
  Or.inl ⟨hΩ.origin, by norm_num⟩

theorem completed_avoids (hΩ : TargetAdmissible Ω nu) : (1 : ℝ) ∉ completed Ω nu nu := by
  rintro (⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h⟩ | h)
  · norm_num at h
  · exact (lt_irrefl 1) h
  · exact h (by simpa using hΩ.origin)
  · exact (lt_irrefl 1) h

theorem completed_low (hΩ : TargetAdmissible Ω nu) (g : Q) :
    completed Ω nu g ∩ Set.Icc 0 (1/2) = Ω g ∩ Set.Icc 0 (1/2) := by
  ext t
  constructor
  · rintro ⟨ht,hr⟩
    rcases ht with ⟨ht,_⟩ | ⟨h,_,_⟩ | ⟨h,_⟩ | h
    · exact ⟨ht,hr⟩
    all_goals exfalso; linarith [hr.2]
  · rintro ⟨ht,hr⟩
    exact ⟨Or.inl ⟨ht,hr.2⟩,hr⟩

theorem completed_contains (hΩ : TargetAdmissible Ω nu) (g : Q) : Ω g ⊆ completed Ω nu g := by
  intro t ht
  by_cases hl : t ≤ 1/2
  · exact Or.inl ⟨ht,hl⟩
  by_cases hh : 1<t
  · exact Or.inr (Or.inr (Or.inr hh))
  by_cases he : t=1
  · refine Or.inr (Or.inr (Or.inl ⟨he,?_⟩))
    intro hz
    have hm := hΩ.additive g (nu-g) t 0 ht hz
    have hl : g+(nu-g)=nu := by abel
    apply hΩ.avoids
    simpa [he,hl] using hm
  · refine Or.inr (Or.inl ⟨lt_of_not_ge hl, lt_of_le_of_ne (le_of_not_gt hh) he, ?_⟩)
    intro hc
    have hm := hΩ.additive g (nu-g) t (1-t) ht hc
    have heq : t+(1-t) = 1 := by ring
    have hlabel : g+(nu-g)=nu := by abel
    rw [heq,hlabel] at hm
    exact hΩ.avoids hm

theorem completed_measurable (hΩ : TargetAdmissible Ω nu) (g : Q) : MeasurableSet (completed Ω nu g) := by
  have hlow : MeasurableSet (Ω g ∩ Set.Iic (1/2 : ℝ)) :=
    (hΩ.closed g).measurableSet.inter measurableSet_Iic
  have href : MeasurableSet {t : ℝ | 1-t ∉ Ω (nu-g)} :=
    ((hΩ.closed (nu-g)).measurableSet.preimage (measurable_const.sub measurable_id)).compl
  have hhigh : MeasurableSet (Set.Ioo (1/2 : ℝ) 1 ∩ {t : ℝ | 1-t ∉ Ω (nu-g)}) :=
    measurableSet_Ioo.inter href
  have hunit : MeasurableSet {t : ℝ | t=1 ∧ (0:ℝ) ∉ Ω (nu-g)} := by
    by_cases hg : (0:ℝ) ∈ Ω (nu-g)
    · simp [hg]
    · simpa [hg] using (measurableSet_singleton (1 : ℝ))
  convert hlow.union (hhigh.union (hunit.union (measurableSet_Ioi (a := (1 : ℝ))))) using 1
  ext t
  simp [completed, and_assoc]

private theorem add_low (hΩ : TargetAdmissible Ω nu)
    {g h : Q} {x y : ℝ} (hx : x ∈ Ω g) (hxl : x ≤ 1/2)
    (hy : y ∈ completed Ω nu h) : x+y ∈ completed Ω nu (g+h) := by
  have hx0 := hΩ.nonnegative g x hx
  by_cases ht : 1<x+y
  · exact Or.inr (Or.inr (Or.inr ht))
  have ht' : x+y ≤ 1 := le_of_not_gt ht
  rcases hy with ⟨hy,hyl⟩ | ⟨hylo,hyhi,hynot⟩ | ⟨hy,hlabel⟩ | hy
  · have hm := hΩ.additive g h x y hx hy
    exact completed_contains hΩ (g+h) hm
  · have hsumlo : 1/2 < x+y := by linarith
    by_cases he : x+y=1
    · refine Or.inr (Or.inr (Or.inl ⟨he,?_⟩))
      intro hz
      have hm := hΩ.additive g (nu-(g+h)) x 0 hx hz
      have hl : g+(nu-(g+h))=nu-h := by abel
      have hxy : 1-y=x := by linarith
      apply hynot
      simpa [hl,hxy] using hm
    · refine Or.inr (Or.inl ⟨hsumlo,lt_of_le_of_ne ht' he,?_⟩)
      intro hc
      have hm := hΩ.additive g (nu-(g+h)) x (1-(x+y)) hx hc
      have hlab : g+(nu-(g+h)) = nu-h := by abel
      have htime : x+(1-(x+y))=1-y := by ring
      rw [hlab,htime] at hm
      exact hynot hm
  · subst y
    have hxz : x=0 := by linarith
    refine Or.inr (Or.inr (Or.inl ⟨by linarith,?_⟩))
    intro hz
    have hm := hΩ.additive g (nu-(g+h)) x 0 hx hz
    have hl : g+(nu-(g+h))=nu-h := by abel
    apply hlabel
    simpa [hxz,hl] using hm
  · exfalso
    linarith

theorem completed_additive (hΩ : TargetAdmissible Ω nu)
    {g h : Q} {x y : ℝ} (hx : x ∈ completed Ω nu g) (hy : y ∈ completed Ω nu h) :
    x+y ∈ completed Ω nu (g+h) := by
  by_cases hxl : x ∈ Ω g ∧ x≤1/2
  · exact add_low hΩ hxl.1 hxl.2 hy
  by_cases hyl : y ∈ Ω h ∧ y≤1/2
  · simpa [add_comm] using add_low hΩ hyl.1 hyl.2 hx
  have hxx : 1/2 < x := by
    rcases hx with hx | ⟨hx,_,_⟩ | ⟨hx,_⟩ | hx
    · exact False.elim (hxl hx)
    · exact hx
    all_goals linarith
  have hyy : 1/2 < y := by
    rcases hy with hy | ⟨hy,_,_⟩ | ⟨hy,_⟩ | hy
    · exact False.elim (hyl hy)
    · exact hy
    all_goals linarith
  exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem completed_mass (hΩ : TargetAdmissible Ω nu) {d : ℝ} (hd : d ≤ 1/2) :
    prefixMass (completed Ω nu) d = prefixMass Ω d := by
  have he : ∀ g, completed Ω nu g ∩ Set.Icc 0 d = Ω g ∩ Set.Icc 0 d := by
    intro g
    ext t
    constructor
    · rintro ⟨ht,hr⟩
      have hin : t ∈ completed Ω nu g ∩ Set.Icc 0 (1/2) := ⟨ht,hr.1,hr.2.trans hd⟩
      rw [completed_low hΩ] at hin
      exact ⟨hin.1,hr⟩
    · rintro ⟨ht,hr⟩
      exact ⟨completed_contains hΩ g ht,hr⟩
  simp only [prefixMass,intervalMass,he]

end Erdos361.Final.ReturnCompletion
