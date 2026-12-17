module
public import A5H.IntegerU
public import A5H.Diagonal
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5H
open Erdos361.Final
variable {Q : Type*} [AddCommGroup Q]

def thickLetter (Ω : Q → Set ℝ) (ε d δ : ℝ) (z : ℝ×Q) : Prop :=
  ∃ s∈Ω z.2, ε≤s ∧ s≤d ∧ |z.1-s|≤δ

def timeSum (w : List (ℝ×Q)) : ℝ := (w.map Prod.fst).sum
def labelSum (w : List (ℝ×Q)) : Q := (w.map Prod.snd).sum

theorem restore_word {Ω : Q → Set ℝ} {ρ : Q} (hΩ : TargetAdmissible Ω ρ)
    {ε d δ : ℝ} (w : List (ℝ×Q))
    (hw : ∀ z∈w,thickLetter Ω ε d δ z) :
    ∃ s∈Ω (labelSum w), |timeSum w-s|≤(w.length : ℝ)*δ := by
  induction w with
  | nil => exact ⟨0,hΩ.origin,by simp [timeSum]⟩
  | cons z w ih =>
    obtain ⟨s,hs,hε,hd,hδ⟩ := hw z (by simp)
    obtain ⟨t,ht,he⟩ := ih (fun y hy => hw y (by simp [hy]))
    refine ⟨s+t,?_,?_⟩
    · exact hΩ.additive _ _ _ _ hs ht
    · have hh := (abs_add_le (z.1-s) (timeSum w-t)).trans (add_le_add hδ he)
      change |z.1+timeSum w-(s+t)|≤((w.length+1 : ℕ) : ℝ)*δ
      rw [show z.1+timeSum w-(s+t)=(z.1-s)+(timeSum w-t) by ring]
      push_cast
      nlinarith

theorem word_time_lower {Ω : Q → Set ℝ} {ε d δ : ℝ}
    (w : List (ℝ×Q)) (hw : ∀ z∈w,thickLetter Ω ε d δ z) :
    (w.length : ℝ)*(ε-δ)≤timeSum w := by
  induction w with
  | nil => simp [timeSum]
  | cons z w ih =>
    obtain ⟨s,hs,hε,hd,hδ⟩ := hw z (by simp)
    have hh := ih (fun y hy => hw y (by simp [hy]))
    have hl := (abs_le.mp hδ).1
    simp only [timeSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    nlinarith

theorem target_gap {Ω : Q → Set ℝ} {ρ : Q} (hΩ : TargetAdmissible Ω ρ) :
    ∃ σ : ℝ,0<σ ∧ ∀ s∈Ω ρ, σ≤|1-s| := by
  obtain ⟨σ,hσ,hball⟩ := Metric.isOpen_iff.mp (hΩ.closed ρ).isOpen_compl 1 hΩ.avoids
  refine ⟨σ,hσ,?_⟩
  intro s hs
  by_contra hh
  have hdist : dist s 1<σ := by simpa [Real.dist_eq,abs_sub_comm] using lt_of_not_ge hh
  exact hball hdist hs

/-- Uniform safety for ALL thickened words; the length budget is derived
from their actual time, not supplied as a truncated-word assumption. -/
theorem safe_thickening {Ω : Q → Set ℝ} {ρ : Q} (hΩ : TargetAdmissible Ω ρ)
    {ε : ℝ} (hε : 0<ε) (d : ℝ) :
    ∃ δ : ℝ,0<δ ∧ δ≤ε/2 ∧ ∀ w : List (ℝ×Q),
      (∀ z∈w,thickLetter Ω ε d δ z) → ¬(timeSum w=1 ∧ labelSum w=ρ) := by
  obtain ⟨σ,hσ,hgap⟩ := target_gap hΩ
  let δ := min (ε/2) (σ*ε/4)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro w hw ⟨ht,hl⟩
  obtain ⟨s,hs,he⟩ := restore_word hΩ w hw
  rw [hl] at hs
  rw [ht] at he
  have hlen := word_time_lower w hw
  rw [ht] at hlen
  have hδ1 : δ≤ε/2 := min_le_left _ _
  have hδ2 : δ≤σ*ε/4 := min_le_right _ _
  have hn : (0 : ℝ)≤w.length := by positivity
  have hlenε : (w.length : ℝ)*ε≤2 := by nlinarith
  have herr : (w.length : ℝ)*δ<σ := by nlinarith
  have hmiss := hgap s hs
  linarith

def thickIntegerMonoid {q : ℕ} [NeZero q] (Ω : ZMod q → Set ℝ)
    (ε d δ : ℝ) (N : ℕ) : AddSubmonoid ℕ where
  carrier := {k | ∃ w : List (ℝ×ZMod q),
    (∀ z∈w,thickLetter Ω ε d δ z) ∧ timeSum w=(k : ℝ)/N ∧ labelSum w=(k : ZMod q)}
  zero_mem' := ⟨[],by simp [timeSum,labelSum]⟩
  add_mem' := by
    rintro a b ⟨w,hw,ht,hl⟩ ⟨v,hv,hs,hg⟩
    refine ⟨w++v,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hw z hz
      · exact hv z hz
    · calc
        timeSum (w++v)=timeSum w+timeSum v := by simp [timeSum]
        _ = ((a+b : ℕ) : ℝ)/N := by rw [ht,hs,Nat.cast_add,add_div]
    · calc
        labelSum (w++v)=labelSum w+labelSum v := by simp [labelSum]
        _ = ((a+b : ℕ) : ZMod q) := by rw [hl,hg,Nat.cast_add]

theorem thickIntegerMonoid_avoids {q : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q → Set ℝ} {ε d δ : ℝ} {N : ℕ} (hN : 0<N)
    (hlabel : (N : ZMod q)=ρ)
    (hsafe : ∀ w : List (ℝ×ZMod q),
      (∀ z∈w,thickLetter Ω ε d δ z) → ¬(timeSum w=1 ∧ labelSum w=ρ)) :
    N∉thickIntegerMonoid Ω ε d δ N := by
  rintro ⟨w,hw,ht,hl⟩
  have hnR : (N : ℝ)≠0 := by exact_mod_cast hN.ne'
  have he : timeSum w=1 := by simpa only [div_self hnR] using ht
  exact hsafe w hw ⟨he,hl.trans hlabel⟩

theorem thickIntegerMonoid_source {q : ℕ} [NeZero q] {Ω : ZMod q → Set ℝ}
    {ε d δ : ℝ} {N k : ℕ}
    (h : thickLetter Ω ε d δ ((k : ℝ)/N,(k : ZMod q))) :
    k∈thickIntegerMonoid Ω ε d δ N := by
  refine ⟨[((k : ℝ)/N,(k : ZMod q))],?_,by simp [timeSum],by simp [labelSum]⟩
  intro z hz
  simpa using (List.mem_singleton.mp hz) ▸ h

end Erdos361.A5H
