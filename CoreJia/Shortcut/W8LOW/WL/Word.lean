module
public import Shortcut.W8LOW.WL.Q4WindowLawClosed

@[expose] public section


/-! copy of the `RankWordClock` part of `CoreJia/RankWordMinimum.lean` (lem:cj-wordlaw + prop:cj-windowlaw: `word_minimum_bound`) -/
section
-- from `RankWordClock`
@[expose] public section
noncomputable section
open Set
namespace Shortcut.W8LOW.WL.CoreJiaRankWordClock
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
set_option linter.unusedSectionVars false
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def time (w : List (ℝ × Q)) : ℝ := (w.map Prod.fst).sum
def label (w : List (ℝ × Q)) : Q := (w.map Prod.snd).sum
@[simp] theorem time_nil : time ([] : List (ℝ × Q))=0 := rfl
@[simp] theorem label_nil : label ([] : List (ℝ × Q))=0 := rfl
@[simp] theorem time_cons (p : ℝ × Q) (w : List (ℝ × Q)) : time (p::w)=p.1+time w := rfl
@[simp] theorem label_cons (p : ℝ × Q) (w : List (ℝ × Q)) : label (p::w)=p.2+label w := rfl
@[simp] theorem time_append (u w : List (ℝ × Q)) : time (u++w)=time u+time w := by simp [time]
@[simp] theorem label_append (u w : List (ℝ × Q)) : label (u++w)=label u+label w := by simp [label]


/-- Greedy prefix; if a letter remains, only one letter-sized gap is left. -/
theorem split_prefix (w : List (ℝ × Q)) {x v : ℝ} (hx : 0≤x)
    (hv : ∀ p∈w, p.1≤v) :
    ∃ u r : List (ℝ × Q), w=u++r ∧ time u≤x ∧ (r≠[] → x<time u+v) := by
  induction w generalizing x with
  | nil => exact ⟨[],[],rfl,by simpa using hx,by simp⟩
  | cons p w ih =>
    by_cases hp : p.1≤x
    · obtain ⟨u,r,he,hu,hr⟩ := ih (sub_nonneg.mpr hp) (fun z hz => hv z (by simp [hz]))
      refine ⟨p::u,r,by simp [he],?_,?_⟩
      · simp only [time_cons]; linarith
      · intro hn; have hh := hr hn; simp only [time_cons]; linarith
    · refine ⟨[],p::w,rfl,by simpa using hx,?_⟩
      intro _
      have hbound := hv p (by simp)
      simpa only [time_nil,zero_add] using lt_of_lt_of_le (lt_of_not_ge hp) hbound

theorem actual_sum {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (w : List (ℝ × Q)) (hw : ∀ p∈w,p.1∈Ω p.2) : time w∈Ω (label w) := by
  induction w with
  | nil => exact hΩ.origin
  | cons p w ih =>
    exact hΩ.additive _ _ _ _ (hw p (by simp)) (ih (fun z hz => hw z (by simp [hz])))

/-- An actual finite word yields the whole strict beta-clock law. -/
theorem word_window_law {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈Ω σ) (w : List (ℝ × Q))
    (hw : ∀ p∈w,p.1∈Ω p.2) {v : ℝ} (hv : ∀ p∈w,p.1≤v)
    (k : ℤ) (hk : ν=label w+k • σ) (hcost : time w+2*v≤1+a) :
    CoreJiaAnchoredWindow.ExtendedLaw Ω ν a := by
  intro x y hx hy hxy
  obtain ⟨u,r,he,hu,hur⟩ := split_prefix w hx hv
  have hrv : ∀ p∈r,p.1≤v := fun p hp => hv p (by rw [he]; simp [hp])
  obtain ⟨z,t,hrz,hzle,hzt⟩ := split_prefix r hy hrv
  have hall : w=u++z++t := by rw [he,hrz,List.append_assoc]
  have hmemU : ∀ p∈u,p.1∈Ω p.2 := fun p hp => hw p (by rw [he]; simp [hp])
  have hmemZ : ∀ p∈z,p.1∈Ω p.2 := fun p hp => hw p (by rw [hall]; simp [hp])
  have hmemT : ∀ p∈t,p.1∈Ω p.2 := fun p hp => hw p (by rw [hall]; simp [hp])
  have htime : x+y+time t<1+a := by
    by_cases ht : t=[]
    · simpa [ht] using hxy
    · have hrr : r≠[] := by intro hh; rw [hh] at hrz; have := List.append_eq_nil_iff.mp hrz.symm; exact ht this.2
      have hp := hur hrr
      have hq := hzt ht
      have hs : time w=time u+time z+time t := by rw [hall,time_append,time_append]
      linarith
  have hlabel : ν=label u+label z+label t+k • σ := by rw [hk,hall,label_append,label_append]
  exact CoreJiaAnchoredWindow.anchored_window_sum hΩ hz ha hr
    (actual_sum hΩ u hmemU) (actual_sum hΩ z hmemZ) (actual_sum hΩ t hmemT)
    hu hzle k hlabel htime

/-- Full original ordinary score payment from an actual minimum and actual word. -/
theorem word_minimum_bound {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (w : List (ℝ × Q)) (hw : ∀ p∈w,p.1∈Ω p.2)
    {v : ℝ} (hv : ∀ p∈w,p.1≤v) (k : ℤ)
    (hk : ν=label w+k • σ) (hcost : time w+2*v≤1+a)
    {d : ℝ} (hd : 0<d) (hd2 : d≤1/2) : prefixMass Ω d≤envelope d := by
  exact CoreJiaWindowLawClosed.qualified_minimum_bound hΩ hz ha hr
    (word_window_law hΩ hz ha hr w hw hv k hk hcost) hmin hd hd2

end Shortcut.W8LOW.WL.CoreJiaRankWordClock
end
end
end

#print axioms Shortcut.W8LOW.WL.CoreJiaRankWordClock.word_minimum_bound
