module
public import A5Payment.Physical

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final
variable {Q : Type*} [AddCommGroup Q]

abbrev Letter (Q : Type*) := ℕ × ℝ × Q

def wordGrade (w : List (Letter Q)) : ℕ := (w.map Prod.fst).sum
def wordTime (w : List (Letter Q)) : ℝ := (w.map (fun z => z.2.1)).sum
def wordLabel (w : List (Letter Q)) : Q := (w.map (fun z => z.2.2)).sum

theorem actual_word {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    (w : List (Letter Q))
    (hw : ∀ z∈w, z.1≤4 ∧ z.2.1∈D z.1 z.2.2) :
    wordTime w∈D (min (wordGrade w) 4) (wordLabel w) := by
  induction w with
  | nil => simpa [wordTime,wordGrade,wordLabel] using hD.origin
  | cons z w ih =>
    have hz := hw z (by simp)
    have htail := ih (fun y hy => hw y (by simp [hy]))
    have ha := hD.additive z.1 (min (wordGrade w) 4) hz.1 (Nat.min_le_right _ _)
      z.2.2 (wordLabel w) z.2.1 (wordTime w) hz.2 htail
    have he : min (z.1+min (wordGrade w) 4) 4 = min (z.1+wordGrade w) 4 := by omega
    rw [he] at ha
    simpa [wordTime,wordGrade,wordLabel] using ha

def receiverSource {η : Q} (D : ℕ → Q → Set ℝ) (low : Bool) (ε d : ℝ)
    (z : Letter Q) : Prop :=
  ε≤z.2.1 ∧ z.2.1≤d-ε ∧
  ((z.1=2 ∧ z.2.1∈D 2 z.2.2) ∨
   (z.1=1 ∧ z.2.1∈D 1 z.2.2 ∧ if low then z.2.1<1/3 else 1/3<z.2.1))

theorem receiver_grade {η : Q} {D : ℕ → Q → Set ℝ} {low : Bool} {ε d : ℝ}
    {z : Letter Q} (hz : receiverSource (η := η) D low ε d z) : 1≤z.1 ∧ z.1≤2 := by
  rcases hz.2.2 with h | h <;> omega

theorem word_grade_length (w : List (Letter Q)) (hw : ∀ z∈w, 1≤z.1) :
    w.length≤wordGrade w := by
  induction w with
  | nil => simp [wordGrade]
  | cons z w ih =>
    have hz := hw z (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [List.length_cons,wordGrade,List.map_cons,List.sum_cons] at *
    omega

/-- All finite words of the actual two receivers avoid the original target.
This is not yet the closed-generation and mass-exhaustion theorem. -/
theorem receiver_words_safe {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {low : Bool} {ε d : ℝ} (hε : 0<ε) (hd : d≤1/2)
    (w : List (Letter Q))
    (hw : ∀ z∈w, receiverSource (η := η) D low ε d z) :
    ¬(wordTime w=1 ∧ wordLabel w=η) := by
  rintro ⟨htime,hlabel⟩
  have hg (z : Letter Q) (hz : z∈w) := receiver_grade (hw z hz)
  have hactual := actual_word hD w (fun z hz => by
    have h := hw z hz
    rcases h.2.2 with h | h
    · exact ⟨by omega, by simpa [h.1] using h.2⟩
    · exact ⟨by omega, by simpa [h.1] using h.2.1⟩)
  have hsmall : wordGrade w<4 := by
    by_contra hn
    have hge : 4≤wordGrade w := by omega
    rw [Nat.min_eq_right hge,htime,hlabel] at hactual
    exact hD.avoids hactual
  have hlen : w.length≤3 := by have := word_grade_length w (fun z hz => (hg z hz).1); omega
  rcases w with _ | ⟨a,w⟩
  · simp [wordTime] at htime
  rcases w with _ | ⟨b,w⟩
  · have ha := (hw a (by simp)).2.1
    simp only [wordTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at htime
    linarith
  rcases w with _ | ⟨c,w⟩
  · have ha := (hw a (by simp)).2.1
    have hb := (hw b (by simp)).2.1
    simp only [wordTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at htime
    linarith
  have hwNil : w=[] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hlen
    omega
  subst w
  have ha := hw a (by simp)
  have hb := hw b (by simp)
  have hc := hw c (by simp)
  have hga := (receiver_grade ha).1
  have hgb := (receiver_grade hb).1
  have hgc := (receiver_grade hc).1
  simp only [wordGrade,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hsmall
  have h1 : a.1=1 ∧ b.1=1 ∧ c.1=1 := by omega
  have hside (z : Letter Q) (hz : receiverSource (η := η) D low ε d z) (h1 : z.1=1) :
      if low then z.2.1<1/3 else 1/3<z.2.1 := by
    rcases hz.2.2 with h | h
    · omega
    · exact h.2.2
  have hsa := hside a ha h1.1
  have hsb := hside b hb h1.2.1
  have hsc := hside c hc h1.2.2
  simp only [wordTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at htime
  cases low <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsa hsb hsc <;> linarith

#print axioms actual_word
#print axioms receiver_words_safe
end Erdos361.A5Payment
