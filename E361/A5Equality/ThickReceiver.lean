module
public import A5H.ThickWords
public import A5Payment.ReceiverMass

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Erdos361.A5Equality
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.A5Payment Erdos361.A5H
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Every compact generated point has a genuine finite list of source letters. -/
theorem generated_actual_word (K : Q → Set ℝ) :
    ∀ n g t, t∈generatedLevel K n g →
      ∃ w : List (ℝ×Q), (∀ z∈w, z.1∈K z.2) ∧
        timeSum w=t ∧ labelSum w=g := by
  intro n
  induction n with
  | zero =>
    intro g t ht
    by_cases hg : g=0
    · simp only [generatedLevel,hg,↓reduceIte,mem_singleton_iff] at ht
      subst g; subst t
      exact ⟨[],by simp, rfl,rfl⟩
    · simp [generatedLevel,hg] at ht
  | succ n ih =>
    intro g t ht
    obtain ⟨h,ht⟩ := mem_iUnion.mp ht
    obtain ⟨s,hs,u,hu,rfl⟩ := ht
    obtain ⟨w,hw,hwt,hwg⟩ := ih (g-h) u hu
    refine ⟨(s,h)::w,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs
      · exact hw z hz
    · change s+timeSum w=s+u
      rw [hwt]
    · change h+labelSum w=g
      rw [hwg]; abel

/-- One-sided physical thickening retains the entire scored source and creates
no negative times. Its full finite-word monoid is an original ordinary model. -/
theorem thick_receiver {ρ : Q} {Ω : Q → Set ℝ}
    (hΩ : TargetAdmissible Ω ρ) {a d : ℝ} (ha : 0<a) :
    ∃ δ : ℝ, 0<δ ∧ δ≤a/2 ∧
      let K : Q → Set ℝ := fun g => (Ω g∩Icc a d)+Icc (-δ) 0
      TargetAdmissible (generatedReceiver K) ρ ∧
      (∀ g, IsCompact (K g)) ∧ (∀ g, K g⊆Icc 0 d) := by
  obtain ⟨δ,hδ,hδa,hsafe⟩ := safe_thickening hΩ ha d
  let A : Q → Set ℝ := fun g => Ω g∩Icc a d
  let K : Q → Set ℝ := fun g => A g+Icc (-δ) 0
  have hAc (g : Q) : IsCompact (A g) := isCompact_Icc.inter_left (hΩ.closed g)
  have hKc (g : Q) : IsCompact (K g) := (hAc g).add isCompact_Icc
  have hKl : ∀ g t, t∈K g → a-δ≤t := by
    intro g t ht
    obtain ⟨s,hs,v,hv,rfl⟩ := ht
    linarith [hs.2.1,hv.1]
  have hKt : ∀ g t, t∈K g → thickLetter Ω a d δ (t,g) := by
    intro g t ht
    obtain ⟨s,hs,v,hv,rfl⟩ := ht
    refine ⟨s,hs.1,hs.2.1,hs.2.2,?_⟩
    rw [show s+v-s=v by ring,abs_of_nonpos hv.2]
    linarith [hv.1]
  refine ⟨δ,hδ,hδa,?_,hKc,?_⟩
  · refine ⟨?_,generated_closed hKc (by linarith : 0<a-δ) hKl,?_,?_,?_⟩
    · intro g t ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0≤a-δ)).trans
        (generatedLevel_lower hKl n g t hn)
    · exact mem_iUnion.mpr ⟨0,by simp [generatedLevel]⟩
    · intro g h s t hs ht
      obtain ⟨m,hm⟩ := mem_iUnion.mp hs
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨m+n,generatedLevel_add K m n g h s t hm hn⟩
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      obtain ⟨w,hw,hwt,hwg⟩ := generated_actual_word K n ρ 1 hn
      exact hsafe w (fun z hz => hKt z.2 z.1 (hw z hz)) ⟨hwt,hwg⟩
  · intro g t ht
    obtain ⟨s,hs,v,hv,rfl⟩ := ht
    exact ⟨by linarith [hs.2.1,hv.1],by linarith [hs.2.2,hv.2]⟩

end Erdos361.A5Equality
