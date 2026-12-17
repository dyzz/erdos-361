module
public import Erdos361Final.Models
public import W0Lean.MeasuredFibers
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.LocallyFinite
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section


set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory
open scoped Pointwise Topology
namespace Erdos361.Final.Majority
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The actual intersection ideal, with the original target retained. -/
def ideal (Ω : Q → Set ℝ) (η g : Q) : Set ℝ := Ω g ∩ Ω (g + η)

def labels (Ω : Q → Set ℝ) (t : ℝ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun g => t ∈ Ω g)

def Dense (Ω : Q → Set ℝ) (t : ℝ) : Prop :=
  Fintype.card Q < 2 * (labels Ω t).card

def majorityTimes (Ω : Q → Set ℝ) (d : ℝ) : Set ℝ := Icc 0 d ∩ {t | Dense Ω t}







/-- Finite-group pigeonhole argument, with repeated source times allowed. -/
theorem dense_sum_full {Ω : Q → Set ℝ} {η : Q} (hΩ : TargetAdmissible Ω η)
    {s t : ℝ} (hs : Dense Ω s) (ht : Dense Ω t) (g : Q) : s+t ∈ Ω g := by
  classical
  let A := labels Ω s
  let C := (labels Ω t).map (Equiv.subLeft g).toEmbedding
  have hc : C.card = (labels Ω t).card := Finset.card_map _
  have ha : A.card + C.card > Fintype.card Q := by
    unfold Dense at hs ht
    dsimp [A] at *
    omega
  obtain ⟨a, hac⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ A) (Finset.subset_univ C) (by simpa using ha)
  obtain ⟨ha,hca⟩ := Finset.mem_inter.mp hac
  have has : s ∈ Ω a := (Finset.mem_filter.mp ha).2
  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hca
  have hbt : t ∈ Ω b := (Finset.mem_filter.mp hb).2
  have he : a+b=g := by change g-b=a at hab; rw [← hab]; abel
  simpa [he] using hΩ.additive a b s t has hbt

theorem dense_nonempty {Ω : Q → Set ℝ} {t : ℝ} (h : Dense Ω t) :
    ∃ g, t ∈ Ω g := by
  classical
  have hc : 0 < (labels Ω t).card := by unfold Dense at h; omega
  obtain ⟨g,hg⟩ := Finset.card_pos.mp hc
  exact ⟨g, (Finset.mem_filter.mp hg).2⟩

theorem dense_translate {Ω : Q → Set ℝ} {η : Q} (hΩ : TargetAdmissible Ω η)
    {s t : ℝ} (hs : Dense Ω s) {h : Q} (ht : t ∈ Ω h) : Dense Ω (s+t) := by
  classical
  have hsub : (labels Ω s).map (Equiv.addRight h).toEmbedding ⊆ labels Ω (s+t) := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ.additive a h s t
      (Finset.mem_filter.mp ha).2 ht⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  unfold Dense at *
  omega

theorem full_dense {Ω : Q → Set ℝ} {t : ℝ} (h : ∀ g, t ∈ Ω g) : Dense Ω t := by
  classical
  have he : labels Ω t = Finset.univ := by ext g; simp [labels,h]
  unfold Dense
  rw [he,Finset.card_univ]
  have := Fintype.card_pos (α := Q)
  omega






/-- The identity plus J is a closed submonoid, without assuming J has an identity. -/
def base (Ω : Q → Set ℝ) (η g : Q) : Set ℝ :=
  {t | (t=0 ∧ g=0) ∨ t ∈ ideal Ω η g}

theorem base_original {Ω : Q → Set ℝ} {η g : Q} (hΩ : TargetAdmissible Ω η)
    {t : ℝ} (ht : t ∈ base Ω η g) : t ∈ Ω g := by
  rcases ht with ⟨rfl,rfl⟩ | h
  · exact hΩ.origin
  · exact h.1


/-- Exactly n source letters. No limit points are inserted. -/
def sums (K : Q → Set ℝ) : ℕ → Q → Set ℝ
  | 0, g => {t | t=0 ∧ g=0}
  | n+1, g => {t | ∃ h a b, a ∈ K h ∧ b ∈ sums K n (g-h) ∧ t=a+b}

/-- Reduced words: all J letters merge into one base letter. -/
def level (Ω K : Q → Set ℝ) (η : Q) (n : ℕ) (g : Q) : Set ℝ :=
  {t | ∃ h a b, a ∈ sums K n h ∧ b ∈ base Ω η (g-h) ∧ t=a+b}

def generated (Ω K : Q → Set ℝ) (η g : Q) : Set ℝ := ⋃ n, level Ω K η n g


theorem sums_single {K : Q → Set ℝ} {g : Q} {t : ℝ} :
    t ∈ sums K 1 g ↔ t ∈ K g := by
  constructor
  · rintro ⟨h,a,b,ha,⟨rfl,hg⟩,rfl⟩
    have : g=h := sub_eq_zero.mp hg
    simpa [this] using ha
  · intro ht
    exact ⟨g,t,0,ht,⟨rfl,sub_self _⟩,by simp⟩





/-- Two majority letters fill every original label, regardless of the replacement labels. -/
theorem sums_full {Ω K : Q → Set ℝ} {η : Q} (hΩ : TargetAdmissible Ω η)
    {d : ℝ} (hK : ∀ g, K g ⊆ majorityTimes Ω d) {n : ℕ} (hn : 2≤n)
    {g : Q} {t : ℝ} (ht : t ∈ sums K n g) : ∀ h, t ∈ Ω h := by
  induction n generalizing g t with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,x,y,hx,hy,rfl⟩ := ht
    by_cases hn2 : 2≤n
    · obtain ⟨b,hb⟩ := dense_nonempty (hK a hx).2
      intro h
      have hh := hΩ.additive b (h-b) x y hb (ih hn2 hy (h-b))
      simpa using hh
    · have he : n=1 := by omega
      subst n
      have hy' := sums_single.mp hy
      exact dense_sum_full hΩ (hK a hx).2 (hK (g-a) hy').2



end Erdos361.Final.Majority
