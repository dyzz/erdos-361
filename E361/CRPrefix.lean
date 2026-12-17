module
public import Erdos361Final.Models
public import Mathlib.Data.List.Induction
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.LocallyFinite

@[expose] public section


set_option autoImplicit false
set_option maxHeartbeats 120000

open Set
open scoped Pointwise Topology

namespace Erdos361.Final

variable {Q : Type*} [AddCommGroup Q]

/-- The full physical graph with discrete label topology. -/
def targetGraph (Ω : Q → Set ℝ) : Set (ℝ × Q) := {x | x.1 ∈ Ω x.2}

/-- Every physical point through `d`, including null labels and boundary points. -/
def scoredGraph (Ω : Q → Set ℝ) (d : ℝ) : Set (ℝ × Q) :=
  {x | x.1 ∈ Set.Icc 0 d ∧ x ∈ targetGraph Ω}

/-- The actual finite words in the scored graph, with the empty word included. -/
def generatedPrefix (Ω : Q → Set ℝ) (d : ℝ) (g : Q) : Set ℝ :=
  {t | ∃ l : List (ℝ × Q), (∀ u ∈ l, u ∈ scoredGraph Ω d) ∧ l.sum = (t, g)}

private theorem sum_mem_targetGraph {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) (l : List (ℝ × Q))
    (h : ∀ u ∈ l, u ∈ targetGraph Ω) : l.sum ∈ targetGraph Ω := by
  induction l with
  | nil => exact hΩ.origin
  | cons u l ih =>
    have hu := h u (by simp)
    have hl := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    exact hΩ.additive u.2 l.sum.2 u.1 l.sum.1 hu hl

theorem generatedPrefix_subset {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) (d : ℝ) (g : Q) : generatedPrefix Ω d g ⊆ Ω g := by
  rintro t ⟨l, hl, he⟩
  have h := sum_mem_targetGraph hΩ l (fun u hu => (hl u hu).2)
  rw [he] at h
  exact h

theorem generatedPrefix_inter_eq {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) (d : ℝ) (g : Q) :
    generatedPrefix Ω d g ∩ Icc 0 d = Ω g ∩ Icc 0 d := by
  refine Subset.antisymm (inter_subset_inter_left _ (generatedPrefix_subset hΩ d g)) ?_
  rintro t ⟨ht, hd⟩
  refine ⟨⟨[(t, g)], ?_, by simp⟩, hd⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact ⟨hd, ht⟩

theorem generatedPrefix_mass [Fintype Q] {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) (d : ℝ) :
    Erdos361.W0Contract.prefixMass (generatedPrefix Ω d) d =
      Erdos361.W0Contract.prefixMass Ω d := by
  unfold Erdos361.W0Contract.prefixMass Erdos361.W0Contract.intervalMass
  simp only [generatedPrefix_inter_eq hΩ]

/-! Each word has a representation by at most `2 * t / d + 1` blocks. Pair up
consecutive letters in a shortest representation. Every pair must exceed `d`,
since a pair of smaller sum is itself a valid scored letter. -/
private theorem shortest_word_bound {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) {d : ℝ} (hd : 0 < d)
    (l : List (ℝ × Q)) (hl : ∀ u ∈ l, u ∈ scoredGraph Ω d)
    (hmin : ∀ l' : List (ℝ × Q), (∀ u ∈ l', u ∈ scoredGraph Ω d) →
      l'.sum = l.sum → l.length ≤ l'.length) :
    (l.length : ℝ) * d ≤ 2 * l.sum.1 + d := by
  induction l using List.twoStepInduction with
  | nil => simp [hd.le]
  | singleton u =>
    have hu := (hl u (by simp)).1.1
    simp only [List.length_singleton, Nat.cast_one, one_mul, List.sum_cons,
      List.sum_nil, add_zero]
    linarith
  | cons_cons u v l ih =>
    have hu := hl u (by simp)
    have hv := hl v (by simp)
    have ht : d < (u + v).1 := by
      apply lt_of_not_ge
      intro h
      have huv : u + v ∈ scoredGraph Ω d :=
        ⟨⟨add_nonneg hu.1.1 hv.1.1, h⟩,
          hΩ.additive u.2 v.2 u.1 v.1 hu.2 hv.2⟩
      have hlt := hmin ((u + v) :: l) (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact huv
        · exact hl w (by simp [hw])) (by simp [add_assoc])
      simp only [List.length_cons] at hlt
      omega
    have htail : ∀ w ∈ l, w ∈ scoredGraph Ω d := fun w hw => hl w (by simp [hw])
    have htailMin (l' : List (ℝ × Q)) (hl' : ∀ w ∈ l', w ∈ scoredGraph Ω d)
        (he : l'.sum = l.sum) : l.length ≤ l'.length := by
      have h := hmin (u :: v :: l') (by
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · exact hu
        · exact hv
        · exact hl' w hw) (by simp [he])
      simpa using h
    have h := ih htail htailMin
    change d < u.1 + v.1 at ht
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, Prod.fst_add]
    nlinarith

/-- The compact sumsets of words of a prescribed length. -/
private def wordSums (A : Set (ℝ × Q)) : ℕ → Set (ℝ × Q)
  | 0 => {0}
  | n + 1 => A + wordSums A n

private theorem mem_wordSums (A : Set (ℝ × Q)) (n : ℕ) (x : ℝ × Q) :
    x ∈ wordSums A n ↔
      ∃ l : List (ℝ × Q), (∀ u ∈ l, u ∈ A) ∧ l.length = n ∧ l.sum = x := by
  induction n generalizing x with
  | zero => simp [wordSums, eq_comm]
  | succ n ih =>
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨l, hl, hn, rfl⟩ := (ih b).mp hb
      refine ⟨a :: l, ?_, by simp [hn], rfl⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      · exact hl u hu
    · rintro ⟨l, hl, hn, rfl⟩
      cases l with
      | nil => simp at hn
      | cons a l =>
        refine ⟨a, hl a (by simp), l.sum, (ih l.sum).mpr ?_, rfl⟩
        exact ⟨l, fun u hu => hl u (List.mem_cons_of_mem a hu), by simpa using hn, rfl⟩

private theorem wordSums_compact [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    {A : Set (ℝ × Q)} (hA : IsCompact A) (n : ℕ) : IsCompact (wordSums A n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact hA.add ih

private theorem scoredGraph_compact [Fintype Q] [TopologicalSpace Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν) (d : ℝ) :
    IsCompact (scoredGraph Ω d) := by
  have he : scoredGraph Ω d = ⋃ g : Q, (fun t : ℝ => (t, g)) '' (Icc 0 d ∩ Ω g) := by
    ext x
    simp only [scoredGraph, targetGraph, mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · exact fun hx => ⟨x.2, x.1, hx, Prod.eta x⟩
    · rintro ⟨g, t, ht, rfl⟩
      exact ht
  rw [he]
  apply isCompact_iUnion
  intro g
  exact (isCompact_Icc.inter_right (hΩ.closed g)).image (continuous_id.prodMk continuous_const)

/-- Taking words in the entire original prefix preserves admissibility, even
when the positive times approach zero. Closure follows from bounded-length
representations on bounded time intervals. -/
theorem generatedPrefix_admissible [Fintype Q] {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) {d : ℝ} (hd : 0 < d) :
    TargetAdmissible (generatedPrefix Ω d) ν := by
  classical
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let B (n : ℕ) : Set (ℝ × Q) :=
    wordSums (scoredGraph Ω d) n ∩ {x | (n : ℝ) * d ≤ 2 * x.1 + d}
  have hfinite : LocallyFinite B := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (x.1 + 1) + d) / d)
    refine ⟨{y | y.1 < x.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds ?_, ?_⟩
    · change x.1 < x.1 + 1
      linarith
    · apply (Set.finite_Iio N).subset
      intro n hn
      obtain ⟨y, hy, ht⟩ := hn
      have hn' := (div_lt_iff₀ hd).mp hN
      have hb : (n : ℝ) * d ≤ 2 * y.1 + d := hy.2
      change y.1 < x.1 + 1 at ht
      have hnlt : (n : ℝ) < N := lt_of_mul_lt_mul_right (by linarith) hd.le
      exact_mod_cast hnlt
  have hclosed : IsClosed (⋃ n, B n) := by
    apply hfinite.isClosed_iUnion
    intro n
    exact (wordSums_compact (scoredGraph_compact hΩ d) n).isClosed.inter
      (isClosed_le continuous_const (by fun_prop))
  have hmem (g : Q) (t : ℝ) : t ∈ generatedPrefix Ω d g ↔ (t, g) ∈ ⋃ n, B n := by
    constructor
    · intro ht
      have hex : ∃ n, ∃ l : List (ℝ × Q),
          (∀ u ∈ l, u ∈ scoredGraph Ω d) ∧ l.length = n ∧ l.sum = (t, g) := by
        obtain ⟨l, hl, he⟩ := ht
        exact ⟨l.length, l, hl, rfl, he⟩
      obtain ⟨l, hl, hlen, he⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨Nat.find hex, (mem_wordSums _ _ _).mpr ⟨l, hl, hlen, he⟩, ?_⟩
      have h := shortest_word_bound hΩ hd l hl (fun l' hl' he' =>
        hlen ▸ Nat.find_min' hex ⟨l', hl', rfl, he'.trans he⟩)
      simpa [he, hlen] using h
    · rintro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      obtain ⟨l, hl, _, he⟩ := (mem_wordSums _ _ _).mp hn.1
      exact ⟨l, hl, he⟩
  refine ⟨fun g t ht => hΩ.nonnegative g t (generatedPrefix_subset hΩ d g ht), ?_,
    ⟨[], by simp, rfl⟩, ?_, fun ht => hΩ.avoids (generatedPrefix_subset hΩ d ν ht)⟩
  · intro g
    have he : generatedPrefix Ω d g = (fun t : ℝ => (t, g)) ⁻¹' (⋃ n, B n) :=
      Set.ext (hmem g)
    rw [he]
    exact hclosed.preimage (continuous_id.prodMk continuous_const)
  · rintro g h s t ⟨l, hl, he⟩ ⟨k, hk, he'⟩
    refine ⟨l ++ k, ?_, ?_⟩
    · intro u hu
      exact (List.mem_append.mp hu).elim (hl u) (hk u)
    · rw [List.sum_append, he, he']
      rfl

#print axioms generatedPrefix_admissible
#print axioms generatedPrefix_mass

end Erdos361.Final
