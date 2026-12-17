module
public import Erdos361.W0.Foundations
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Order.Monotone

@[expose] public section


/-! Direct consequences of the ORIGINAL Admissible model assumptions.
No window inequality, Kneser assertion, or W0 bound is assumed. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0Model
open Erdos361.W0Contract
open Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ}

omit [Fintype Q] in
theorem multiple_mem (hΩ : Admissible Ω) {g : Q} {t : ℝ}
    (ht : t ∈ Ω g) (n : ℕ) : (n : ℝ) * t ∈ Ω (n • g) := by
  induction n with
  | zero => simpa using hΩ.origin
  | succ n ih =>
    have hm := hΩ.additive _ _ _ _ ih ht
    simpa [Nat.cast_add, Nat.cast_one, add_mul, succ_nsmul] using hm

/-- All positive times are bounded away from zero, uniformly in the label. -/
theorem positive_gap (hΩ : Admissible Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g t, t ∈ Ω g → 0 < t → ε ≤ t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hΩ.closed 0).isOpen_compl 1 hΩ.avoids
  have hcard : (0 : ℝ) < Fintype.card Q := card_pos'
  refine ⟨δ / Fintype.card Q, div_pos hδ hcard, ?_⟩
  intro g t ht htpos
  by_contra hnot
  have hsmall : (Fintype.card Q : ℝ) * t < δ := by
    have h := (lt_div_iff₀ hcard).mp (lt_of_not_ge hnot)
    nlinarith
  let u : ℝ := (Fintype.card Q : ℝ) * t
  have hupos : 0 < u := mul_pos hcard htpos
  have hu : u ∈ Ω 0 := by
    simpa [u, card_nsmul_eq_zero] using multiple_mem hΩ ht (Fintype.card Q)
  let n := Nat.ceil (1 / u)
  have hnlo : 1 ≤ (n : ℝ) * u := by
    have h := Nat.le_ceil (1 / u)
    exact (div_le_iff₀ hupos).mp h
  have hnhi : (n : ℝ) * u < 1 + u := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (le_of_lt (one_div_pos.mpr hupos))) hupos
    dsimp [n]
    field_simp at h
    nlinarith
  have hnmem : (n : ℝ) * u ∈ Ω 0 := by
    simpa using multiple_mem hΩ hu n
  have hnear : (n : ℝ) * u ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    dsimp [u] at hnhi ⊢
    linarith
  exact (hball hnear) hnmem

/-- Every nonempty positive-time model has an attained positive minimum. -/
theorem exists_minimum (hΩ : Admissible Ω)
    (hne : ∃ g t, t ∈ Ω g ∧ 0 < t) :
    ∃ a : ℝ, 0 < a ∧ (∃ σ : Q, a ∈ Ω σ) ∧
      ∀ g t, t ∈ Ω g → 0 < t → a ≤ t := by
  obtain ⟨ε, hε, hgap⟩ := positive_gap hΩ
  let S : Set ℝ := (⋃ g : Q, Ω g) ∩ Set.Ici ε
  have hclosed : IsClosed S :=
    (isClosed_iUnion_of_finite hΩ.closed).inter isClosed_Ici
  have hbelow : BddBelow S := ⟨ε, fun t ht => ht.2⟩
  have hnonempty : S.Nonempty := by
    obtain ⟨g,t,ht,hpos⟩ := hne
    exact ⟨t, Set.mem_iUnion.mpr ⟨g, ht⟩, hgap g t ht hpos⟩
  have hmem : sInf S ∈ S := hclosed.csInf_mem hnonempty hbelow
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hmem.1
  refine ⟨sInf S, lt_of_lt_of_le hε hmem.2, ⟨σ,hσ⟩, ?_⟩
  intro g t ht hpos
  exact csInf_le hbelow ⟨Set.mem_iUnion.mpr ⟨g,ht⟩,hgap g t ht hpos⟩

/-- Zero-time labels form a subgroup. Finite order supplies inverses. -/
def zeroSubgroup (hΩ : Admissible Ω) : AddSubgroup Q where
  carrier := {g | 0 ∈ Ω g}
  zero_mem' := hΩ.origin
  add_mem' := by
    intro g h hg hh
    simpa using hΩ.additive g h 0 0 hg hh
  neg_mem' := by
    intro g hg
    have hm := multiple_mem hΩ hg (Fintype.card Q - 1)
    have hc : 0 < Fintype.card Q := Fintype.card_pos
    have heq : (Fintype.card Q - 1) • g = -g := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul, Nat.sub_one_add_one_eq_of_pos hc]
      exact card_nsmul_eq_zero
    simpa [heq] using hm

/-- Fibers are invariant under translation by zero-time labels. -/
theorem fiber_add_zero (hΩ : Admissible Ω) {h : Q}
    (hh : h ∈ zeroSubgroup hΩ) (g : Q) : Ω (g+h) = Ω g := by
  ext t
  constructor
  · intro ht
    have hneg : (0 : ℝ) ∈ Ω (-h) := (zeroSubgroup hΩ).neg_mem hh
    have hm := hΩ.additive (g+h) (-h) t 0 ht hneg
    simpa using hm
  · intro ht
    simpa using hΩ.additive g h t 0 ht hh

/-- Degenerate models with no positive times have zero mass, hence satisfy W0. -/
theorem no_positive_mass_zero (hΩ : Admissible Ω)
    (hn : ¬ ∃ g t, t ∈ Ω g ∧ 0 < t) (d : ℝ) : prefixMass Ω d = 0 := by
  have hf : ∀ g : Q, intervalMass (Ω g) d = 0 := by
    intro g
    have hsub : Ω g ∩ Set.Icc 0 d ⊆ {0} := by
      intro t ht
      have hnonneg := hΩ.nonnegative g t ht.1
      have hnpos : ¬ 0 < t := fun hp => hn ⟨g,t,ht.1,hp⟩
      have : t = 0 := le_antisymm (le_of_not_gt hnpos) hnonneg
      exact this
    have hz : volume (Ω g ∩ Set.Icc 0 d) = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq (measure_singleton 0)) zero_le
    simp [intervalMass, hz]
  simp [prefixMass, hf]

theorem no_positive_w0 (hΩ : Admissible Ω)
    (hn : ¬ ∃ g t, t ∈ Ω g ∧ 0 < t) (d : ℝ) :
    prefixMass Ω d ≤ envelope d := by
  rw [no_positive_mass_zero hΩ hn d]
  exact envelope_nonneg d

/-- There is no mass before or at the first positive time; endpoints are null. -/
theorem mass_zero_below_minimum (hΩ : Admissible Ω) {a d : ℝ}
    (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t) (hd : d ≤ a) :
    prefixMass Ω d = 0 := by
  have hf : ∀ g : Q, intervalMass (Ω g) d = 0 := by
    intro g
    have hsub : Ω g ∩ Set.Icc 0 d ⊆ ({0,a} : Set ℝ) := by
      intro t ht
      by_cases he : t=0
      · simp [he]
      · have hpos : 0<t := lt_of_le_of_ne (hΩ.nonnegative g t ht.1) (Ne.symm he)
        have heq : t=a := le_antisymm (ht.2.2.trans hd) (hmin g t ht.1 hpos)
        simp [heq]
    have hz : volume (Ω g ∩ Set.Icc 0 d) = 0 := by
      apply le_antisymm _ zero_le
      have hp : volume ({0,a} : Set ℝ) = 0 := ((Set.finite_singleton a).insert 0).measure_zero volume
      exact (measure_mono hsub).trans_eq hp
    simp [intervalMass,hz]
  simp [prefixMass,hf]


end Erdos361.W0Model
