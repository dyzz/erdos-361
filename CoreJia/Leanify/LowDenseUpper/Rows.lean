module
public import Leanify.LowDense.Model

@[expose] public section


/-!
# Source rows of an original layered model in the window `[1/4,1/3]` (J = M)

`URows m d L` records the rows consumed by the certificates, for the layer masses
`L i = prefixMass (D i) d` of any `Layered m η D` on a finite abelian group whose bottom
layer is dense (`b > d/2`).  They are the round 10 rows box / nest / dense / BM and the
general-word BIRTH and WORD rows, specialised to the grade lift `J = M` (so `V = L`).
No CUT, SC5 (old full-target ordinary bound), SHORT or gcd-dependent row is used.
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.LowDenseUpper
open Erdos361.Final Erdos361.W0Contract MeasureTheory Set Leanify.LowDense

structure URows (m : ℕ) (d : ℝ) (L : ℕ → ℝ) : Prop where
  d_lo : 1 / 4 ≤ d
  d_hi : d ≤ 1 / 3
  nonneg : ∀ i, 0 ≤ L i
  le_d : ∀ i, L i ≤ d
  anti : ∀ i j, i ≤ j → j ≤ m → L j ≤ L i
  dense : d / 2 ≤ L 0
  bm : ∀ i j, i ≤ m → j ≤ m → 0 < L i → 0 < L j → L i + L j ≤ d + L (min (i + j) m)
  birth : ∀ x : List ℕ, (∀ a ∈ x, a ≤ m ∧ 0 < L a) → m ≤ x.sum →
    2 * L 0 + (x.map L).sum ≤ ((x.length : ℝ) + 2) * d - 1
  word : ∀ x : List ℕ, (∀ a ∈ x, a ≤ m ∧ 0 < L a) → m ≤ x.sum →
    L 0 + (x.map L).sum ≤ d + max 0 ((x.length : ℝ) * d - 1)

/-- Support `I`: `L i > 0` exactly for `i ≤ I` (within `0..m`), and `2I < m`. -/
structure Supp (m I : ℕ) (L : ℕ → ℝ) : Prop where
  two : 2 * I < m
  pos : ∀ i, i ≤ I → 0 < L i
  zero : ∀ i, I < i → i ≤ m → L i = 0

theorem exists_supp {m : ℕ} {d : ℝ} {L : ℕ → ℝ} (h : URows m d L) : ∃ I, Supp m I L := by
  classical
  have hd0 : 0 < d := by linarith [h.d_lo]
  have hL0 : 0 < L 0 := by linarith [h.dense]
  set S := (Finset.range (m + 1)).filter (fun i => 0 < L i) with hS
  have hne : S.Nonempty := ⟨0, by simp [hS, hL0]⟩
  set I := S.max' hne
  have hIS : I ∈ S := S.max'_mem hne
  have hIm : I ≤ m := by
    have := (Finset.mem_filter.mp hIS).1; simp at this; omega
  have hIpos : 0 < L I := (Finset.mem_filter.mp hIS).2
  have hpos : ∀ i, i ≤ I → 0 < L i := fun i hi =>
    lt_of_lt_of_le hIpos (h.anti i I hi hIm)
  have hzero : ∀ i, I < i → i ≤ m → L i = 0 := by
    intro i hi him
    by_contra hne'
    have hp : 0 < L i := lt_of_le_of_ne (h.nonneg i) (Ne.symm hne')
    have : i ∈ S := Finset.mem_filter.mpr ⟨by simp; omega, hp⟩
    have := S.le_max' i this
    omega
  refine ⟨I, ⟨?_, hpos, hzero⟩⟩
  by_contra htwo
  push Not at htwo
  have hb := h.birth [I, I] (by
    intro a ha; simp at ha; subst ha; exact ⟨hIm, hIpos⟩) (by simp; omega)
  simp at hb
  nlinarith [h.dense, h.d_hi]

theorem sum_supp {m I : ℕ} {L : ℕ → ℝ} (hS : Supp m I L) :
    ∑ i ∈ Finset.range (m + 1), L i = ∑ i ∈ Finset.range (I + 1), L i := by
  have hIm : I + 1 ≤ m + 1 := by have := hS.two; omega
  rw [← Finset.sum_range_add_sum_Ico _ hIm]
  have : ∑ i ∈ Finset.Ico (I + 1) (m + 1), L i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_Ico] at hi
      exact hS.zero i (by omega) (by omega)
  rw [this, add_zero]

/-! ## The original layered model provides the rows -/

section Model
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]


end Model

end Leanify.LowDenseUpper
