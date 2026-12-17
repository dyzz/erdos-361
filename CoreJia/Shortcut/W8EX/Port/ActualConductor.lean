module
-- W8EX port: verbatim copy of `CoreJia.ActualConductor` (port436), module/namespace renamed (tools/port.py).
public import CoreJia.RealReflection
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Actual additive rays and real-axis conductors. Every conclusion is pointwise;
closed endpoints and zero-time atoms remain in the original family. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.ActualConductor
open _root_.CoreJia
open CoreJia.RealFiniteGrowth CoreJia.RealReflection
variable {Q : Type*} [AddCommGroup Q]

/-- Repeating an actual clock in an additive family, including the empty word. -/
theorem multiple_mem {D : Q → Set ℝ}
    (hzero : (0 : ℝ) ∈ D 0)
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {s : ℝ} {g : Q} (hs : s ∈ D g) (n : ℕ) :
    (n : ℝ)*s ∈ D (n • g) := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hr := hadd (n • g) g ((n : ℝ)*s) s ih hs
    simpa [Nat.succ_eq_add_one, add_nsmul, Nat.cast_add, add_mul] using hr

/-- Full-label closed intervals propagate along one genuine positive clock.
No period quotient or almost-everywhere fullness is used. -/
theorem ray_of_interval {D : Q → Set ℝ}
    (hzero : (0 : ℝ) ∈ D 0)
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {L R s : ℝ} {g : Q} (hs0 : 0 < s) (hs : s ∈ D g)
    (hwidth : s ≤ R-L) (hinterval : ∀ q, Icc L R ⊆ D q) :
    ∀ q, Ici L ⊆ D q := by
  intro q t ht
  let n : ℕ := ⌊(t-L)/s⌋₊
  have hnle : (n : ℝ)*s ≤ t-L :=
    (le_div_iff₀ hs0).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hs0.le))
  have hnlt : t-L < ((n : ℝ)+1)*s :=
    (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one _)
  have hx : t-(n : ℝ)*s ∈ D (q-n • g) :=
    hinterval _ ⟨by linarith, by nlinarith⟩
  have hw := multiple_mem hzero hadd hs n
  have hr := hadd (q-n • g) (n • g) (t-(n : ℝ)*s) ((n : ℝ)*s) hx hw
  simpa only [sub_add_cancel] using hr

/-- Small positive identity-labelled clocks force the whole identity ray. -/
theorem zero_ray_of_small_clocks {D : Q → Set ℝ}
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : IsClosed (D 0))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ s ∈ D 0) :
    Ici 0 ⊆ D 0 := by
  intro t ht
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hs0, hsε, hs⟩ := hsmall ε hε
  let n : ℕ := ⌊t/s⌋₊
  have hnle : (n : ℝ)*s ≤ t :=
    (le_div_iff₀ hs0).mp (Nat.floor_le (div_nonneg ht hs0.le))
  have hnlt : t < ((n : ℝ)+1)*s :=
    (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one _)
  have hw : (n : ℝ)*s ∈ D 0 := by
    simpa using (multiple_mem hzero hadd hs n)
  refine ⟨(n : ℝ)*s, hw, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hnle)]
  nlinarith

/-- Finite labels can be removed by one common repetition count.
Actual positive clocks may carry arbitrary, varying labels. -/
theorem zero_ray_of_small_labelled_clocks [Fintype Q] {D : Q → Set ℝ}
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : IsClosed (D 0))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ (g : Q) (s : ℝ), 0 < s ∧ s < ε ∧ s ∈ D g) :
    Ici 0 ⊆ D 0 := by
  apply zero_ray_of_small_clocks hzero hclosed hadd
  intro ε hε
  have hcard : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨g, s, hs0, hsε, hs⟩ := hsmall (ε / Fintype.card Q) (div_pos hε hcard)
  refine ⟨(Fintype.card Q : ℝ)*s, mul_pos hcard hs0, ?_, ?_⟩
  · have hp := (lt_div_iff₀ hcard).mp hsε
    nlinarith
  · simpa using (multiple_mem hzero hadd hs (Fintype.card Q))

/-- Once the identity ray is present, every fibre is an actual upper set. -/
theorem fibres_upper_of_zero_ray {D : Q → Set ℝ}
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    (hray : Ici 0 ⊆ D 0) : ∀ q, IsUpperSet (D q) := by
  intro q s t hst hs
  have hz : t-s ∈ D 0 := hray (sub_nonneg.mpr hst)
  have hh := hadd q 0 s (t-s) hs hz
  simpa using hh

/-- A measurable actual source and one actual clock produce an entire
full-label conductor; all closed endpoints follow from the original closedness. -/
theorem ray_of_dense_source [Fintype Q] (D E : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    (hEm : ∀ q, MeasurableSet (E q)) (hsub : ∀ q, E q ⊆ D q)
    {a d s : ℝ} {g : Q} (had : a ≤ d)
    (hE : ∀ q, E q ⊆ Icc a d)
    (hdense : (d-a)/2 < mass E)
    (hs0 : 0 < s) (hs : s ∈ D g)
    (hwidth : s ≤ 2*(a+2*mass E-d)) :
    ∀ q, Ici (2*(d-mass E)) ⊆ D q := by
  let u : ℝ := d-a-mass E
  have hmass : mass E = d-a-u := by dsimp [u]; ring
  have ho := equal_window_deficit E E hEm hEm had hE hE hmass hmass
  have hinterval (q : Q) : Icc (2*(d-mass E)) (2*(a+mass E)) ⊆ D q := by
    have hopen : Ioo (2*(d-mass E)) (2*(a+mass E)) ⊆ D q := by
      intro t ht
      have hm : t ∈ sumset E E q := by
        apply ho q
        dsimp [u]
        constructor <;> linarith [ht.1, ht.2]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      obtain ⟨x, hx, y, hy, rfl⟩ := hi
      have hh := hadd i (q-i) x y (hsub i hx) (hsub (q-i) hy)
      simpa using hh
    have hneq : 2*(d-mass E) ≠ 2*(a+mass E) := by linarith
    rw [← closure_Ioo hneq]
    exact closure_minimal hopen (hclosed q)
  apply ray_of_interval hzero hadd hs0 hs _ hinterval
  linarith

end Shortcut.W8EX.CoreJia.ActualConductor


