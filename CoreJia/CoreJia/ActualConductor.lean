module
public import CoreJia.RealReflection
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Actual additive rays and real-axis conductors. Every conclusion is pointwise;
closed endpoints and zero-time atoms remain in the original family. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.ActualConductor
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

end CoreJia.ActualConductor

#print axioms CoreJia.ActualConductor.ray_of_interval
#print axioms CoreJia.ActualConductor.ray_of_dense_source

#print axioms CoreJia.ActualConductor.multiple_mem
