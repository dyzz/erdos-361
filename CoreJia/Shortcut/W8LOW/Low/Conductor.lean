module
public import CoreJia.RealReflection
public import W0Lean.Foundations
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section


/-! # W8LOW: copy of the dense conductor (`CoreJia.ActualConductor`, `CoreJia.DenseConductor`)

Verbatim copy (namespace `Shortcut.W8LOW.Cond`) of the declarations of `CoreJia.ActualConductor` and
`CoreJia.DenseConductor` used by `Low/DenseModel.lean` (`ray_of_strict_half_density`), because those two modules are
in the removal list; the copy imports only E361 modules (`CoreJia.RealReflection`, `W0Lean.Foundations`). -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8LOW.Cond
open CoreJia.RealFiniteGrowth CoreJia.RealReflection
section Actual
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


end Actual

-- from CoreJia.DenseConductor
section Dense
open Erdos361.W0Contract Erdos361.W0Foundations

variable {Q : Type*} [Fintype Q]

/-- Positive original prefix mass has a genuine positive-time source. -/
theorem prefix_positive_point (D : Q → Set ℝ) {d : ℝ}
    (hp : 0 < prefixMass D d) :
    ∃ (g : Q) (t : ℝ), t ∈ D g ∧ 0 < t ∧ t ≤ d := by
  classical
  by_contra hn
  have hsub (g : Q) : D g ∩ Icc 0 d ⊆ ({0} : Set ℝ) := by
    intro t ht
    have hnot : ¬ 0 < t := fun h => hn ⟨g, t, ht.1, h, ht.2.2⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hnot) ht.2.1)
  have hz (g : Q) : intervalMass (D g) d = 0 := by
    have hm : volume (D g ∩ Icc 0 d) ≤ volume ({0} : Set ℝ) := measure_mono (hsub g)
    have hm0 : volume (D g ∩ Icc 0 d) = 0 :=
      le_antisymm (by simpa using hm) bot_le
    simp [intervalMass, hm0]
  have : prefixMass D d = 0 := by simp [prefixMass, hz]
  linarith

/-- Finite closed fibres with some positive source have either arbitrarily
small positive clocks or an attained global positive minimum. -/
theorem small_clocks_or_minimum (D : Q → Set ℝ)
    (hclosed : ∀ q, IsClosed (D q))
    (hpositive : ∃ (g : Q) (t : ℝ), 0 < t ∧ t ∈ D g) :
    (∀ ε : ℝ, 0 < ε → ∃ (g : Q) (t : ℝ), 0 < t ∧ t < ε ∧ t ∈ D g) ∨
    ∃ (a : ℝ) (g : Q), 0 < a ∧ a ∈ D g ∧
      ∀ (h : Q) (t : ℝ), t ∈ D h → 0 < t → a ≤ t := by
  classical
  by_cases hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ (g : Q) (t : ℝ), 0 < t ∧ t < ε ∧ t ∈ D g
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    obtain ⟨ε, hε, he⟩ := hsmall
    have hbound (g : Q) (t : ℝ) (ht : t ∈ D g) (ht0 : 0 < t) : ε ≤ t := by
      by_contra hn
      exact he g t ht0 (lt_of_not_ge hn) ht
    let S : Set ℝ := (⋃ g : Q, D g) ∩ Ici ε
    have hc : IsClosed S := (isClosed_iUnion_of_finite hclosed).inter isClosed_Ici
    obtain ⟨g, t, ht0, ht⟩ := hpositive
    have hn : S.Nonempty := ⟨t, Set.mem_iUnion.mpr ⟨g, ht⟩, hbound g t ht ht0⟩
    have hbelow : BddBelow S := ⟨ε, fun _ h => h.2⟩
    have hm := hc.isLeast_csInf hn hbelow
    obtain ⟨g0, hg0⟩ := Set.mem_iUnion.mp hm.1.1
    refine ⟨sInf S, g0, hε.trans_le hm.1.2, hg0, ?_⟩
    intro h u hu hu0
    exact hm.2 ⟨Set.mem_iUnion.mpr ⟨h, hu⟩, hbound h u hu hu0⟩

/-- Passing to a positive-minimum source preserves the exact original prefix
mass. The original zero-time points are not removed from D. -/
theorem positive_minimum_mass (D : Q → Set ℝ) {a d : ℝ} (ha : 0 < a)
    (hmin : ∀ (g : Q) (t : ℝ), t ∈ D g → 0 < t → a ≤ t) :
    mass (fun g => D g ∩ Icc a d) = prefixMass D d := by
  have he (g : Q) : volume (D g ∩ Icc a d) = volume (D g ∩ Icc 0 d) := by
    apply le_antisymm
    · exact measure_mono (fun _ h => ⟨h.1, ha.le.trans h.2.1, h.2.2⟩)
    · have hsub : D g ∩ Icc 0 d ⊆ (D g ∩ Icc a d) ∪ ({0} : Set ℝ) := by
        intro t ht
        by_cases hz : t = 0
        · exact Or.inr (Set.mem_singleton_iff.mpr hz)
        · exact Or.inl ⟨ht.1, hmin g t ht.1 (lt_of_le_of_ne ht.2.1 (Ne.symm hz)), ht.2.2⟩
      calc
        volume (D g ∩ Icc 0 d) ≤ volume ((D g ∩ Icc a d) ∪ ({0} : Set ℝ)) :=
          measure_mono hsub
        _ ≤ volume (D g ∩ Icc a d) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = volume (D g ∩ Icc a d) := by simp
  unfold mass prefixMass intervalMass
  simp_rw [he]

/-- The complete half-dense positive-minimum branch gives the actual full
conductor at the sharp location 2(d-M). -/
theorem ray_of_positive_minimum [AddCommGroup Q] (D : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {d a : ℝ} {g : Q} (hd : 0 < d) (ha : 0 < a) (haD : a ∈ D g)
    (hmin : ∀ (h : Q) (t : ℝ), t ∈ D h → 0 < t → a ≤ t)
    (hdense : d/2 ≤ prefixMass D d) :
    ∀ h, Ici (2*(d-prefixMass D d)) ⊆ D h := by
  have hp : 0 < prefixMass D d := by linarith
  obtain ⟨h, t, ht, ht0, htd⟩ := prefix_positive_point D hp
  have had : a ≤ d := (hmin h t ht ht0).trans htd
  let E : Q → Set ℝ := fun h => D h ∩ Icc a d
  have hmass : mass E = prefixMass D d := positive_minimum_mass D ha hmin
  have hg := ray_of_dense_source D E hzero hclosed hadd
    (fun h => ((hclosed h).inter isClosed_Icc).measurableSet)
    (fun _ _ h => h.1) had (fun _ _ h => h.2)
    (show (d-a)/2 < mass E by rw [hmass]; linarith)
    ha haD (show a ≤ 2*(a+2*mass E-d) by rw [hmass]; linarith)
  simpa only [hmass] using hg

/-- All strictly half-dense original additive families have the true full
label conductor. There is no positive-minimum hypothesis and no R0 price bank. -/
theorem ray_of_strict_half_density [AddCommGroup Q] (D : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {d : ℝ} (hd : 0 < d) (hdense : d/2 < prefixMass D d) :
    ∀ h, Ici (2*(d-prefixMass D d)) ⊆ D h := by
  have hp : 0 < prefixMass D d := by linarith
  obtain ⟨g, t, ht, ht0, _⟩ := prefix_positive_point D hp
  rcases small_clocks_or_minimum D hclosed ⟨g, t, ht0, ht⟩ with hsmall | hmin
  · let E : Q → Set ℝ := fun h => D h ∩ Icc 0 d
    have hmass : mass E = prefixMass D d := rfl
    have hw : 0 < 2*(2*prefixMass D d-d) := by linarith
    obtain ⟨h, s, hs0, hswidth, hs⟩ := hsmall _ hw
    have hg := ray_of_dense_source D E hzero hclosed hadd
      (fun h => ((hclosed h).inter isClosed_Icc).measurableSet)
      (fun _ _ h => h.1) hd.le (fun _ _ h => h.2)
      (show (d-0)/2 < mass E by simpa only [hmass, sub_zero] using hdense)
      hs0 hs (show s ≤ 2*(0+2*mass E-d) by rw [hmass]; linarith)
    simpa only [hmass] using hg
  · obtain ⟨a, h, ha, haD, hmin⟩ := hmin
    exact ray_of_positive_minimum D hzero hclosed hadd hd ha haD hmin hdense.le

end Dense

end Shortcut.W8LOW.Cond

#print axioms Shortcut.W8LOW.Cond.ray_of_strict_half_density
