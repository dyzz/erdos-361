module
public import Erdos361.W0.FiniteKneser
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section


/-! Exact equal-mass circle cells for the compact Kneser approximation.
This is the geometric grid, not yet the complete limiting Kneser theorem. -/
noncomputable section
open MeasureTheory Metric Set
namespace Erdos361.W0CircleGrid
variable {p : ℕ} [NeZero p]

abbrev center (i : ZMod p) : UnitAddCircle := ZMod.toAddCircle i

def radius (p : ℕ) : ℝ := 1 / (2*(p:ℝ))

def cell (i : ZMod p) : Set UnitAddCircle := closedBall (center i) (radius p)

private theorem p_pos : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)

/-- Distinct grid centers are separated by at least one cell length. -/
theorem center_spacing {i j : ZMod p} (hij : i≠j) :
    1/(p:ℝ) ≤ dist (center i) (center j) := by
  let z : UnitAddCircle := center (i-j)
  have hz : z≠0 := by simpa [z,center,sub_eq_zero] using hij
  have hk : p • z = 0 := by
    dsimp [z,center]
    rw [← map_nsmul]
    simp [nsmul_eq_mul]
  have hf : IsOfFinAddOrder z := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p,Nat.pos_of_ne_zero (NeZero.ne p),hk⟩
  have hn : addOrderOf z ≤ p := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne p))
    (addOrderOf_dvd_of_nsmul_eq_zero hk)
  have hr := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hz
  rw [nsmul_eq_mul] at hr
  have hnr : (addOrderOf z:ℝ)≤p := by exact_mod_cast hn
  have hprod := mul_le_mul_of_nonneg_right hnr (norm_nonneg z)
  have hh : 1/(p:ℝ)≤‖z‖ := (div_le_iff₀ p_pos).mpr (by nlinarith)
  simpa [z,center,map_sub,dist_eq_norm] using hh

theorem cell_volume (i : ZMod p) : volume (cell i) = ENNReal.ofReal (1/(p:ℝ)) := by
  rw [cell,AddCircle.volume_closedBall]
  have hp1 : (1:ℝ)≤p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hrad : 2*radius p=1/(p:ℝ) := by unfold radius; ring
  rw [hrad,min_eq_right ((div_le_iff₀ p_pos).mpr (by linarith))]

theorem cells_ae_disjoint {i j : ZMod p} (hij : i≠j) : AEDisjoint volume (cell i) (cell j) := by
  have hrad : radius p+radius p=1/(p:ℝ) := by unfold radius; ring
  have hd := ball_disjoint_ball (show radius p+radius p≤dist (center i) (center j) by
    rw [hrad]; exact center_spacing hij)
  exact hd.aedisjoint.congr AddCircle.closedBall_ae_eq_ball AddCircle.closedBall_ae_eq_ball

/-- Any finite collection of cells has exactly its cardinality times 1/p mass.
Shared closed endpoints are null, hence do not change this equality. -/
theorem cells_volume (S : Finset (ZMod p)) :
    volume (⋃ i∈S,cell i) = ENNReal.ofReal ((S.card:ℝ)/(p:ℝ)) := by
  rw [measure_biUnion_finset₀
    (fun i _ j _ hij => cells_ae_disjoint hij)
    (fun i _ => (measurableSet_closedBall : MeasurableSet (cell i)).nullMeasurableSet)]
  simp only [cell_volume,Finset.sum_const]
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul,mul_one_div]

theorem zero_mem_cell : (0:UnitAddCircle)∈cell (0:ZMod p) := by
  simp [cell,center,radius,p_pos.le]

/-- Three-cell error bound for rounding a sum. -/
theorem sum_close {i j : ZMod p} {x y z : UnitAddCircle}
    (hx : x∈cell i) (hy : y∈cell j) (hz : z∈cell (i+j)) :
    dist z (x+y) ≤ 3*radius p := by
  have hx' : dist (center i) x≤radius p := by simpa [cell,dist_comm] using hx
  have hy' : dist (center j) y≤radius p := by simpa [cell,dist_comm] using hy
  have hz' : dist z (center i+center j)≤radius p := by
    simpa [cell,center,map_add] using hz
  have hsum := dist_add_add_le (center i) (center j) x y
  have ht := dist_triangle z (center i+center j) (x+y)
  linarith

/-- The closed cells cover every circle point, not merely almost every point. -/
theorem cells_cover : (⋃ i : ZMod p,cell i) = Set.univ := by
  let U : Set UnitAddCircle := ⋃ i : ZMod p,cell i
  have hc : IsClosed U := isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  have hv : volume U=1 := by
    have hh := cells_volume (Finset.univ : Finset (ZMod p))
    simpa [U,ZMod.card,div_self (ne_of_gt (p_pos (p := p)))] using hh
  have hh : volume Uᶜ=0 := by
    rw [measure_compl hc.measurableSet (measure_ne_top _ _),hv]
    simp [AddCircle.measure_univ]
  have he : Uᶜ=∅ := hc.isOpen_compl.eq_empty_of_measure_zero hh
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have : x∈Uᶜ := hx
  rw [he] at this
  exact this

theorem exists_cell (x : UnitAddCircle) : ∃ i : ZMod p,x∈cell i := by
  have hh : x∈⋃ i : ZMod p,cell i := by rw [cells_cover]; trivial
  simpa only [Set.mem_iUnion] using hh

end Erdos361.W0CircleGrid
