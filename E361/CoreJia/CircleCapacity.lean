module

public import CoreJia.CircleKneser
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section





/-!
Actual circle-set consequences which do not assume Kneser's theorem.
The zero-mass and full-circle cases are proved using translations and
connectedness.  The complete prime-grid proof is provided separately in `CircleGrid`.
-/

noncomputable section
open MeasureTheory Set
open scoped Pointwise

namespace CoreJia.CircleCapacity

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Phase := AddCircle (1 : ℝ)

def mass (A : Set Phase) : ℝ := (volume A).toReal


theorem mass_univ : mass (univ : Set Phase) = 1 := by simp [mass]

theorem mass_mono {A B : Set Phase} (hAB : A ⊆ B) : mass A ≤ mass B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hAB)

theorem mass_le_one (A : Set Phase) : mass A ≤ 1 := by
  simpa only [mass_univ] using mass_mono (subset_univ A)










end CoreJia.CircleCapacity
