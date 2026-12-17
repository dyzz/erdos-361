module
public import Leanify.Exit3.MG
public import Erdos361Final.Models
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-! merged module `Leanify.Exit3.ExitSource` (cj_cluster): `Leanify.Exit3.Fibre`, `Leanify.Exit3.FibreMass`, `Leanify.Exit3.Rows`, `Leanify.Exit3.RowsMG`, `Leanify.Exit3.ExitSource` -/

section
-- from `Leanify.Exit3.Fibre`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators Pointwise

namespace Leanify.Exit3

variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]







section Source

variable (Ω : G → Set ℝ) (π : G →+ H)






variable {Ω}




end Source

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.FibreMass`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Leanify.Exit3

variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]







end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.Rows`
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Leanify.Exit3



variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

section Rows

variable {Ω : G → Set ℝ} {ν : G} (hΩ : Erdos361.Final.TargetAdmissible Ω ν)
  (π : G →+ H) (hs : Function.Surjective π) (hk : Nat.card π.ker = 3)

include hΩ hs hk



end Rows

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.RowsMG`
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Leanify.Exit3





variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

section Setting

variable {Ω : G → Set ℝ} {ν : G} (hΩ : Erdos361.Final.TargetAdmissible Ω ν)
  (π : G →+ H) (hs : Function.Surjective π) (hk : Nat.card π.ker = 3)

include hΩ hs hk












end Setting

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.ExitSource`
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Leanify.Exit3





theorem intervalMass_le {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) :
    Erdos361.W0Contract.intervalMass A d ≤ d := by
  unfold Erdos361.W0Contract.intervalMass
  have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) (Set.inter_subset_right : A ∩ Icc 0 d ⊆ Icc 0 d))
  rwa [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hd] at this

theorem le_envelope {k : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    Erdos361.W0Contract.intervalMass (Erdos361.W0Contract.gamma k) d ≤
      Erdos361.W0Contract.envelope d :=
  le_csSup ⟨d, by rintro _ ⟨j, rfl⟩; exact intervalMass_le hd⟩ ⟨k, rfl⟩

theorem intervalMass_ge_of_subset {A S : Set ℝ} {d : ℝ} (hS : S ⊆ A ∩ Icc 0 d) :
    (volume S).toReal ≤ Erdos361.W0Contract.intervalMass A d :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right)) (measure_mono hS)

/-- `E ≥ 3/28` for `d ≥ 3/7` (the band `Γ₇`, Lean index 6). -/
theorem envelope_ge_three_28 {d : ℝ} (hd : 3 / 7 ≤ d) :
    3 / 28 ≤ Erdos361.W0Contract.envelope d := by
  set S := Ioo (1 / 8 : ℝ) (1 / 7) ∪ Ioo (2 / 8 : ℝ) (2 / 7) ∪ Ioo (3 / 8 : ℝ) (3 / 7)
  have hS : S ⊆ Erdos361.W0Contract.gamma 6 ∩ Icc 0 d := by
    have hj : ∀ j : ℕ, j ≤ 2 → Ioo (((j : ℝ) + 1) / 8) (((j : ℝ) + 1) / 7) ⊆
        Erdos361.W0Contract.gamma 6 ∩ Icc 0 d := by
      intro j hj t ht
      refine ⟨Set.mem_iUnion.mpr ⟨j, ?_⟩, ?_, ?_⟩
      · show t ∈ Ioo (((j : ℝ) + 1) / (((6 : ℕ) : ℝ) + 2)) (((j : ℝ) + 1) / (((6 : ℕ) : ℝ) + 1))
        norm_num
        exact ht
      · have : (0 : ℝ) < ((j : ℝ) + 1) / 8 := by positivity
        linarith [ht.1]
      · have hjR : (j : ℝ) ≤ 2 := by exact_mod_cast hj
        have : ((j : ℝ) + 1) / 7 ≤ 3 / 7 := by linarith
        linarith [ht.2]
    intro t ht
    rcases ht with (ht | ht) | ht
    · exact hj 0 (by norm_num) (by norm_num at ht ⊢; exact ht)
    · exact hj 1 (by norm_num) (by norm_num at ht ⊢; exact ht)
    · exact hj 2 (by norm_num) (by norm_num at ht ⊢; exact ht)
  have hvol : (volume S).toReal = 3 / 28 := by
    have d1 : Disjoint (Ioo (1 / 8 : ℝ) (1 / 7) ∪ Ioo (2 / 8 : ℝ) (2 / 7)) (Ioo (3 / 8 : ℝ) (3 / 7)) := by
      rw [Set.disjoint_left]
      rintro t (ht | ht) ht'
      · linarith [ht.2, ht'.1]
      · linarith [ht.2, ht'.1]
    have d2 : Disjoint (Ioo (1 / 8 : ℝ) (1 / 7)) (Ioo (2 / 8 : ℝ) (2 / 7)) := by
      rw [Set.disjoint_left]
      intro t ht ht'
      linarith [ht.2, ht'.1]
    rw [measure_union d1 measurableSet_Ioo, measure_union d2 measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have := intervalMass_ge_of_subset hS
  rw [hvol] at this
  exact this.trans (le_envelope (by linarith))

/-- `E ≥ d - 1/3` for `1/3 ≤ d ≤ 1/2` (the band `Γ₂`, Lean index 1). -/
theorem envelope_ge_sub_third {d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    d - 1 / 3 ≤ Erdos361.W0Contract.envelope d := by
  have hS : Ioo (1 / 3 : ℝ) d ⊆ Erdos361.W0Contract.gamma 1 ∩ Icc 0 d := by
    intro t ht
    refine ⟨Set.mem_iUnion.mpr ⟨0, ?_⟩, by linarith [ht.1], ht.2.le⟩
    simp only [Erdos361.W0Contract.gamma, Nat.cast_zero, zero_add, Nat.cast_one]
    exact ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
  have := intervalMass_ge_of_subset hS
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at this
  exact this.trans (le_envelope (by linarith))


variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]


end Leanify.Exit3
end
end
