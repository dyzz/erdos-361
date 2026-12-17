module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import W0Lean.Vendor.Kneser
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section


/-! Finite-grid input for the eventual compact-window argument.
The imported finite Kneser theorem is attributed in sources/external/miscyd.
This file does NOT assume or assert its Haar-measure limit. -/
noncomputable section
open scoped Pointwise
namespace Erdos361.W0FiniteKneser

/-- If the sumset contains zero but omits one point on the prime cyclic axis,
its stabilizer injects into the finite label group. Kneser therefore loses at
most |Q| points, uniformly in the prime. -/
theorem missing_axis_bound {p : ℕ} [Fact p.Prime]
    {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    (A B : Finset (ZMod p × Q)) (hA : 0 ∈ A) (hB : 0 ∈ B)
    (ξ : ZMod p) (hmiss : (ξ, (0 : Q)) ∉ A+B) :
    A.card+B.card ≤ (A+B).card + Fintype.card Q := by
  classical
  let S := A+B
  have hzero : (0 : ZMod p × Q) ∈ S := by
    simpa using Finset.add_mem_add hA hB
  have hne : S.Nonempty := ⟨0,hzero⟩
  let H : AddSubgroup (ZMod p × Q) := AddAction.stabilizer _ (S : Set (ZMod p × Q))
  have hco : (S.addStab : Set (ZMod p × Q)) = H := Finset.coe_addStab hne
  have hHmem {z : ZMod p × Q} (hz : z ∈ H) : z ∈ S := by
    have hzf : z ∈ S.addStab := by change z ∈ (S.addStab : Set _); rw [hco]; exact hz
    have hh := Finset.add_mem_add hzf hzero
    simpa only [add_zero, Finset.addStab_add] using hh
  have hker {z : ZMod p × Q} (hz : z ∈ H) (hz0 : z.2=0) : z.1=0 := by
    by_contra hzn
    let n : ℕ := (ξ / z.1).val
    have hn : n • z ∈ H := H.nsmul_mem hz n
    have heq : n • z = (ξ, (0 : Q)) := by
      apply Prod.ext
      · change n • z.1 = ξ
        dsimp [n]
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hzn]
      · change n • z.2 = 0
        rw [hz0, nsmul_zero]
    rw [heq] at hn
    exact hmiss (hHmem hn)
  have hcard : S.addStab.card ≤ Fintype.card Q := by
    apply Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd (fun _ _ => Finset.mem_univ _)
    intro x hx y hy hxy
    have hxH : x ∈ H := by change x ∈ (H : Set _); rw [← hco]; exact hx
    have hyH : y ∈ H := by change y ∈ (H : Set _); rw [← hco]; exact hy
    have hdiff : (x-y).2=0 := by change x.2-y.2=0; exact sub_eq_zero.mpr hxy
    have hfst := hker (H.sub_mem hxH hyH) hdiff
    apply Prod.ext
    · exact sub_eq_zero.mp hfst
    · exact hxy
  have hHne : S.addStab.Nonempty := hne.addStab
  have ha := Finset.card_le_card_add_right (s := A) hHne
  have hb := Finset.card_le_card_add_right (s := B) hHne
  have hk := Finset.add_kneser A B
  change A.card+B.card ≤ S.card+Fintype.card Q
  exact (add_le_add ha hb).trans (hk.trans (Nat.add_le_add_left hcard S.card))

end Erdos361.W0FiniteKneser
