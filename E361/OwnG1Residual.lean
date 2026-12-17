module
public import A5Low.Main
public import A5H.OddWindow
public import A5Payment.HalfDensity
public import A5Equality.Main

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace OwnG1
open Erdos361.Final Erdos361.W0Contract

/-- A contract-level residual, not a new all-A5 upper bound. The original
smaller-order induction and actual II witness are retained literally. -/
theorem ii_excess_forces_residual {n : ℕ} [NeZero n] (h5 : ¬5 ∣ n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : Erdos361.A5Payment.SmallerUpper (5*n))
    {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2)
    (hII : ∃ τ : ℝ, τ∈D 4 η ∧ τ<1)
    (hexcess : max (stair 5 d) (cyclicCandidate n η.val d) < layerMass 4 D d) :
    1/3<d ∧ (2 ∣ n ∨ 13/28<d) ∧ prefixMass (D 0) d<d/2 := by
  have hlow : 1/3<d := by
    by_contra hn
    have pay := Erdos361.A5Low.low_window h5 hD hd.le (le_of_not_gt hn)
    exact (not_le_of_gt hexcess) pay
  have hwindow : 2 ∣ n ∨ 13/28<d := by
    by_cases heven : 2 ∣ n
    · exact Or.inl heven
    · apply Or.inr
      by_contra hn
      have pay := Erdos361.A5H.odd_window heven h5 hD ih hlow.le (le_of_not_gt hn)
      exact (not_le_of_gt hexcess) pay
  have hmass : prefixMass (D 0) d≤d/2 := by
    by_contra hn
    have pay := Erdos361.A5Payment.half_density hD ih hd hdhalf (lt_of_not_ge hn)
    exact (not_le_of_gt hexcess) (pay.trans (le_max_left _ _))
  have hne : prefixMass (D 0) d≠d/2 := by
    intro heq
    have pay := Erdos361.A5Equality.ii_half_density_equality hD hd hdhalf heq hII
    exact (not_le_of_gt hexcess) (pay.trans (le_max_left _ _))
  exact ⟨hlow,hwindow,lt_of_le_of_ne hmass hne⟩

/-- Union of verified whole inputs, retaining every original guard.
This does not subtract the entire historical payer union. -/
theorem ii_paid_union {n : ℕ} [NeZero n] (h5 : ¬5 ∣ n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : Erdos361.A5Payment.SmallerUpper (5*n))
    {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2)
    (hII : ∃ τ : ℝ, τ∈D 4 η ∧ τ<1)
    (hregion : d≤1/3 ∨ (¬2 ∣ n ∧ d≤13/28) ∨ d/2≤prefixMass (D 0) d) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  by_contra hn
  obtain ⟨hlo,hw,hma⟩ := ii_excess_forces_residual h5 hD ih hd hdhalf hII (lt_of_not_ge hn)
  rcases hregion with h | ⟨hodd,hend⟩ | h
  · exact (not_le_of_gt hlo) h
  · rcases hw with heven | hu
    · exact hodd heven
    · exact (not_le_of_gt hu) hend
  · exact (not_le_of_gt hma) h

#print axioms ii_excess_forces_residual
#print axioms ii_paid_union
#check @Erdos361.A5Low.low_window
#check @Erdos361.A5H.odd_window
#check @Erdos361.A5Payment.half_density
#check @Erdos361.A5Payment.odd_half_density
#check @Erdos361.A5Equality.ii_half_density_equality
#check @ii_excess_forces_residual
#check @ii_paid_union
end OwnG1

