module
public import A5Low.Truncate
public import A5Low.Normalize

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.A5H

theorem small_divisor_six {g : ℕ} (hg : 0<g) (hhi : g≤3) : g∣6 := by
  have hh : g=1 ∨ g=2 ∨ g=3 := by omega
  rcases hh with rfl | rfl | rfl <;> norm_num

theorem small_divisor_twelve {g : ℕ} (hg : 0<g) (hhi : g≤4) : g∣12 := by
  have hh : g=1 ∨ g=2 ∨ g=3 ∨ g=4 := by omega
  rcases hh with rfl | rfl | rfl | rfl <;> norm_num

theorem integer_U_three (K : AddSubmonoid ℕ) {N u : ℕ}
    (hN : N∉K) (h6 : 6∣N) (hbudget : 3*u≤N) :
    4*((Finset.Icc 1 u).filter (fun k => k∈K)).card≤u+2 := by
  by_cases hP : ((Finset.Icc 1 u).filter (fun k => k∈K)).Nonempty
  · obtain ⟨g,L,B,hg,hL,hcost,hdiv,hcard,h0,hLB,hprim,hB⟩ := normalize_prefix K hP
    by_cases hg4 : 4≤g
    · have hc := prefix_divisor_count K hg hdiv
      nlinarith
    · have hgN := (small_divisor_six hg (by omega)).trans h6
      have hbound : 3*L≤N/g := by
        apply (Nat.le_div_iff_mul_le hg).mpr
        nlinarith
      have hp := primitive_U_three (scaledMonoid K g) (scaledMonoid_avoids K hN hgN)
        hbound hL h0 hLB hB hprim
      have hLu : L≤u := by nlinarith [Nat.mul_le_mul_right L (show 1≤g by omega)]
      omega
  · have hz : ((Finset.Icc 1 u).filter (fun k => k∈K)).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hP)
    rw [hz];omega

theorem integer_U_four (K : AddSubmonoid ℕ) {N u : ℕ}
    (hN : N∉K) (h12 : 12∣N) (hbudget : 4*u≤N) :
    5*((Finset.Icc 1 u).filter (fun k => k∈K)).card≤u+3 := by
  by_cases hP : ((Finset.Icc 1 u).filter (fun k => k∈K)).Nonempty
  · obtain ⟨g,L,B,hg,hL,hcost,hdiv,hcard,h0,hLB,hprim,hB⟩ := normalize_prefix K hP
    by_cases hg5 : 5≤g
    · have hc := prefix_divisor_count K hg hdiv
      nlinarith
    · have hgN := (small_divisor_twelve hg (by omega)).trans h12
      have hbound : 4*L≤N/g := by
        apply (Nat.le_div_iff_mul_le hg).mpr
        nlinarith
      have hp := primitive_U_four (scaledMonoid K g) (scaledMonoid_avoids K hN hgN)
        hbound hL h0 hLB hB hprim
      have hLu : L≤u := by nlinarith [Nat.mul_le_mul_right L (show 1≤g by omega)]
      omega
  · have hz : ((Finset.Icc 1 u).filter (fun k => k∈K)).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hP)
    rw [hz];omega

/-- The complete integer payer, including all small gcd normalizations and
the large-gcd direct count. There are no primitive or per-component guards. -/
theorem integer_low_payment (K : AddSubmonoid ℕ) {N u : ℕ}
    (hN : N∉K) (h12 : 12∣N) (hquarter : N≤4*u) (hthird : 3*u≤N) :
    20*((Finset.Icc 1 u).filter (fun k => k∈K)).card+N≤8*u+12 := by
  by_cases hP : ((Finset.Icc 1 u).filter (fun k => k∈K)).Nonempty
  · obtain ⟨g,L,B,hg,hL,hcost,hdiv,hcard,h0,hLB,hprim,hB⟩ := normalize_prefix K hP
    let r := ((Finset.Icc 1 u).filter (fun k => k∈K)).card
    have hr : 1≤r := Finset.card_pos.mpr hP
    by_cases hg5 : 5≤g
    · have hc := prefix_divisor_count K hg hdiv
      change 20*r+N≤8*u+12
      change g*r≤u at hc
      nlinarith
    · have hgN := (small_divisor_twelve hg (by omega)).trans h12
      have hbound : 3*L≤N/g := by
        apply (Nat.le_div_iff_mul_le hg).mpr
        nlinarith
      have hp := primitive_truncated (scaledMonoid K g) (scaledMonoid_avoids K hN hgN)
        hbound hL h0 hLB hB hprim
      have hrc : B.card-1=r := by dsimp [r];omega
      rw [hrc] at hp
      by_cases hearly : 4*L≤N/g
      · have hle : N/g≤N := Nat.div_le_self _ _
        change 20*r+N≤8*u+12
        omega
      · have hlate : 20*r+N/g≤8*L+12 := by omega
        have hm := Nat.mul_le_mul_left g hlate
        have hcancel : g*(N/g)=N := Nat.mul_div_cancel' hgN
        have hg1 : g-1+1=g := by omega
        have hv : 12*(g-1)≤20*r*(g-1) := Nat.mul_le_mul_right (g-1) (by omega)
        change 20*r+N≤8*u+12
        nlinarith
  · have hz : ((Finset.Icc 1 u).filter (fun k => k∈K)).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hP)
    rw [hz];omega

#print axioms integer_U_three
#print axioms integer_U_four
#print axioms integer_low_payment
end Erdos361.A5Low
