module
public import Shortcut.G44G45.Rows
public import Shortcut.G44G45.Seg
public import Shortcut.G44G45.WData.Small
public import Shortcut.G44G45.WData.Dense
public import Shortcut.G44G45.WData.Sparse
public import Shortcut.G44G45.WData.Grid
public import CoreJiaR7Sparse
public import CoreJiaR7BridgeCyc

@[expose] public section


/-!
# G44G45 shortcut: the prime-kernel step on `W* = [2/5, 167/400]` (Prop. 8.55 / G45)

The window `W*` was the one part of `[1/3,1/2]` that the old `UpperStab` cells left to the separate
G45 machinery (`R7Large`, `CoreJiaR7DenseRows`/`SparseCert` certificates, `Active7.Upper`). Following
the round-2 proof (8.55 as a corollary of the relative-stability step 8.53), we pay `W*` with the
*existing* row system `Leanify.UpperStab.Sys` and Bool checker on the new segment `[2/5, 167/400]`
(`Shortcut.G44G45.WData.*`, 528 kernel-checked leaves), with budget line
* `2E = 1/5` (`eS = 0, eI = 84`) for `p ≥ 11` (any target) and for `p ∈ {5,7}`, `ν ∈ pG` (SHORT rows);
* `2 P₇(d) = (360 d - 60)/420` for `p = 7` (any target).

Cut theorems (statements identical to the originals, with `Leanify.CyclicB5.CyclicB5Cap` unfolded,
since `Leanify.CyclicB5.Main` imports the G45 certificate modules):
`stable_cyc_short`, `large_cyc_short`, `relSup_le_P7_cyc_short`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Erdos361.W0Contract

namespace Shortcut.G44G45
open CoreJiaR7Counted Leanify.UpperStab

/-! ## Arithmetic on `W*` -/

/-- The arithmetic statement on `W*` (segment `[2/5, 167/400]`, HALF constants `45 d - 9`). -/
abbrev WArith (md : Mode) (m : ℕ) (sh : Bool) (eS eI : ℤ) : Prop :=
  SArith md m sh (2, 5) (167, 400) 45 (-9) eS eI

theorem wdense_E (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) : WArith denseMode (p - 1) false 0 84 := by
  by_cases hbig : 53 ≤ p
  · exact sArith_of_grid (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      WData.Grid.ok_sg_dense_72_52_E (by omega)
  have hlt : p < 53 := by omega
  interval_cases p
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_11_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_13_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_17_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_19_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_23_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_29_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_31_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_37_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_41_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_43_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Dense.ok_sd_dense_47_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem wsparse_E (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    WArith sparseMode (p - 1) false 0 84 := by
  by_cases hbig : 37 ≤ p
  · exact sArith_of_grid (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      WData.Grid.ok_sg_sparse_32_36_E (by omega)
  have hlt : p < 37 := by omega
  interval_cases p
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_11_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_13_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_17_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_19_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_23_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_29_0_E
  · exact absurd hp (by norm_num)
  · exact sArith_of_direct (by norm_num) (by norm_num) WData.Sparse.ok_sd_sparse_31_0_E
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem w5_dense : WArith denseMode 4 true 0 84 :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_dense_5_1_E
theorem w5_sparse : WArith sparseMode 4 true 0 84 :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_sparse_5_1_E
theorem w7_dense : WArith denseMode 6 true 0 84 :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_dense_7_1_E
theorem w7_sparse : WArith sparseMode 6 true 0 84 :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_sparse_7_1_E
theorem w7P_dense : WArith denseMode 6 false 360 (-60) :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_dense_7_0_P7
theorem w7P_sparse : WArith sparseMode 6 false 360 (-60) :=
  sArith_of_direct (by norm_num) (by norm_num) WData.Small.ok_sd_sparse_7_0_P7

theorem twoB_E (d : ℝ) : twoB 0 84 d = 1 / 5 := by norm_num [twoB]

theorem twoB_P7 (d : ℝ) : twoB 360 (-60) d = 2 * CoreJiaR7.P7 d := by
  unfold twoB CoreJiaR7.P7; push_cast; ring

theorem Hfun_wstar {d : ℝ} (h1 : 2 / 5 ≤ d) (h2 : d ≤ 167 / 400) :
    60 * Hfun d ≤ ((45 : ℤ) : ℝ) * d + ((-9 : ℤ) : ℝ) := by
  have : Hfun d ≤ 3 * d / 4 - 3 / 20 :=
    max_le (by linarith) (max_le le_rfl (by linarith))
  push_cast
  linarith

/-! ## From actual sources -/

section Value
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- **Source value on `W*`.** In the QT residue `2B(d) ≤ L₀` (with `2B ≥ 1/5`), with the `W*`
arithmetic statements at the kernel order: `e + j ≤ 2B(d)`. -/
theorem wvalue (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H) (hH6 : Nat.Coprime (Fintype.card H) 6)
    (B5G : B5Cap G) (hW : CoreJiaR7.WStar d) {sh : Bool} {eS eI : ℤ}
    (hAd : WArith denseMode (Nat.card π.ker - 1) sh eS eI)
    (hAs : WArith sparseMode (Nat.card π.ker - 1) sh eS eI)
    (hpd : 1 / (Nat.card π.ker : ℝ) ≤ d)
    (hsh : sh = true → ∃ g₁ : G, Nat.card π.ker • g₁ = η)
    (hfifth : 1 / 5 ≤ twoB eS eI d) (hqt : twoB eS eI d ≤ L π M d 0)
    (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤ twoB eS eI d := by
  obtain ⟨hW1, hW2⟩ := hW
  have hd0 : 0 < d := by linarith
  have hd2 : d < 1 / 2 := by linarith
  have hd3 : 1 / 3 ≤ d := by linarith
  have hL0 : 0 < L π M d 0 := by linarith
  obtain ⟨I, R, hI, _, L_zero, V_zero, hLI, hVR⟩ := top_indices hπ hM hL0 hj
  have hp1 : Nat.card π.ker - 1 + 1 = Nat.card π.ker := Nat.sub_add_cancel hp.pos
  have hpR : ((Nat.card π.ker - 1 : ℕ) : ℝ) + 1 = (Nat.card π.ker : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) hp1
  have hpos : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  have hshort : sh = true → V π M η d 0 ≤ d - 1 / (2 * (((Nat.card π.ker - 1 : ℕ) : ℝ) + 1)) ∧
      L π M d 0 + V π M η d 0 ≤ 2 * d - 1 / (((Nat.card π.ker - 1 : ℕ) : ℝ) + 1) := by
    intro h
    obtain ⟨g₁, hg₁⟩ := hsh h
    rw [hpR]
    exact ⟨shortR hM hp hg₁ hpd, shortH hM hp hg₁ hpd⟩
  have hV0 : 0 < V π M η d 0 := lt_of_lt_of_le hVR (V_anti (Nat.zero_le R))
  have hWh := whole_counted (η := η) hπ hM B5G hd0 hd2 hV0
  have hlo : ((((2, 5) : ℕ × ℕ).1 : ℕ) : ℝ) / ((((2, 5) : ℕ × ℕ).2 : ℕ) : ℝ) ≤ d := by
    norm_num; linarith
  have hhi : d ≤ ((((167, 400) : ℕ × ℕ).1 : ℕ) : ℝ) / ((((167, 400) : ℕ × ℕ).2 : ℕ) : ℝ) := by
    norm_num; linarith
  have hH := Hfun_wstar hW1 hW2
  by_cases hdense : d / 2 < L π M d 0
  · obtain ⟨hS, hRm, hRI⟩ := sys_dense (η := η) hM hp B5c hd3 hd2.le hdense hI L_zero V_zero hLI hVR
    have hbd := hAd d _ _ I R hS hI hRI (by omega) hlo hhi hH hqt hshort
      (by rw [hp1, hpR]; exact hWh)
    rw [hp1, hpR, exact_S (η := η) (d := d) hπ hM] at hbd
    exact le_of_mul_le_mul_left hbd hpos
  · obtain ⟨hS, hRm, hRI⟩ := sys_sparse (η := η) hM hp B5c hH6 hd3 hd2.le (not_lt.mp hdense)
      (by linarith) (by linarith) (by linarith) L_zero V_zero hLI hVR
    have hbd := hAs d _ _ I R hS hI hRI (by omega) hlo hhi hH hqt hshort
      (by rw [hp1, hpR]; exact hWh)
    rw [hp1, hpR, exact_S (η := η) (d := d) hπ hM] at hbd
    exact le_of_mul_le_mul_left hbd hpos

end Value

section Step
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {d : ℝ}

/-- **Kernel step on `W*`** for any budget `B ≥ R⁺_H(πη)` with `2B ≥ 2B(d) ≥ 1/5`. -/
theorem wrelSup_le (hπ : Function.Surjective π) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6) (B5G : B5Cap G) (η : G) (hW : CoreJiaR7.WStar d)
    {sh : Bool} {eS eI : ℤ}
    (hAd : WArith denseMode (Nat.card π.ker - 1) sh eS eI)
    (hAs : WArith sparseMode (Nat.card π.ker - 1) sh eS eI)
    (hpd : 1 / (Nat.card π.ker : ℝ) ≤ d)
    (hsh : sh = true → ∃ g₁ : G, Nat.card π.ker • g₁ = η)
    {B : ℝ} (hRB : CoreJiaR7.relSup (π η) d ≤ B)
    (hfifth : 1 / 5 ≤ twoB eS eI d) (hB2 : twoB eS eI d ≤ 2 * B) :
    CoreJiaR7.relSup η d ≤ B := by
  have hd0 : 0 ≤ d := by linarith [hW.1]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M', hM', hj, rfl⟩)
  · exact (le_csSup (CoreJiaR7.relValues_bdd _ hd0) (Or.inl rfl)).trans hRB
  · have hq := qt (η := η) hπ hM' hd0 (by linarith [hW.2])
    by_cases hL : L π M' d 0 ≤ 2 * B
    · have : max (2 * CoreJiaR7.relSup (π η) d) (L π M' d 0) ≤ 2 * B := max_le (by linarith) hL
      linarith
    · push Not at hL
      have := wvalue hπ hM' hp B5c hH6 B5G hW hAd hAs hpd hsh hfifth (by linarith) hj
      linarith

theorem tenth_le_relSup (β : H) (hW : CoreJiaR7.WStar d) : 1 / 10 ≤ CoreJiaR7.relSup β d :=
  (one_tenth_le_ordinarySup β hW.1 (by linarith [hW.2])).trans
    (CoreJiaR7.ordinarySup_le_relSup β (by linarith [hW.1]))

theorem coprime_quot (hπ : Function.Surjective π) (hG6 : Nat.Coprime (Fintype.card G) 6) :
    Nat.Coprime (Fintype.card H) 6 := by
  have hc := card_eq_ker_mul π hπ
  exact Nat.Coprime.coprime_dvd_left ⟨Nat.card π.ker, by rw [hc, mul_comm]⟩ hG6

end Step

/-! ## Cut theorems -/

/-- Same statement as `Leanify.CyclicB5.stable_cyc` (with `CyclicB5Cap` unfolded). -/
theorem stable_cyc_short (hB : ∀ (H : Type) [AddCommGroup H] [Fintype H], IsAddCyclic H →
      Nat.Coprime (Fintype.card H) 6 → B5Cap H) :
    ∀ (p : ℕ), (p = 5 ∨ p = 7) → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
      [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
      Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ),
      CoreJiaR7.WStar d → CoreJiaR7.InMul p ν → CoreJiaR7.relSup ν d = CoreJiaR7.relSup (π ν) d := by
  intro p hp G H _ _ _ _ π hc hπ hker hG6 ν d hW hν
  haveI := hc
  have hcH : IsAddCyclic H := CoreJiaR7.isAddCyclic_of_surj π hπ
  have hH6 := coprime_quot hπ hG6
  have hd0 : 0 ≤ d := by linarith [hW.1]
  have hsh : true = true → ∃ g₁ : G, Nat.card π.ker • g₁ = ν := fun _ => by
    obtain ⟨g₁, hg₁⟩ := hν; exact ⟨g₁, by rw [hker]; exact hg₁⟩
  have hten := tenth_le_relSup (π ν) hW
  refine le_antisymm ?_ (relSup_quotient_le hπ ν hd0)
  rcases hp with rfl | rfl
  · exact wrelSup_le hπ (by rw [hker]; norm_num) (hB H hcH hH6) hH6 (hB G hc hG6) ν hW
      (by rw [hker]; exact w5_dense) (by rw [hker]; exact w5_sparse)
      (by rw [hker]; norm_num; linarith [hW.1]) hsh le_rfl (by rw [twoB_E]) (by rw [twoB_E]; linarith)
  · exact wrelSup_le hπ (by rw [hker]; norm_num) (hB H hcH hH6) hH6 (hB G hc hG6) ν hW
      (by rw [hker]; exact w7_dense) (by rw [hker]; exact w7_sparse)
      (by rw [hker]; norm_num; linarith [hW.1]) hsh le_rfl (by rw [twoB_E]) (by rw [twoB_E]; linarith)

/-- Same statement as `Leanify.CyclicB5.large_cyc` (with `CyclicB5Cap` unfolded). -/
theorem large_cyc_short (hB : ∀ (H : Type) [AddCommGroup H] [Fintype H], IsAddCyclic H →
      Nat.Coprime (Fintype.card H) 6 → B5Cap H) :
    ∀ (p : ℕ), p.Prime → 11 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
      [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
      Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ),
      CoreJiaR7.WStar d → CoreJiaR7.relSup ν d = CoreJiaR7.relSup (π ν) d := by
  intro p hp hp11 G H _ _ _ _ π hc hπ hker hG6 ν d hW
  haveI := hc
  have hcH : IsAddCyclic H := CoreJiaR7.isAddCyclic_of_surj π hπ
  have hH6 := coprime_quot hπ hG6
  have hd0 : 0 ≤ d := by linarith [hW.1]
  have hten := tenth_le_relSup (π ν) hW
  have hp11R : (11 : ℝ) ≤ Nat.card π.ker := by rw [hker]; exact_mod_cast hp11
  have hpd : 1 / (Nat.card π.ker : ℝ) ≤ d := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [hW.1]
  refine le_antisymm ?_ (relSup_quotient_le hπ ν hd0)
  exact wrelSup_le hπ (by rw [hker]; exact hp) (hB H hcH hH6) hH6 (hB G hc hG6) ν hW
    (by rw [hker]; exact wdense_E p hp hp11) (by rw [hker]; exact wsparse_E p hp hp11)
    hpd (fun h => absurd h (by decide)) le_rfl (by rw [twoB_E]) (by rw [twoB_E]; linarith)


/-- **The kernel step for `p = 7` on `W*`**, any target: `R⁺_G ≤ max(R⁺_H, P₇)`
(cyclic `G`, order prime to 6; replaces `Leanify.Active7.relSup_le_lift7` in this use). -/
theorem relSup_le_seven {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {π : G →+ H} (hπ : Function.Surjective π) (hp7 : Nat.card π.ker = 7) (B5c : B5Cap H)
    (hH6 : Nat.Coprime (Fintype.card H) 6) (B5G : B5Cap G) (η : G) {d : ℝ}
    (hW : CoreJiaR7.WStar d) :
    CoreJiaR7.relSup η d ≤ max (CoreJiaR7.relSup (π η) d) (CoreJiaR7.P7 d) := by
  have hP := CoreJiaR7.one_tenth_le_P7 hW
  exact wrelSup_le hπ (by rw [hp7]; norm_num) B5c hH6 B5G η hW
    (by rw [hp7]; exact w7P_dense) (by rw [hp7]; exact w7P_sparse)
    (by rw [hp7]; norm_num; linarith [hW.1]) (fun h => absurd h (by decide)) (le_max_left _ _)
    (by rw [twoB_P7]; linarith) (by rw [twoB_P7]; linarith [le_max_right (CoreJiaR7.relSup (π η) d) (CoreJiaR7.P7 d)])


end Shortcut.G44G45

#print axioms Shortcut.G44G45.stable_cyc_short
#print axioms Shortcut.G44G45.large_cyc_short
