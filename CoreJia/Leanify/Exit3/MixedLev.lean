module
public import Leanify.Cyclic3C.LevCosets_Ms0

@[expose] public section


/-!
# M1: mixed Lev increment through a finite quotient (2026-11-13)

`|X + k•A| - |X + (k-1)•A| ≥ min (|G|) (|f X| + k (|f A| - 1))`, for `0, l ∈ A`, `f l = 0`
and `f A` generating `G`. This is the finite-quotient form of Lev's Addendum (J. Number
Theory 65 (1997)), generalizing `Leanify.Cyclic3C.increment_of_finite_quotient`
(the case `X = A`). Proof: finite Kneser on the saturated mixed partial sums, one new
lifted coset, and the positive-shift residue count.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Pointwise

namespace Leanify.Exit3
open Leanify.Cyclic3C

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem addStab_saturated_mixed (X A : Finset G) (hX : X.Nonempty) (hA : A.Nonempty)
    (k j : ℕ) (hj : j ≤ k) :
    (X + j • A + (X + k • A).addStab).addStab = (X + k • A).addStab := by
  set H := (X + k • A).addStab with hHdef
  have hZ : (X + k • A).Nonempty := hX.add hA.nsmul
  have hH : H.Nonempty := hZ.addStab
  have hHH : H + H = H := Finset.addStab_add_addStab _
  apply Finset.Subset.antisymm
  · have hh := Finset.subset_addStab_add_left (s := X + j • A + H) (t := (k - j) • A) hA.nsmul
    have heq : (X + j • A + H) + (k - j) • A = X + k • A := by
      calc (X + j • A + H) + (k - j) • A = (X + (j • A + (k - j) • A)) + H := by
            rw [add_right_comm, add_assoc X]
        _ = (X + k • A) + H := by rw [← add_nsmul, Nat.add_sub_of_le hj]
        _ = X + k • A := Finset.add_addStab _
    rw [heq] at hh
    exact hh
  · apply (Finset.add_subset_left_iff ((hX.add hA.nsmul).add hH)).mp
    rw [add_assoc, hHH]

/-- Mixed iterated Kneser: `|X+H| + k |A+H| ≤ |X + k•A| + k |H|`, `H` the stabilizer. -/
theorem mixed_kneser (X A : Finset G) (hX : X.Nonempty) (hA : A.Nonempty) (k : ℕ) :
    (X + (X + k • A).addStab).card + k * (A + (X + k • A).addStab).card ≤
      (X + k • A).card + k * (X + k • A).addStab.card := by
  set H := (X + k • A).addStab with hHdef
  have hHH : H + H = H := Finset.addStab_add_addStab _
  have hs : ∀ j, j ≤ k →
      (X + H).card + j * (A + H).card ≤ (X + j • A + H).card + j * H.card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjk
        have ih' := ih (by omega)
        have hsum : (X + j • A + H) + (A + H) = X + (j + 1) • A + H := by
          rw [add_add_add_comm, hHH, succ_nsmul, ← add_assoc]
        have hstab : ((X + j • A + H) + (A + H)).addStab = H := by
          rw [hsum]
          exact addStab_saturated_mixed X A hX hA k (j + 1) hjk
        have hk := Finset.add_kneser (X + j • A + H) (A + H)
        rw [hstab, hsum, add_assoc (X + j • A) H H, hHH, add_assoc A H H, hHH] at hk
        nlinarith
  have hmain := hs k le_rfl
  simpa only [H, Finset.add_addStab] using hmain


/-- **M1. Mixed Lev increment through a finite quotient.** -/
theorem mixed_increment_of_finite_quotient
    [Fintype G] (X A : Finset ℕ) (f : ℕ →+ G) (l : ℕ) (hl : 0 < l)
    (hX : X.Nonempty) (h0 : 0 ∈ A) (hlA : l ∈ A) (hfl : f l = 0)
    (hgen : AddSubgroup.closure (A.image f : Set G) = ⊤)
    (k : ℕ) (hk : 1 ≤ k) :
    (X + (k - 1) • A).card +
        min (Fintype.card G) ((X.image f).card + k * ((A.image f).card - 1)) ≤
      (X + k • A).card := by
  classical
  let A' := A.image f
  let X' := X.image f
  let B := X + (k - 1) • A
  let C := X + k • A
  let Y := X' + (k - 1) • A'
  let Z := X' + k • A'
  have hA0 : (0 : G) ∈ A' := Finset.mem_image.mpr ⟨0, h0, map_zero f⟩
  have hAne : A'.Nonempty := ⟨0, hA0⟩
  have hXne' : X'.Nonempty := hX.image f
  have hZne : Z.Nonempty := hXne'.add hAne.nsmul
  have hkA : (k - 1) • A + A = k • A := by
    rw [← succ_nsmul, Nat.sub_add_cancel hk]
  have hkA' : (k - 1) • A' + A' = k • A' := by
    rw [← succ_nsmul, Nat.sub_add_cancel hk]
  have hBC : B ⊆ C := by
    change X + (k - 1) • A ⊆ X + k • A
    rw [← hkA, ← add_assoc]
    exact Finset.subset_add_left _ h0
  have hmapB : B.image f = Y := by
    change (X + (k - 1) • A).image f = X.image f + (k - 1) • A.image f
    rw [Finset.image_add, Finset.image_nsmul]
  have hmapC : C.image f = Z := by
    change (X + k • A).image f = X.image f + k • A.image f
    rw [Finset.image_add, Finset.image_nsmul]
  have hshift : ∀ b ∈ B, b + l ∈ C := by
    intro b hb
    have ht : b + l ∈ (X + (k - 1) • A) + A := Finset.add_mem_add hb hlA
    change b + l ∈ X + k • A
    rwa [← hkA, ← add_assoc]
  have hperiod : ∀ b, f (b + l) = f b := by simp [map_add, hfl]
  have him : (C \ B).image f = C.image f :=
    image_sdiff_eq_of_positive_shift f B C l hl hBC hshift hperiod
  change B.card + min (Fintype.card G) (X'.card + k * (A'.card - 1)) ≤ C.card
  by_cases hZall : Z = Finset.univ
  · have hc : ((C \ B).image f).card ≤ (C \ B).card := Finset.card_image_le
    rw [him, hmapC, hZall, Finset.card_univ] at hc
    have hp := Finset.card_sdiff_add_card_eq_card hBC
    have hm := min_le_left (Fintype.card G) (X'.card + k * (A'.card - 1))
    omega
  let H : AddSubgroup G := AddAction.stabilizer G (Z : Set G)
  let Hf := subgroupFinset H
  have hcoeH : (Z.addStab : Set G) = (H : Set G) := Finset.coe_addStab hZne
  have hHfin : Hf = Z.addStab := by
    ext x
    change x ∈ subgroupFinset H ↔ x ∈ (Z.addStab : Set G)
    rw [mem_subgroupFinset, hcoeH]
    rfl
  have hYZ : Y ⊆ Z := by
    change X' + (k - 1) • A' ⊆ X' + k • A'
    rw [← hkA', ← add_assoc]
    exact Finset.subset_add_left _ hA0
  have hPZ : Y + Hf ⊆ Z := by
    calc Y + Hf ⊆ Z + Hf := Finset.add_subset_add_right hYZ
      _ = Z := by rw [hHfin, Finset.add_addStab]
  have hYPA : (Y + Hf) + A' = Z := by
    change (X' + (k - 1) • A' + Hf) + A' = X' + k • A'
    rw [add_right_comm, add_assoc X', hkA', hHfin]
    exact Finset.add_addStab _
  obtain ⟨c, hcZ, hcP⟩ : ∃ c, c ∈ Z ∧ c ∉ Y + Hf := by
    apply Finset.not_subset.mp
    intro hzP
    have heq : Y + Hf = Z := Finset.Subset.antisymm hPZ hzP
    have hZA : Z + A' = Z := by rwa [heq] at hYPA
    have hAstab : A' ⊆ Z.addStab := (Finset.add_subset_left_iff hZne).mp hZA.le
    have hAH : (A' : Set G) ⊆ (H : Set G) := by
      intro x hx
      rw [← hcoeH]
      exact hAstab hx
    have hcl : AddSubgroup.closure (A' : Set G) ≤ H := (AddSubgroup.closure_le H).mpr hAH
    rw [show AddSubgroup.closure (A' : Set G) = ⊤ from hgen] at hcl
    have hHtop : H = ⊤ := top_unique hcl
    apply hZall
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    have hxH : x ∈ H := by rw [hHtop]; trivial
    have hxstab : x ∈ Z.addStab := by
      change x ∈ (Z.addStab : Set G)
      rwa [hcoeH]
    obtain ⟨z, hz⟩ := hZne
    have ht := Finset.add_mem_add hxstab hz
    have hsub : Z.addStab + Z ⊆ Z := by rw [add_comm, Finset.add_addStab]
    have hxz := hsub ht
    -- x = (x + z) - z with z ∈ Z; use stabilizer closure under negation
    have hnz : -z + (x + z) = x := by abel
    have hmem : (x + z) ∈ Z := hxz
    have hstab_neg : -z ∈ Z.addStab ∨ True := Or.inr trivial
    clear hstab_neg
    -- simpler: x ∈ Z since Z + Z.addStab = Z and 0 ∈ Z when 0 ∈ X'? use translate
    have hZH : ∀ y ∈ Z, ∀ g : G, g ∈ H → y + g ∈ Z := by
      intro y hy g hg
      have hg' : g ∈ Z.addStab := by
        change g ∈ (Z.addStab : Set G)
        rwa [hcoeH]
      have := Finset.add_mem_add hy hg'
      rwa [Finset.add_addStab] at this
    have := hZH z hz (x - z) (by rw [hHtop]; trivial)
    simpa using this
  obtain ⟨x0, hx0, cA, hcA, hcsum⟩ := Finset.mem_add.mp hcZ
  obtain ⟨v, hv⟩ := Finset.mem_nsmul.mp hcA
  let xs : List G := List.ofFn (fun i => (v i : G))
  have hxslen : xs.length = k := List.length_ofFn
  have hxssum : xs.sum = cA := hv
  have hxs : ∀ x ∈ xs, x ∈ A.image f := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (v i).property
  let EA := (xs.map (liftCoset A f H)).sum
  let EX := liftCoset X f H x0
  let E := EX + EA
  have hEAk : EA ⊆ k • A := by
    have hs := list_sum_subset_nsmul A (xs.map (liftCoset A f H)) (by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      intro a ha
      exact ((mem_liftCoset A f H x a).mp ha).1)
    rw [List.length_map, hxslen] at hs
    exact hs
  have hEXX : EX ⊆ X := fun a ha => ((mem_liftCoset X f H x0 a).mp ha).1
  have hEC : E ⊆ C := Finset.add_subset_add hEXX hEAk
  have hEmem : ∀ e ∈ E, f e - c ∈ H := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp he
    have h1 := ((mem_liftCoset X f H x0 a).mp ha).2
    have h2 : f b - cA ∈ H := by simpa only [hxssum] using liftCoset_sum_mem A f H xs b hb
    have he : f (a + b) - c = (f a - x0) + (f b - cA) := by rw [map_add, ← hcsum]; abel
    rw [he]
    exact H.add_mem h1 h2
  have hBE : Disjoint B E := by
    rw [Finset.disjoint_left]
    intro e heB heE
    have hfeY : f e ∈ Y := by
      rw [← hmapB]
      exact Finset.mem_image_of_mem f heB
    have hneg : c - f e ∈ H := by
      simpa only [neg_sub] using H.neg_mem (hEmem e heE)
    apply hcP
    exact Finset.mem_add.mpr
      ⟨f e, hfeY, c - f e, (mem_subgroupFinset H _).mpr hneg, by abel⟩
  have hEimage : E.image f ⊆ ({c} : Finset G) + Hf := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr
      ⟨c, Finset.mem_singleton_self _, f e - c,
        (mem_subgroupFinset H _).mpr (hEmem e he), by abel⟩
  have hEcard : (E.image f).card ≤ Hf.card := by
    have ht := Finset.card_le_card hEimage
    rwa [Finset.card_singleton_add] at ht
  have hcount := card_ge_old_add_image_add_fiber f B C E hBC hEC hBE him
  rw [hmapC] at hcount
  have hcount' : B.card + Z.card + E.card ≤ C.card + Hf.card :=
    hcount.trans (Nat.add_le_add_left hEcard C.card)
  -- fibres of the lifted cosets
  have hfibA := liftCoset_list_card A f H xs hxs
  rw [hxslen] at hfibA
  change k * A'.card + k * Hf.card + 1 ≤ EA.card + k * (A' + Hf).card + k at hfibA
  have hx0' : x0 ∈ X.image f := hx0
  have hfibX := liftCoset_card X f H x0 hx0'
  change X'.card + Hf.card ≤ (X' + Hf).card + EX.card at hfibX
  have hEXne : EX.Nonempty := liftCoset_nonempty X f H x0 hx0'
  have hEAne : EA.Nonempty := list_sum_nonempty _ (by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact liftCoset_nonempty A f H x (hxs x hx))
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hEXne hEAne
  change EX.card + EA.card - 1 ≤ E.card at hcd
  have hkneser := mixed_kneser X' A' hXne' hAne k
  change (X' + Z.addStab).card + k * (A' + Z.addStab).card ≤ Z.card + k * Z.addStab.card
    at hkneser
  rw [← hHfin] at hkneser
  have hEXpos : 1 ≤ EX.card := Finset.card_pos.mpr hEXne
  have hApos : 1 ≤ A'.card := Finset.card_pos.mpr hAne
  have heqA : A'.card = A'.card - 1 + 1 := by omega
  have hcd' : EX.card + EA.card ≤ E.card + 1 := by omega
  have hmul : k * (A'.card - 1) + k = k * A'.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hApos]
  have hinc : B.card + (X'.card + k * (A'.card - 1)) ≤ C.card := by
    linarith only [hcount', hfibA, hfibX, hcd', hkneser, hmul]
  exact (Nat.add_le_add_left (min_le_right _ _) B.card).trans hinc

/-- **M1, integer form (Lev's Addendum).** For `A ⊆ [0,l]` with `0, l ∈ A`, `gcd A = 1`,
any nonempty `X` and `k ≥ 1`:
`|X + (k-1)•A| + min l (|X mod l| + k (|A| - 2)) ≤ |X + k•A|`. -/
theorem mixed_lev_increment (X A : Finset ℕ) (l : ℕ) (hl : 0 < l) (hX : X.Nonempty)
    (h0 : 0 ∈ A) (hlA : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) (hgcd : A.gcd id = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    (X + (k - 1) • A).card +
        min l ((X.image (fun x : ℕ => (x : ZMod l))).card + k * (A.card - 2)) ≤
      (X + k • A).card := by
  classical
  let : NeZero l := ⟨by omega⟩
  let f : ℕ →+ ZMod l := Nat.castAddMonoidHom (ZMod l)
  have hgen : AddSubgroup.closure (A.image f : Set (ZMod l)) = ⊤ :=
    closure_image_zmod_eq_top hl hgcd
  have hg := mixed_increment_of_finite_quotient X A f l hl hX h0 hlA (by simp [f]) hgen k hk
  have hcard : (A.image f).card + 1 = A.card := card_image_zmod_add_one h0 hlA hl hA
  have hsub : (A.image f).card - 1 = A.card - 2 := by omega
  have hfX : X.image f = X.image (fun x : ℕ => (x : ZMod l)) := by
    ext y; simp [f]
  rw [hfX] at hg
  simpa only [ZMod.card, hsub] using hg

end Leanify.Exit3

