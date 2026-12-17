module
public import W0Lean.Vendor.Kneser
public import Shortcut.W8LOW.Low.S8Table

@[expose] public section


/-! # W8LOW: group combinatorics for (L1)/(L4) of prop:cj-lowcut

On a finite Abelian group `C`:
* `growth`: `L = Stab W ⊆ B ∋ 0`, `B` generates `C`, `L + mB ≠ C` ⇒ `(m+2)|L| ≤ |C|`
  (paper: "`B mod L` generates `C/L`; each addition adds a coset until full");
* `kneser_step`: `X + Y ⊆ B` ⇒ `|X| + |Y| ≤ r - r mod j + j` with `j = |Stab(X+Y)|` (Kneser);
* `stab_hstar`: such a `j` satisfies `j - r mod j ≤ h_*(n, r, J)` (`hstar` of the integer screen). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise
open Finset

namespace Shortcut.W8LOW.Low

variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem stab_sub {X : Finset C} (h0 : (0 : C) ∈ X) : X.addStab ⊆ X := by
  have := Finset.vadd_finset_addStab_subset h0
  simpa using this

theorem stab_dvd {X W : Finset C} (hW : W.Nonempty) (hX : X + W.addStab = X) : W.addStab.card ∣ X.card := by
  have := Finset.card_addStab_dvd_card_add_addStab X W
  rwa [hX] at this


theorem dvd_step {j x y : ℕ} (hx : j ∣ x) (hy : j ∣ y) (hxy : x < y) : x + j ≤ y := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  have : p < q := lt_of_mul_lt_mul_left hxy (Nat.zero_le _)
  nlinarith

theorem eq_univ_of_stab {S B : Finset C} (hS : S.Nonempty) (hgen : AddSubgroup.closure (B : Set C) = ⊤)
    (h : S + B ⊆ S) : S = univ := by
  rw [Finset.add_subset_left_iff hS] at h
  have hle : AddSubgroup.closure (B : Set C) ≤ AddAction.stabilizer C (S : Set C) := by
    rw [AddSubgroup.closure_le, ← Finset.coe_addStab hS]; exact_mod_cast h
  rw [hgen] at hle
  obtain ⟨x, hx⟩ := hS
  apply Finset.eq_univ_of_forall
  intro c
  have hm : (c - x) ∈ AddAction.stabilizer C (S : Set C) := hle (AddSubgroup.mem_top _)
  rw [AddAction.mem_stabilizer_iff] at hm
  have : c ∈ (c - x) +ᵥ (S : Set C) := ⟨x, hx, by simp⟩
  rw [hm] at this; exact_mod_cast this

/-- **growth**: `L = Stab W ⊆ B ∋ 0`, `B` generates, `L + mB ≠ C` ⇒ `(m+2)|L| ≤ |C|` -/
theorem growth (B W : Finset C) (hB0 : (0 : C) ∈ B) (hgen : AddSubgroup.closure (B : Set C) = ⊤)
    (hW : W.Nonempty) (m : ℕ) (hne : W.addStab + m • B ≠ univ) :
    (m + 2) * W.addStab.card ≤ Fintype.card C := by
  set L := W.addStab
  set S : ℕ → Finset C := fun i => L + i • B
  have hLL : L + L = L := Finset.addStab_add_addStab W
  have hper : ∀ i, S i + L = S i := by
    intro i; simp only [S]; rw [add_comm L, add_assoc, hLL, add_comm]
  have hsucc : ∀ i, S (i + 1) = S i + B := by intro i; simp only [S]; rw [succ_nsmul, add_assoc]
  have hmono : ∀ i, S i ⊆ S (i + 1) := by
    intro i; rw [hsucc]; exact Finset.subset_add_left _ hB0
  have hmono' : ∀ i j, i ≤ j → S i ⊆ S j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have hne' : ∀ i ≤ m, S i ≠ univ := by
    intro i hi h; apply hne; exact Finset.eq_univ_of_forall fun c => hmono' i m hi (h ▸ mem_univ c)
  have hSne : ∀ i, (S i).Nonempty := fun i => (hW.addStab).add (Finset.Nonempty.nsmul (⟨0, hB0⟩))
  have hdvd : ∀ i, L.card ∣ (S i).card := fun i => stab_dvd hW (hper i)
  have hclaim : ∀ i ≤ m, (i + 1) * L.card ≤ (S i).card := by
    intro i
    induction i with
    | zero => intro _; simp [S]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hlt : (S i).card < (S (i + 1)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨hmono i, fun heq => ?_⟩
        apply hne' i (by omega)
        apply eq_univ_of_stab (hSne i) hgen
        rw [← hsucc, ← heq]
      have := dvd_step (hdvd i) (hdvd (i + 1)) hlt
      nlinarith
  have hm := hclaim m le_rfl
  have hlt : (S m).card < Fintype.card C := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, hne' m le_rfl⟩)
  have hdu : L.card ∣ Fintype.card C := by
    rw [← Finset.card_univ]; apply stab_dvd hW
    exact Finset.eq_univ_of_forall fun c => Finset.mem_add.2 ⟨c, mem_univ _, 0, (hW.zero_mem_addStab), add_zero c⟩
  have := dvd_step (hdvd m) hdu hlt
  nlinarith

theorem le_sub_mod {j m r : ℕ} (hj : j ∣ m) (hm : m ≤ r) : m ≤ r - r % j := by
  obtain ⟨p, rfl⟩ := hj
  rcases Nat.eq_zero_or_pos j with h | h
  · simp [h]
  have hp : p ≤ r / j := (Nat.le_div_iff_mul_le h).2 (by linarith [mul_comm j p])
  have := Nat.div_add_mod r j
  have e : r - r % j = j * (r / j) := by omega
  rw [e]; exact Nat.mul_le_mul_left j hp

/-- Kneser step of (L4): `X + Y ⊆ B`, `0 ∈ X + Y` ⇒ `|X| + |Y| ≤ r - r mod j + j`, `j = |Stab(X+Y)|` -/
theorem kneser_step {X Y B : Finset C} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : X + Y ⊆ B) :
    X.card + Y.card ≤ B.card - B.card % (X + Y).addStab.card + (X + Y).addStab.card := by
  have hk := Finset.add_kneser X Y
  set St := (X + Y).addStab
  have h0 : (0 : C) ∈ St := (hX.add hY).zero_mem_addStab
  have h1 : X.card ≤ (X + St).card := Finset.card_le_card (Finset.subset_add_left _ h0)
  have h2 : Y.card ≤ (Y + St).card := Finset.card_le_card (Finset.subset_add_left _ h0)
  have hd : St.card ∣ (X + Y).card := stab_dvd (hX.add hY) (Finset.add_addStab _)
  have h3 := le_sub_mod hd (Finset.card_le_card hXY)
  omega

theorem le_foldl_max {β : Type*} (f : β → ℕ) :
    ∀ (l : List β) (init : ℕ), init ≤ l.foldl (fun m j => max m (f j)) init ∧
      ∀ j ∈ l, f j ≤ l.foldl (fun m j => max m (f j)) init
  | [], init => ⟨le_rfl, by simp⟩
  | x :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact le_trans (le_max_right _ _) h1
    · exact h2 j hj

theorem stab_dvd_card {W : Finset C} (hW : W.Nonempty) : W.addStab.card ∣ Fintype.card C := by
  rw [← Finset.card_univ]; apply stab_dvd hW
  exact Finset.eq_univ_of_forall fun c => Finset.mem_add.2 ⟨c, mem_univ _, 0, hW.zero_mem_addStab, add_zero c⟩

theorem zero_mem_nsmul' {B : Finset C} (h : (0 : C) ∈ B) : ∀ m : ℕ, (0 : C) ∈ m • B
  | 0 => by rw [zero_nsmul]; exact Finset.mem_zero.2 rfl
  | m + 1 => by rw [succ_nsmul]; exact Finset.mem_add.2 ⟨0, zero_mem_nsmul' h m, 0, h, add_zero 0⟩

/-- the stabiliser order `j` of (L4) is one of the `j` in `h_*`: `j ∣ J`, `j < r`, `(n-1)j ≤ J` -/
theorem stab_hstar (B W : Finset C) (hB0 : (0 : C) ∈ B) (hgen : AddSubgroup.closure (B : Set C) = ⊤)
    (hW : W.Nonempty) (hLB : W.addStab ⊆ B) {n : ℕ} (hn : 3 ≤ n) (hne : W.addStab + (n - 3) • B ≠ univ) :
    W.addStab.card - B.card % W.addStab.card ≤ hstar n B.card (Fintype.card C) := by
  set L := W.addStab
  have hj1 : 1 ≤ L.card := Finset.card_pos.2 hW.addStab
  have hdiv := stab_dvd_card hW
  have hgr := growth B W hB0 hgen hW (n - 3) hne
  have hjr : L.card < B.card := by
    by_contra hle; push Not at hle
    have hLeq : L = B := Finset.eq_of_subset_of_card_le hLB hle
    have hBB : B + B ⊆ B := by rw [← hLeq]; exact (Finset.addStab_add_addStab W).le
    have hBu := eq_univ_of_stab ⟨0, hB0⟩ hgen hBB
    apply hne
    rw [hLeq, hBu]
    exact Finset.eq_univ_of_forall fun c =>
      Finset.mem_add.2 ⟨c, mem_univ _, 0, zero_mem_nsmul' (mem_univ 0) _, add_zero c⟩
  unfold hstar
  apply (le_foldl_max (fun j => j - B.card % j) _ 0).2
  rw [List.mem_filter, List.mem_range]
  refine ⟨hjr, ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨hj1, Nat.mod_eq_zero_of_dvd hdiv, ?_⟩
  have e : n - 3 + 2 = n - 1 := by omega
  rw [e] at hgr; exact hgr

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.growth
#print axioms Shortcut.W8LOW.Low.kneser_step
#print axioms Shortcut.W8LOW.Low.stab_hstar
