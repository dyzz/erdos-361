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
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Shortcut.W8LOW.Cyc.IteratedKneser
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.FrobeniusNumber

@[expose] public section


/-! merged module `Shortcut.W8LOW.Cyc.LevCosets` (cj_cluster): `Shortcut.W8LOW.Cyc.LevFibers`, `Shortcut.W8LOW.Cyc.LevCosets`, `Shortcut.W8LOW.Cyc.LevIncrement`, `Shortcut.W8LOW.Cyc.LevZMod` -/

section
-- from `Shortcut.W8LOW.Cyc.LevFibers`
@[expose] public section

/-!
Finite fiber lemmas for the one-new-coset proof of Lev's increment theorem.
The statements are elementary and do not use Kneser's theorem.
-/

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

/-- A positive shift preserving residues gives a new point in every residue
already represented in the larger set. -/
theorem image_sdiff_eq_of_positive_shift {β : Type*} [DecidableEq β]
    (f : ℕ → β) (B C : Finset ℕ) (l : ℕ) (hl : 0 < l)
    (_hBC : B ⊆ C) (hshift : ∀ b ∈ B, b + l ∈ C)
    (hf : ∀ b, f (b + l) = f b) :
    (C \ B).image f = C.image f := by
  classical
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image Finset.sdiff_subset
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    by_cases hcB : c ∈ B
    · let F := B.filter (fun b => f b = f c)
      have hF : F.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hcB, rfl⟩⟩
      let b := F.max' hF
      have hbF : b ∈ F := Finset.max'_mem _ _
      have hbB : b ∈ B := (Finset.mem_filter.mp hbF).1
      have hfb : f b = f c := (Finset.mem_filter.mp hbF).2
      have hblC : b + l ∈ C := hshift b hbB
      have hblB : b + l ∉ B := by
        intro hmem
        have hmemF : b + l ∈ F := Finset.mem_filter.mpr ⟨hmem, (hf b).trans hfb⟩
        have hle : b + l ≤ b := Finset.le_max' F (b + l) hmemF
        omega
      exact Finset.mem_image.mpr
        ⟨b + l, Finset.mem_sdiff.mpr ⟨hblC, hblB⟩, (hf b).trans hfb⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcB⟩, rfl⟩

/-- Removing a subset can lose at most one image per removed element. -/
theorem card_image_add_card_le_of_subset {α β : Type*}
    [DecidableEq α] [DecidableEq β] (f : α → β) (E S : Finset α)
    (hES : E ⊆ S) :
    (S.image f).card + E.card ≤ S.card + (E.image f).card := by
  have hdecomp : S = E ∪ (S \ E) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · exact Or.inr ⟨hx, hxE⟩
    · intro hx
      exact hx.elim (fun hx => hES hx) And.left
  have hcard := Finset.card_union_le (E.image f) ((S \ E).image f)
  have hrest : ((S \ E).image f).card ≤ (S \ E).card := Finset.card_image_le
  have hparts := Finset.card_sdiff_add_card_eq_card hES
  rw [← Finset.image_union, ← hdecomp] at hcard
  omega

/-- One exceptionally large new fiber improves the basic residue count.
This is the only cardinality bookkeeping needed in the simplified Lev proof. -/
theorem card_ge_old_add_image_add_fiber {α β : Type*}
    [DecidableEq α] [DecidableEq β] (f : α → β) (B C E : Finset α)
    (hBC : B ⊆ C) (hEC : E ⊆ C) (hBE : Disjoint B E)
    (him : (C \ B).image f = C.image f) :
    B.card + (C.image f).card + E.card ≤ C.card + (E.image f).card := by
  have hEs : E ⊆ C \ B := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨hEC hx, fun hxB => (Finset.disjoint_left.mp hBE) hxB hx⟩
  have hh := card_image_add_card_le_of_subset f E (C \ B) hEs
  rw [him] at hh
  have hparts := Finset.card_sdiff_add_card_eq_card hBC
  omega

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevCosets`
@[expose] public section

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

theorem list_sum_nonempty (xs : List (Finset ℕ))
    (hxs : ∀ s ∈ xs, s.Nonempty) : xs.sum.Nonempty := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
      simp only [List.sum_cons]
      exact (hxs s (by simp)).add (ih (fun t ht => hxs t (by simp [ht])))

theorem card_list_sum (xs : List (Finset ℕ))
    (hxs : ∀ s ∈ xs, s.Nonempty) :
    (xs.map Finset.card).sum + 1 ≤ xs.sum.card + xs.length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
      have hs := hxs s (by simp)
      have ht : ∀ t ∈ xs, t.Nonempty := fun t ht => hxs t (by simp [ht])
      have hh := cauchy_davenport_add_of_linearOrder_isCancelAdd hs (list_sum_nonempty xs ht)
      have hih := ih ht
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem list_sum_subset_nsmul (A : Finset ℕ) (xs : List (Finset ℕ))
    (hxs : ∀ s ∈ xs, s ⊆ A) : xs.sum ⊆ xs.length • A := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
      simp only [List.sum_cons, List.length_cons, succ_nsmul]
      rw [add_comm (xs.length • A) A]
      exact Finset.add_subset_add (hxs s (by simp))
        (ih (fun t ht => hxs t (by simp [ht])))

noncomputable def subgroupFinset {G : Type*} [AddGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => x ∈ H)

@[simp] theorem mem_subgroupFinset {G : Type*} [AddGroup G] [Fintype G]
    (H : AddSubgroup G) (x : G) : x ∈ subgroupFinset H ↔ x ∈ H := by
  classical
  simp [subgroupFinset]

noncomputable def liftCoset {G : Type*} [AddGroup G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (x : G) : Finset ℕ := by
  classical
  exact A.filter (fun a => f a - x ∈ H)

@[simp] theorem mem_liftCoset {G : Type*} [AddGroup G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (x : G) (a : ℕ) :
    a ∈ liftCoset A f H x ↔ a ∈ A ∧ f a - x ∈ H := by
  classical
  simp [liftCoset]

theorem liftCoset_nonempty {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (x : G)
    (hx : x ∈ A.image f) : (liftCoset A f H x).Nonempty := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨a, (mem_liftCoset A f H (f a) a).mpr ⟨ha, by simp⟩⟩

theorem liftCoset_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (x : G)
    (hx : x ∈ A.image f) :
    (A.image f).card + (subgroupFinset H).card ≤
      (A.image f + subgroupFinset H).card + (liftCoset A f H x).card := by
  classical
  let X := A.image f
  let F := ({x} : Finset G) + subgroupFinset H
  have hFcard : F.card = (subgroupFinset H).card := by
    exact Finset.card_singleton_add x _
  have hU : X ∪ F ⊆ X + subgroupFinset H := by
    apply Finset.union_subset
    · exact Finset.subset_add_left _ (by simp)
    · exact Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hx)
  have hI : X ∩ F ⊆ (liftCoset A f H x).image f := by
    intro y hy
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
    obtain ⟨z, hz, w, hw, heq⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hy).2
    have hzx : z = x := Finset.mem_singleton.mp hz
    have hwH : w ∈ H := (mem_subgroupFinset H w).mp hw
    have haf : f a - x ∈ H := by
      have he : f a - x = w := by rw [hfa, ← heq, hzx]; abel
      rwa [he]
    exact Finset.mem_image.mpr ⟨a, (mem_liftCoset A f H x a).mpr ⟨ha, haf⟩, hfa⟩
  have hUcard := Finset.card_le_card hU
  have hIcard := (Finset.card_le_card hI).trans Finset.card_image_le
  have hparts := Finset.card_inter_add_card_union X F
  rw [hFcard] at hparts
  change X.card + (subgroupFinset H).card ≤
    (X + subgroupFinset H).card + (liftCoset A f H x).card
  omega

theorem liftCoset_sum_mem {G : Type*} [AddCommGroup G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (xs : List G) :
    ∀ a ∈ (xs.map (liftCoset A f H)).sum, f a - xs.sum ∈ H := by
  induction xs with
  | nil =>
      intro a ha
      simp only [List.map_nil, List.sum_nil, Finset.mem_zero] at ha
      subst a
      simp
  | cons x xs ih =>
      intro a ha
      simp only [List.map_cons, List.sum_cons] at ha ⊢
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp ha
      have hbH := ((mem_liftCoset A f H x b).mp hb).2
      have hcH := ih c hc
      have he : f (b + c) - (x + xs.sum) = (f b - x) + (f c - xs.sum) := by
        rw [map_add]
        abel
      rw [he]
      exact H.add_mem hbH hcH

theorem liftCoset_list_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) (xs : List G)
    (hxs : ∀ x ∈ xs, x ∈ A.image f) :
    xs.length * (A.image f).card + xs.length * (subgroupFinset H).card + 1 ≤
      (xs.map (liftCoset A f H)).sum.card +
        xs.length * (A.image f + subgroupFinset H).card + xs.length := by
  classical
  have hsum : xs.length * (A.image f).card + xs.length * (subgroupFinset H).card ≤
      ((xs.map (liftCoset A f H)).map Finset.card).sum +
        xs.length * (A.image f + subgroupFinset H).card := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := liftCoset_card A f H x (hxs x (by simp))
        have hh := ih (fun y hy => hxs y (by simp [hy]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        nlinarith
  have hh := card_list_sum (xs.map (liftCoset A f H)) (by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact liftCoset_nonempty A f H x (hxs x hx))
  rw [List.length_map] at hh
  omega

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevIncrement`
@[expose] public section

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

set_option maxHeartbeats 1600000

/-- The integer-sumset increment obtained from a finite quotient generated by
the images of the summands.  Specializing to `ZMod l` and a set in `[0,l]`
recovers Lev's single-set increment theorem. -/
theorem increment_of_finite_quotient
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset ℕ) (f : ℕ →+ G) (l : ℕ) (hl : 0 < l)
    (h0 : 0 ∈ A) (hlA : l ∈ A) (hfl : f l = 0)
    (hgen : AddSubgroup.closure (A.image f : Set G) = ⊤)
    (h : ℕ) (hh : 2 ≤ h) :
    ((h - 1) • A).card +
        min (Fintype.card G) (h * ((A.image f).card - 1) + 1) ≤
      (h • A).card := by
  classical
  let X := A.image f
  let B := (h - 1) • A
  let C := h • A
  let Y := (h - 1) • X
  let Z := h • X
  have hhpos : 1 ≤ h := by omega
  have hX0 : (0 : G) ∈ X := by
    exact Finset.mem_image.mpr ⟨0, h0, map_zero f⟩
  have hXne : X.Nonempty := ⟨0, hX0⟩
  have hZ0 : (0 : G) ∈ Z := Finset.zero_mem_nsmul hX0
  have hZne : Z.Nonempty := ⟨0, hZ0⟩
  have hBC : B ⊆ C := Finset.nsmul_subset_nsmul_right h0 (by omega)
  have hmapB : B.image f = Y := Finset.image_nsmul f A (h - 1)
  have hmapC : C.image f = Z := Finset.image_nsmul f A h
  have hshift : ∀ b ∈ B, b + l ∈ C := by
    intro b hb
    have ht : b + l ∈ ((h - 1) • A) + A := Finset.add_mem_add hb hlA
    rw [← succ_nsmul, Nat.sub_add_cancel hhpos] at ht
    exact ht
  have hperiod : ∀ b, f (b + l) = f b := by simp [map_add, hfl]
  have him : (C \ B).image f = C.image f :=
    image_sdiff_eq_of_positive_shift f B C l hl hBC hshift hperiod
  change B.card + min (Fintype.card G) (h * (X.card - 1) + 1) ≤ C.card
  by_cases hZall : Z = Finset.univ
  · have hc : ((C \ B).image f).card ≤ (C \ B).card := Finset.card_image_le
    rw [him, hmapC, hZall, Finset.card_univ] at hc
    have hp := Finset.card_sdiff_add_card_eq_card hBC
    have hm := min_le_left (Fintype.card G) (h * (X.card - 1) + 1)
    omega
  let H : AddSubgroup G := AddAction.stabilizer G (Z : Set G)
  let Hf := subgroupFinset H
  have hcoeH : (Z.addStab : Set G) = (H : Set G) := Finset.coe_addStab hZne
  have hHfin : Hf = Z.addStab := by
    ext x
    change x ∈ subgroupFinset H ↔ x ∈ (Z.addStab : Set G)
    rw [mem_subgroupFinset, hcoeH]
    rfl
  have hYZ : Y ⊆ Z := Finset.nsmul_subset_nsmul_right hX0 (by omega)
  have hPZ : Y + Hf ⊆ Z := by
    have hs : Y + Hf ⊆ Z + Hf := Finset.add_subset_add_right hYZ
    calc
      Y + Hf ⊆ Z + Hf := hs
      _ = Z := by rw [hHfin, Finset.add_addStab]
  have hYPX : (Y + Hf) + X = Z := by
    rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel hhpos, hHfin,
      Finset.add_addStab]
  obtain ⟨c, hcZ, hcP⟩ : ∃ c, c ∈ Z ∧ c ∉ Y + Hf := by
    apply Finset.not_subset.mp
    intro hzP
    have heq : Y + Hf = Z := Finset.Subset.antisymm hPZ hzP
    have hZX : Z + X = Z := by rwa [heq] at hYPX
    have hXstab : X ⊆ Z.addStab :=
      (Finset.add_subset_left_iff hZne).mp hZX.le
    have hXH : (X : Set G) ⊆ (H : Set G) := by
      intro x hx
      rw [← hcoeH]
      exact hXstab hx
    have hcl : AddSubgroup.closure (X : Set G) ≤ H := (AddSubgroup.closure_le H).mpr hXH
    rw [show AddSubgroup.closure (X : Set G) = ⊤ from hgen] at hcl
    have hHtop : H = ⊤ := top_unique hcl
    apply hZall
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    have hxH : x ∈ H := by rw [hHtop]; trivial
    have hxstab : x ∈ Z.addStab := by
      change x ∈ (Z.addStab : Set G)
      rwa [hcoeH]
    have ht := Finset.add_mem_add hxstab hZ0
    simpa only [add_zero, Finset.addStab_add] using ht
  obtain ⟨v, hv⟩ := Finset.mem_nsmul.mp hcZ
  let xs : List G := List.ofFn (fun i => (v i : G))
  have hxslen : xs.length = h := List.length_ofFn
  have hxssum : xs.sum = c := hv
  have hxs : ∀ x ∈ xs, x ∈ A.image f := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (v i).property
  let E := (xs.map (liftCoset A f H)).sum
  have hEC : E ⊆ C := by
    have hs := list_sum_subset_nsmul A (xs.map (liftCoset A f H)) (by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      intro a ha
      exact ((mem_liftCoset A f H x a).mp ha).1)
    rw [List.length_map, hxslen] at hs
    exact hs
  have hEmem : ∀ e ∈ E, f e - c ∈ H := by
    intro e he
    simpa only [hxssum] using liftCoset_sum_mem A f H xs e he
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
  have hfiber := liftCoset_list_card A f H xs hxs
  rw [hxslen] at hfiber
  change h * X.card + h * Hf.card + 1 ≤
    E.card + h * (X + Hf).card + h at hfiber
  have hkneser := iterated_kneser X hXne h hhpos
  change h * (X + Z.addStab).card ≤ Z.card + (h - 1) * Z.addStab.card at hkneser
  rw [← hHfin] at hkneser
  have heqh : h = h - 1 + 1 := by omega
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  have heqX : X.card = X.card - 1 + 1 := by omega
  have hinc : B.card + (h * (X.card - 1) + 1) ≤ C.card := by
    nlinarith only [hcount', hfiber, hkneser, heqh, heqX]
  exact (Nat.add_le_add_left (min_le_right _ _) B.card).trans hinc

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevZMod`
@[expose] public section

/-! Standard finite-set wrappers for applying a finite-group growth theorem to
an integer set modulo its maximum. -/

set_option autoImplicit false
noncomputable section

namespace Shortcut.W8LOW.Cyc

/-- For a set in `[0,l]` containing both endpoints, reduction modulo `l` merges
exactly those two endpoints and no other pair. -/
theorem card_image_zmod_add_one {A : Finset ℕ} {l : ℕ}
    (h0 : 0 ∈ A) (hlmem : l ∈ A) (hl : 0 < l)
    (hmax : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a : ℕ => (a : ZMod l))).card + 1 = A.card := by
  classical
  let B := A.erase l
  have h0B : 0 ∈ B := Finset.mem_erase.mpr ⟨Nat.ne_of_lt hl, h0⟩
  have hBlt : ∀ a ∈ B, a < l := by
    intro a ha
    have hamem := Finset.mem_of_mem_erase ha
    have hane := (Finset.mem_erase.mp ha).1
    exact lt_of_le_of_ne (hmax a hamem) hane
  have himage : A.image (fun a : ℕ => (a : ZMod l)) =
      B.image (fun a : ℕ => (a : ZMod l)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      by_cases hal : a = l
      · subst a
        exact Finset.mem_image.mpr ⟨0, h0B, by simp⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hal, ha⟩, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨a, Finset.mem_of_mem_erase ha, rfl⟩
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod l)) (B : Set ℕ) := by
    intro a ha b hb hab
    have hmod := (ZMod.natCast_eq_natCast_iff' a b l).mp hab
    simpa only [Nat.mod_eq_of_lt (hBlt a ha), Nat.mod_eq_of_lt (hBlt b hb)] using hmod
  rw [himage, Finset.card_image_iff.mpr hinj]
  exact Finset.card_erase_add_one hlmem

private theorem setGcd_eq_finsetGcd_for_zmod (A : Finset ℕ) :
    Nat.setGcd (A : Set ℕ) = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro a ha
    exact Nat.setGcd_dvd_of_mem ha
  · apply Nat.dvd_setGcd_iff.mpr
    intro a ha
    exact Finset.gcd_dvd ha

/-- A gcd-one set generates every residue class modulo any positive modulus.
Only existence of a conductor is used here, never Lev's quantitative bound. -/
theorem closure_image_zmod_eq_top {A : Finset ℕ} {l : ℕ}
    (hl : 0 < l) (hgcd : A.gcd id = 1) :
    AddSubgroup.closure ((A.image (fun a : ℕ => (a : ZMod l))) : Set (ZMod l)) = ⊤ := by
  classical
  let : NeZero l := ⟨hl.ne'⟩
  let H := AddSubgroup.closure
    ((A.image (fun a : ℕ => (a : ZMod l))) : Set (ZMod l))
  have hmap {m : ℕ} (hm : m ∈ AddSubmonoid.closure (A : Set ℕ)) :
      (m : ZMod l) ∈ H := by
    induction hm using AddSubmonoid.closure_induction with
    | mem a ha =>
      exact AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    | zero => simpa only [Nat.cast_zero] using H.zero_mem
    | add a b _ _ ha hb => simpa only [Nat.cast_add] using H.add_mem ha hb
  have hset : Nat.setGcd (A : Set ℕ) = 1 := by
    rw [setGcd_eq_finsetGcd_for_zmod, hgcd]
  obtain ⟨c, hc⟩ := Nat.exists_mem_closure_of_ge (A : Set ℕ)
  have hc0 : c ∈ AddSubmonoid.closure (A : Set ℕ) := hc c le_rfl (by simp [hset])
  have hc1 : c + 1 ∈ AddSubmonoid.closure (A : Set ℕ) :=
    hc (c + 1) (by omega) (by simp [hset])
  have h1 : (1 : ZMod l) ∈ H := by
    have hs := H.sub_mem (hmap hc1) (hmap hc0)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] using hs
  apply top_unique
  intro x _
  have hx := H.nsmul_mem h1 x.val
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using hx

end Shortcut.W8LOW.Cyc
end
end
end
