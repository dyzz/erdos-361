module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/CheckSound.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.Core
public import Shortcut.W8T.PG.VertBridge
public import Shortcut.W8T.PG.Check

@[expose] public section


/-! # Part G: soundness of the finite check (`Chk.check`) for the scalar core.

A: a verified certificate bounds `Phi`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.CheckSound

open Shortcut.W8T.PG Core Chk Bridge

variable {n c m : ℕ}

/-- a list represents a finite set of naturals -/
def Rep (l : List ℕ) (S : Finset ℕ) : Prop := ∀ i, l.contains i = true ↔ i ∈ S

theorem sumR_cast (f : ℕ → ℚ) : ((sumR n f : ℚ) : ℝ) = ∑ i ∈ range n, ((f i : ℚ) : ℝ) := by
  unfold sumR
  rw [Rat.cast_list_sum, List.map_map]
  rw [show (List.map (Rat.cast ∘ f) (List.range n)).sum = ∑ i ∈ range n, ((f i : ℚ) : ℝ) from ?_]
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sumR_ind {l : List ℕ} {S : Finset ℕ} (h : Rep l S) (hS : S ⊆ range n) :
    ((sumR n (ind l) : ℚ) : ℝ) = S.card := by
  rw [sumR_cast, card_eq_sum hS]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ind]
  by_cases hi : i ∈ S
  · rw [if_pos ((h i).mpr hi), if_pos hi]; simp
  · rw [if_neg (fun hc => hi ((h i).mp hc)), if_neg hi]; simp

theorem sumR_nat (f : ℕ → ℕ) : ((sumR n (fun i => ((f i : ℕ) : ℚ)) : ℚ) : ℝ) = ∑ i ∈ range n, ((f i : ℕ) : ℝ) := by
  rw [sumR_cast]; simp

theorem lin4_cast (c0 ch cx cv : ℚ) (k : Corner) :
    ((lin4 n c0 ch cx cv k : ℚ) : ℝ) = (c0:ℝ) + (ch:ℝ) * (k.h:ℝ) + (cx:ℝ) * (k.x:ℝ) + (cv:ℝ) * (k.v:ℝ)
      - 6 * n * max (12/67) (1 - (k.h:ℝ)/4) := by
  unfold lin4; push_cast; rfl

theorem minRow_le {tab : List Row} {f : Row → ℚ} {p : Row} (hp : p ∈ tab) : minRow tab f ≤ f p := by
  cases tab with
  | nil => simp at hp
  | cons q qs =>
    simp only [minRow]
    have gen : ∀ (l : List Row) (a : ℚ), (∀ r ∈ l, l.foldl (fun m q => min m (f q)) a ≤ f r) ∧
        l.foldl (fun m q => min m (f q)) a ≤ a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons r rs ih =>
        intro a
        simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (min a (f r))
        refine ⟨?_, h2.trans (min_le_left _ _)⟩
        rintro r' (rfl | hr')
        · exact h2.trans (min_le_right _ _)
        · exact h1 r' hr'
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (gen qs (f p)).2
    · exact (gen qs (f q)).1 p hp'

theorem rowDot_cast (pc : Array ℕ) (p : Row) :
    ((rowDot n pc p : ℚ) : ℝ) = ∑ i ∈ range n, ((gN pc i : ℕ) : ℝ) * ((rowVal p i : ℚ) : ℝ) := by
  unfold rowDot rowVal sumZ
  have : ((List.range n).map fun i => ((gN pc i : ℕ) : ℤ) * p.2.getD i 0).sum =
      ∑ i ∈ range n, ((gN pc i : ℕ) : ℤ) * p.2.getD i 0 := by
    clear * -
    induction n with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [this]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- the twelve corners of `corners` -/
theorem corners_mem : ∀ hc ∈ ({3, 220/67, 252/73} : Finset ℝ), ∀ xv ∈ ({(0,0), (0,1), (1/5,0), (1/5,7/10)} : Finset (ℝ × ℝ)),
    ∃ k ∈ corners, ((k.h : ℚ) : ℝ) = hc ∧ ((k.x : ℚ) : ℝ) = xv.1 ∧ ((k.v : ℚ) : ℝ) = xv.2 := by
  intro hc hhc xv hxv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hhc hxv
  rcases hhc with rfl | rfl | rfl <;> rcases hxv with rfl | rfl | rfl | rfl <;>
    first
    | (refine ⟨⟨3, 0, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨3, 0, 1⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨3, 1/5, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨3, 1/5, 7/10⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨220/67, 0, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨220/67, 0, 1⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨220/67, 1/5, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨220/67, 1/5, 7/10⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨252/73, 0, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨252/73, 0, 1⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨252/73, 1/5, 0⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)
    | (refine ⟨⟨252/73, 1/5, 7/10⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [corners] <;> done)

/-- the semantic content of `Dset` -/
theorem mem_Dset {Zl : List ℕ} {i : ℕ} :
    (Dset n c Zl).contains i = true ↔ i < n ∧ ∀ a ∈ Zl, ∀ a' ∈ Zl, (a + a' + i) % n ≠ c := by
  simp [Dset, List.mem_filter, List.mem_range]

theorem card_le_dd (D : Data n c m) {Zl : List ℕ} (hZ : Rep Zl D.Z) :
    (D.A.card : ℝ) ≤ ((sumR n (ind (Dset n c Zl)) : ℚ) : ℝ) := by
  rw [card_eq_sum D.hA, sumR_cast]
  apply Finset.sum_le_sum
  intro i hi
  simp only [ind]
  by_cases hA : i ∈ D.A
  · rw [if_pos hA, if_pos]
    · simp
    · refine mem_Dset.mpr ⟨Finset.mem_range.mp hi, fun a ha a' ha' => ?_⟩
      exact D.hole i hA a ((hZ a).mp (List.contains_iff_mem.mpr ha)) a'
        ((hZ a').mp (List.contains_iff_mem.mpr ha'))
  · rw [if_neg hA]; split_ifs <;> simp

theorem rep_iff {l : List ℕ} {S : Finset ℕ} (h : Rep l S) (i : ℕ) : i ∈ l ↔ i ∈ S := by
  rw [← h i, List.contains_iff_mem]

theorem aK_eq {Kl Ll : List ℕ} {K L : Finset ℕ} (hK : Rep Kl K) (hL : Rep Ll L) (i : ℕ) :
    aK Kl Ll i = aKn K L i := by
  unfold aK aKn
  by_cases h1 : i ∈ K <;> by_cases h2 : i ∈ L <;>
    simp [h1, h2, (hK i).symm.not, (hL i).symm.not] <;> simp_all [Rep]

theorem max_le_B (D : Data n c m) : max (12/67 : ℝ) (1 - D.h/4) ≤ D.B := max_le D.B1 D.B2

theorem verify_sound (D : Data n c m) {K L : Finset ℕ} (hv : Valid D K L)
    {Zl Kl Ll : List ℕ} (hZ : Rep Zl D.Z) (hK : Rep Kl K) (hL : Rep Ll L)
    {τ : ℕ} {tab : List Row} (hcov : Covers n τ tab) {π : ℕ → ℝ} (hπs : SymSub n τ π)
    (hπ : ∀ i ∈ D.A, (D.h + D.x - 2 + 2*D.vs) * π i ≤ D.b i)
    {ce : Cert} (hver : verify n c m Zl (Dset n c Zl) D.z tab Kl Ll ce = true) :
    Phi D K L ≤ 6 * n * D.B := by
  have hLr : L ⊆ range n := hv.LA.trans D.hA
  have hKr : K ⊆ range n := hv.KL.trans hLr
  have hZr : D.Z ⊆ range n := D.hZA.trans D.hA
  unfold verify at hver
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hver
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hver
  have h1' : ∀ i < n, gN ce.pc i + gN ce.wc i + gN ce.xc i = aKn K L i + gN ce.r i := by
    intro i hi; have := h1 i hi; rw [beq_iff_eq, aK_eq hK hL] at this; exact this
  have h2' : ∀ i < n, gN ce.wc i ≠ 0 → ∃ k ∈ K, ∃ l ∈ L, (D.z + k + l + i) % n = c := by
    intro i hi hne
    have := h2 i hi
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, inH, List.any_eq_true] at this
    obtain ⟨k, hk, l, hl, he⟩ := this
    exact ⟨k, (rep_iff hK k).mp hk, l, (rep_iff hL l).mp hl, by simpa using he⟩
  have h3' : ∀ i < n, gN ce.r i + gN ce.sp i ≤ if i ∈ D.Z then 3 else 0 := by
    intro i hi
    have := h3 i hi
    simp only [decide_eq_true_eq] at this
    by_cases hz : i ∈ D.Z
    · rw [if_pos hz]; rwa [if_pos ((hZ i).mpr hz)] at this
    · rw [if_neg hz]; rwa [if_neg (fun h => hz ((hZ i).mp h))] at this
  have h4' : ∀ i < n, gN ce.sp i ≠ 0 → (m*i) % n = c := by
    intro i hi hne
    have := h4 i hi
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at this
    exact this
  have hb := cert_bound D hv hπ (gN ce.pc) (gN ce.wc) (gN ce.xc) (gN ce.r) (gN ce.sp) h1' h2' h3' h4'
    (card_le_dd D hZ)
  obtain ⟨p, hp, hpS⟩ := hcov π hπs (fun i => ((gN ce.pc i : ℕ) : ℝ))
  set M := certM n tab ce with hMdef
  have hM : (M : ℝ) ≤ ∑ i ∈ range n, ((gN ce.pc i : ℕ) : ℝ) * π i := by
    have := minRow_le (f := rowDot n ce.pc) hp
    have h' : ((M : ℚ) : ℝ) ≤ ((rowDot n ce.pc p : ℚ) : ℝ) := by exact_mod_cast this
    rw [rowDot_cast] at h'
    linarith
  have hY : 0 ≤ D.h + D.x - 2 + 2 * D.vs := by linarith [D.h_lo, D.x_lo, D.vs_lo]
  have hanti := VR_anti n m (K.card) (L.card) (D.Z.card) ((sumR n (ind (Dset n c Zl)) : ℚ) : ℝ)
    (∑ i ∈ range n, ((gN ce.r i : ℕ) : ℝ)) (∑ i ∈ range n, ((gN ce.sp i : ℕ) : ℝ))
    (∑ i ∈ range n, ((gN ce.wc i : ℕ) : ℝ)) (∑ i ∈ range n, ((gN ce.xc i : ℕ) : ℝ)) D.h D.x D.vs hY hM
  -- the corners
  set kk : ℝ := (K.card : ℝ)
  set ll : ℝ := (L.card : ℝ)
  set t : ℝ := (D.Z.card : ℝ)
  set dd : ℝ := ((sumR n (ind (Dset n c Zl)) : ℚ) : ℝ)
  set R : ℝ := ∑ i ∈ range n, ((gN ce.r i : ℕ) : ℝ)
  set Sp : ℝ := ∑ i ∈ range n, ((gN ce.sp i : ℕ) : ℝ)
  set Q : ℝ := ∑ i ∈ range n, ((gN ce.wc i : ℕ) : ℝ)
  set J : ℝ := ∑ i ∈ range n, ((gN ce.xc i : ℕ) : ℝ)
  have hc := corner12 n (kk + 2*ll + R + Sp + 2*M + 3*Q) (-(Sp/m) - M - Q)
    ((8*ll + dd)/6 - (R+Sp)/2 - M - Q - J) (3*t - R - Sp - 2*M - Q) D.h D.x D.vs D.h_lo D.h_hi
    D.x_lo D.x_hi D.vs_lo D.vs_hi (by
      intro hc hhc xv hxv
      obtain ⟨k, hk, e1, e2, e3⟩ := corners_mem hc hhc xv hxv
      have hq := of_decide_eq_true (h5 k hk)
      have hr : ((certVal n m Zl (Dset n c Zl) Kl Ll ce M k : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hq
      rw [← e1, ← e2, ← e3]
      unfold certVal at hr
      rw [lin4_cast] at hr
      push_cast at hr
      rw [sumR_ind hK hKr, sumR_ind hL hLr, sumR_ind hZ hZr, sumR_nat, sumR_nat, sumR_nat, sumR_nat] at hr
      linear_combination hr)
  have hVR : VR n m kk ll t dd R Sp Q J M D.h D.x D.vs ≤ 0 := by
    unfold VR; linear_combination hc
  have hB := max_le_B D
  have hn : (0:ℝ) ≤ 6 * n := by positivity
  nlinarith

/-! ## B. the branch and bound -/

theorem dfs_sound (Z : List ℕ) (leaf : List ℕ → List ℕ → Bool) :
    ∀ (os : List (List (ℤ × List ℕ × List ℕ))) (sel : List (ℤ × List ℕ × List ℕ)) (r : ℤ) (K0 L0 : List ℕ),
      List.Forall₂ (fun e o => e ∈ o) sel os →
      (∀ e ∈ sel, 0 ≤ e.1) →
      (sel.map (·.1)).sum < r →
      (∀ k ∈ K0 ++ sel.flatMap (·.2.1), ∀ l ∈ L0 ++ sel.flatMap (·.2.2), bad n c Z k l = false) →
      dfs n c Z leaf os r K0 L0 = true →
      leaf (K0 ++ sel.flatMap (·.2.1)) (L0 ++ sel.flatMap (·.2.2)) = true := by
  intro os
  induction os with
  | nil =>
    intro sel r K0 L0 hf _ _ _ hd
    cases hf
    simpa [dfs] using hd
  | cons o rest ih =>
    intro sel r K0 L0 hf hnn hsum hbad hd
    cases hf with
    | cons he hrest =>
      rename_i e sel'
      simp only [dfs, List.all_eq_true] at hd
      have h1 := hd e he
      simp only [List.map_cons, List.sum_cons] at hsum
      have hs0 : 0 ≤ (sel'.map (·.1)).sum := List.sum_nonneg (by
        intro x hx; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx; exact hnn e' (List.mem_cons_of_mem _ he'))
      have hlt : ¬ r ≤ e.1 := by omega
      have hb1 : badL n c Z e.2.1 L0 = false := by
        simp only [badL, List.any_eq_false]
        intro k hk hany
        obtain ⟨l, hl, hb⟩ := List.any_eq_true.mp hany
        rw [hbad k (by simp [hk]) l (by simp [hl])] at hb
        exact absurd hb (by simp)
      have hb2 : badL n c Z K0 e.2.2 = false := by
        simp only [badL, List.any_eq_false]
        intro k hk hany
        obtain ⟨l, hl, hb⟩ := List.any_eq_true.mp hany
        rw [hbad k (by simp [hk]) l (by simp [hl])] at hb
        exact absurd hb (by simp)
      simp only [hlt, decide_false, hb1, hb2, Bool.false_or] at h1
      have := ih sel' (r - e.1) (K0 ++ e.2.1) (L0 ++ e.2.2) hrest
        (fun e' he' => hnn e' (List.mem_cons_of_mem _ he')) (by omega)
        (by intro k hk l hl; apply hbad k (by simpa [List.append_assoc] using hk) l
              (by simpa [List.append_assoc] using hl)) h1
      simpa [List.append_assoc] using this

theorem le_maxL {l : List ℤ} {a : ℤ} (h : a ∈ l) : a ≤ maxL l := by
  cases l with
  | nil => simp at h
  | cons s ss =>
    simp only [maxL]
    have gen : ∀ (l : List ℤ) (b : ℤ), (∀ x ∈ l, x ≤ l.foldl max b) ∧ b ≤ l.foldl max b := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons x xs ih =>
        intro b
        simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (max b x)
        refine ⟨?_, (le_max_left _ _).trans h2⟩
        rintro y (rfl | hy)
        · exact (le_max_right _ _).trans h2
        · exact h1 y hy
    rcases List.mem_cons.mp h with rfl | h'
    · exact (gen ss a).2
    · exact (gen ss s).1 a h'

/-- sums over an involution's orbit representatives -/
theorem sum_orbits {M : Type*} [AddCommMonoid M] (σ : ℕ → ℕ) (hσ : ∀ i < n, σ i < n)
    (hinv : ∀ i < n, σ (σ i) = i) (F : ℕ → M) :
    ∑ i ∈ (range n).filter (fun i => i ≤ σ i), (F i + if σ i ≠ i then F (σ i) else 0) =
      ∑ i ∈ range n, F i := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ range n, F i = ∑ i ∈ (range n).filter (fun i => i ≤ σ i), F i +
      ∑ i ∈ (range n).filter (fun i => ¬ i ≤ σ i), F i := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  apply Finset.sum_nbij' σ σ
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨hσ i hi.1, ?_⟩
    rw [hinv i hi.1]; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨hσ i hi.1, ?_, ?_⟩
    · rw [hinv i hi.1]; omega
    · rw [hinv i hi.1]; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hinv i hi.1
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hinv i hi.1
  · intro i _
    rfl

theorem list_filter_sum {M : Type*} [AddCommMonoid M] (p : ℕ → Bool) (f : ℕ → M) :
    (((List.range n).filter p).map f).sum = ∑ i ∈ (range n).filter (fun i => p i = true), f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hp : p k = true
    · rw [if_pos hp, Finset.sum_insert (by simp)]
      simp [List.filter, hp, add_comm]
    · rw [if_neg hp]
      simp [List.filter, hp]

/-! ## C. the screening value -/





end Shortcut.W8T.PG.CheckSound
