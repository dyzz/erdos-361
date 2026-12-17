module
public import Shortcut.W8T.R8General.LBDfs

@[expose] public section


/-! # W8T: Layer B of 8.179 for `n = 16, 18` — soundness of `check3` / `check4`

`core3`, `core4`: a passed check gives `6R ≤ 0` for every valid configuration (`Valid`, as in `Enum`) and
every point of its system `rowOf`, in the same form as `core_of_checkZip` (Layer B for `n = 8, 9`). -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General Shortcut.W8T.PG Chk CheckSound ScreenSound Bridge

/-! ## the kink screen -/

theorem price_cast (n : ℕ) (K L : List ℕ) (p : Row) :
    ((price n K L p : ℚ) : ℝ) = ∑ i ∈ range n, if i = 0 then 0 else (aK K L i : ℝ) * ((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ) := by
  unfold price
  rw [Rat.cast_list_sum, List.map_map, list_sum_range]
  apply Finset.sum_congr rfl; intro i _
  simp only [Function.comp, rowVal]; split_ifs <;> push_cast <;> ring

/-- the scaled kink value is `316·den·F_A(h* = 260/79, x = X/4, v = V/4, B = 14/79)` -/
theorem kink_eq {C : Cfg} (S : Setting C) (p : Row) (hden : 0 < p.1) (X V : ℤ) :
    (((constK C.n C.Z C.D p.1 X V + ∑ i ∈ range C.n, FFg ((Array.range C.n).map (fI p.1 p.2 X V))
        ((Array.range C.n).map (gI p.1 p.2 X V)) C.K.toFinset C.L.toFinset i : ℤ)) : ℝ) =
      316 * (p.1 : ℝ) * FAr ((C.K.length : ℝ) + 2 * C.L.length) C.L.length C.D.length C.Z.length
        (aK C.K C.L 0) C.n ((price C.n C.K C.L p : ℚ) : ℝ) (260/79) ((X : ℝ) / 4) ((V : ℝ) / 4) (14/79) := by
  have hdR : (0 : ℝ) < p.1 := by exact_mod_cast hden
  have hterm : ∀ i ∈ range C.n, ((FFg ((Array.range C.n).map (fI p.1 p.2 X V))
      ((Array.range C.n).map (gI p.1 p.2 X V)) C.K.toFinset C.L.toFinset i : ℤ) : ℝ) =
      1896 * (p.1 : ℝ) * (if i ∈ C.K then 1 else 0) + (3792 + 632 * (X : ℝ)) * (p.1 : ℝ) * (if i ∈ C.L then 1 else 0)
      - 474 * (X : ℝ) * (p.1 : ℝ) * (if i = 0 then (aK C.K C.L 0 : ℝ) else 0)
      - 6 * (408 + 79 * (X : ℝ) + 158 * (V : ℝ)) * (p.1 : ℝ) *
          (if i = 0 then 0 else (aK C.K C.L i : ℝ) * ((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ)) := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    unfold FFg
    rw [getD_range_map _ _ hin, getD_range_map _ _ hin]
    simp only [aK_cast S.KL]
    simp only [List.mem_toFinset]
    by_cases h0 : i = 0
    · subst h0
      by_cases hK : (0:ℕ) ∈ C.K
      · have hL := S.KL 0 hK
        simp [hK, hL, fI, gI, cI]; push_cast; ring
      · by_cases hL : (0:ℕ) ∈ C.L <;> simp [hK, hL, fI, gI, cI] <;> push_cast <;> ring
    · have hne : (p.1 : ℝ) ≠ 0 := hdR.ne'
      by_cases hK : i ∈ C.K
      · have hL := S.KL i hK
        simp [hK, hL, h0, fI, gI, cI]; push_cast; field_simp; ring
      · by_cases hL : i ∈ C.L <;> simp [hK, hL, h0, fI, gI, cI] <;> push_cast <;> field_simp <;> ring
  push_cast
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK := length_eq_sum S.Knd (fun i hi => S.Ln i (S.KL i hi))
  have hL := length_eq_sum S.Lnd S.Ln
  have h0 : (0:ℕ) ∈ range C.n := Finset.mem_range.mpr S.npos
  rw [← hK, ← hL, Finset.sum_ite_eq' (range C.n) 0, if_pos h0, price_cast]
  unfold constK FAr
  push_cast
  ring

theorem mu_bounds {n : ℕ} {p : Row} (hrow : rowOK n p = true) (K L : List ℕ) :
    0 ≤ ((price n K L p : ℚ) : ℝ) ∧ ((price n K L p : ℚ) : ℝ) ≤ 3 * n / 2 := by
  obtain ⟨hden, hnn, hsum⟩ := rowOK_spec hrow
  have hdR : (0:ℝ) < p.1 := by exact_mod_cast hden
  rw [price_cast]
  have hterm0 : ∀ i ∈ range n, 0 ≤ (if i = 0 then 0 else (aK K L i : ℝ) * ((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ)) := by
    intro i hi
    split_ifs
    · exact le_rfl
    · have : (0:ℝ) ≤ ((p.2.getD i 0 : ℤ) : ℝ) := by exact_mod_cast hnn i (Finset.mem_range.mp hi)
      positivity
  refine ⟨Finset.sum_nonneg hterm0, ?_⟩
  have hterm1 : ∀ i ∈ range n, (if i = 0 then 0 else (aK K L i : ℝ) * ((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ)) ≤
      3 * (((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ)) := by
    intro i hi
    have h0 : (0:ℝ) ≤ ((p.2.getD i 0 : ℤ) : ℝ) / (p.1 : ℝ) := by
      have : (0:ℝ) ≤ ((p.2.getD i 0 : ℤ) : ℝ) := by exact_mod_cast hnn i (Finset.mem_range.mp hi)
      positivity
    split_ifs
    · linarith
    · have h3 : (aK K L i : ℝ) ≤ 3 := by
        have : aK K L i ≤ 3 := by unfold aK; split_ifs <;> omega
        exact_mod_cast this
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h3 h0
  refine (Finset.sum_le_sum hterm1).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have hs : (2:ℝ) * ∑ i ∈ range n, ((p.2.getD i 0 : ℤ) : ℝ) ≤ n * p.1 := by exact_mod_cast hsum
  have : (∑ i ∈ range n, ((p.2.getD i 0 : ℤ) : ℝ)) / (p.1 : ℝ) ≤ n / 2 := by
    rw [div_le_iff₀ hdR]; linarith
  linarith

/-- all kink values `≤ 0` for the covering row give `6R ≤ 0` (`m = 3`) -/
theorem kink_sound {C : Cfg} (S : Setting C) (hm : C.m = 3) {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hr : Rows C y)
    {p : Row} (hrow : rowOK C.n p = true)
    (hA : (aK C.K C.L 0 : ℝ) * y 1 + (y 0 + y 1 - 2 + 2 * y (C.v C.z)) * ((price C.n C.K C.L p : ℚ) : ℝ) ≤
      ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i)
    (hk : ∀ k ∈ kink, constK C.n C.Z C.D p.1 k.1 k.2 + ∑ i ∈ range C.n, FFg ((Array.range C.n).map (fI p.1 p.2 k.1 k.2))
        ((Array.range C.n).map (gI p.1 p.2 k.1 k.2)) C.K.toFinset C.L.toFinset i ≤ 0) :
    (goal C).ev y + (const C : ℝ) ≤ 0 := by
  obtain ⟨hden, -, -⟩ := rowOK_spec hrow
  have hp1 : (0:ℝ) < p.1 := by exact_mod_cast hden
  have hdR : (0:ℝ) < 316 * (p.1 : ℝ) := by positivity
  obtain ⟨hμ0, hμ1⟩ := mu_bounds hrow C.K C.L
  set F : ℝ → ℝ → ℝ := fun x v => FAr ((C.K.length : ℝ) + 2 * C.L.length) C.L.length C.D.length C.Z.length
    (aK C.K C.L 0) C.n ((price C.n C.K C.L p : ℚ) : ℝ) (260/79) x v (14/79) with hF
  have cor : ∀ k ∈ kink, F ((k.1 : ℝ) / 4) ((k.2 : ℝ) / 4) ≤ 0 := by
    intro k hk'
    have h1 := hk k hk'
    have h2 : (((constK C.n C.Z C.D p.1 k.1 k.2 + ∑ i ∈ range C.n, FFg ((Array.range C.n).map (fI p.1 p.2 k.1 k.2))
        ((Array.range C.n).map (gI p.1 p.2 k.1 k.2)) C.K.toFinset C.L.toFinset i : ℤ)) : ℝ) ≤ 0 := by
      exact_mod_cast h1
    rw [kink_eq S p hden] at h2
    by_contra hc; push Not at hc
    have := mul_pos hdR hc
    simp only [hF] at this
    linarith
  have c1 := cor (0, 0) (by simp [kink])
  have c2 := cor (0, 4) (by simp [kink])
  have c3 := cor (2, 0) (by simp [kink])
  have c4 := cor (2, 1) (by simp [kink])
  norm_num at c1 c2 c3 c4
  have R := reg_of_rows S hy0 hr
  rw [hm] at R
  have hlin : ∀ x v, F x v = F 0 0 + (2 * (F (1/2) 0 - F 0 0)) * x + (F 0 1 - F 0 0) * v := by
    intro x v; simp only [hF, FAr]; ring
  have hc4 : F (1/2) (1/4) = F 0 0 + (2 * (F (1/2) 0 - F 0 0)) / 2 + (F 0 1 - F 0 0) / 4 := by
    simp only [hF, FAr]; ring
  have htrap : F (y 1) (y (C.v C.z)) ≤ 0 := by
    rw [hlin]
    apply trap2 _ _ _ _ _ R.x0 R.x1 R.v0 R.v1
    · exact c1
    · linarith
    · linarith
    · linarith
  have hkink := kink_le ((C.K.length : ℝ) + 2 * C.L.length) C.L.length C.D.length C.Z.length (aK C.K C.L 0) C.n
    _ (y 0) (y 1) (y (C.v C.z)) (y 2) hμ0 hμ1 R
  have G := goal_eq S y
  have hZ := vsum_le S hr
  rw [G]
  simp only [hF] at htrap
  unfold FAr at hkink htrap
  nlinarith


/-! ## lists -/

theorem canon_eq {n : ℕ} {l : List ℕ} (hs : l.Pairwise (· < ·)) (hn : ∀ i ∈ l, i < n) : canon n l = l := by
  unfold canon
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega)
    (List.pairwise_lt_range.filter _) hs ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (hs.imp ne_of_lt)]
  intro i
  simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨fun h => h.2, fun h => ⟨hn i h, h⟩⟩

theorem canon_congr {n : ℕ} {l l' : List ℕ} (h : ∀ i, i ∈ l ↔ i ∈ l') : canon n l = canon n l' := by
  unfold canon
  apply List.filter_congr
  intro i _
  simp [h i]

theorem mulSet_congr {n : ℕ} {E E' : List ℕ} (h : ∀ x, x ∈ E ↔ x ∈ E') (t : ℕ) : mulSet n E t = mulSet n E' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mulSet, ih]
    apply List.filter_congr
    intro s _
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, h]

theorem mem_mulSet {n : ℕ} {E : List ℕ} {t s : ℕ} :
    s ∈ mulSet n E (t + 1) ↔ s < n ∧ ∃ a ∈ mulSet n E t, ∃ b ∈ E, (a + b) % n = s := by
  simp [mulSet]

theorem mulSet_mono {n : ℕ} {E E' : List ℕ} (h : ∀ x ∈ E, x ∈ E') :
    ∀ t, ∀ s ∈ mulSet n E t, s ∈ mulSet n E' t := by
  intro t
  induction t with
  | zero => intro s hs; exact hs
  | succ t ih =>
    intro s hs
    rw [mem_mulSet] at hs ⊢
    obtain ⟨hsn, a, ha, b, hb, hab⟩ := hs
    exact ⟨hsn, a, ih a ha, b, h b hb, hab⟩

theorem hitZZ_mono {n c : ℕ} {Z S S' : List ℕ} (h : ∀ s ∈ S, s ∈ S') (hh : hitZZ n c Z S = true) :
    hitZZ n c Z S' = true := by
  unfold hitZZ at hh ⊢
  simp only [List.any_eq_true, beq_iff_eq] at hh ⊢
  obtain ⟨a, ha, b, hb, s, hs, he⟩ := hh
  exact ⟨a, ha, b, hb, s, h s hs, he⟩

/-- `grow` lists every passing extension, for an antitone test -/
theorem grow_complete (P : List ℕ → Bool) (hP : ∀ A B : List ℕ, (∀ x ∈ A, x ∈ B) → P B = true → P A = true) :
    ∀ (rest G T : List ℕ), List.Sublist T rest → P (G ++ T) = true → G ++ T ∈ grow P G rest := by
  intro rest
  induction rest with
  | nil =>
    intro G T hT hP'
    rw [List.sublist_nil.mp hT] at hP' ⊢
    simp only [List.append_nil] at hP' ⊢
    simp [grow, hP']
  | cons e es ih =>
    intro G T hT hPT
    have hG : P G = true := hP G (G ++ T) (fun x hx => List.mem_append_left _ hx) hPT
    simp only [grow, hG, if_true, List.mem_append]
    cases hT with
    | cons _ h => exact Or.inl (ih G T h hPT)
    | cons_cons _ h =>
      right
      rename_i T'
      have := ih (G ++ [e]) T' h (by simpa using hPT)
      simpa using this

theorem mem_zs {n c m : ℕ} {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L) : Z ∈ zs n c := by
  have hZn : ∀ y ∈ Z, y < n := fun y hy => (V.LD y (V.ZL y hy)).1
  unfold zs
  rw [List.mem_filter, List.mem_sublists]
  refine ⟨sublist_of_lt V.Zsort List.pairwise_lt_range (fun y hy => List.mem_range.2 (hZn y hy)), ?_⟩
  simp only [zOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨V.card1, V.card2⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold injOK
    split_ifs with h
    · exact decide_eq_true (V.inj h.1 h.2)
    · rfl
  · intro y hy; exact inCZZ_false.2 (V.LD y (V.ZL y hy)).2
  · exact inCZZ_false.2 (fun a ha b hb => by simpa using V.zeroD a ha b hb)


/-! ## the main theorems -/


theorem covers_tau {n c z : ℕ} {tabs : ℕ → List Row} (hne : n % 2 = 0) (hce : c % 2 = 0)
    (hcov : ∀ τ, τ ≠ 0 → τ < n → τ % 2 = 0 → Covers n τ (tabs τ)) {C : Cfg} (S : Setting C)
    (hn : C.n = n) (hc : C.c = c) (hz : C.z = z) : Covers n (tau n c z) (tabs (tau n c z)) := by
  subst hn hc hz
  have hzn : C.z < C.n := S.Zn _ S.zZ
  refine hcov _ (tau_ne S) (Nat.mod_lt _ S.npos) ?_
  unfold tau
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hne)]
  omega

theorem setting_of_valid {n c m : ℕ} {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L)
    (hc : c < n) (hm : 3 ≤ m) (hKL : ∀ i ∈ K, i ∈ L) : Setting ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ where
  npos := by show 0 < n; have := (V.LD z (V.ZL z V.zZ)).1; omega
  cn := hc
  m3 := hm
  Znd := V.Zsort.imp ne_of_lt
  Knd := V.Ksort.imp ne_of_lt
  Lnd := V.Lsort.imp ne_of_lt
  Zn := fun i hi => (V.LD i (V.ZL i hi)).1
  Ln := fun i hi => (V.LD i hi).1
  KL := hKL
  zZ := V.zZ
  zz := V.zeroD z V.zZ z V.zZ

theorem rep_toFinset {Kl K : List ℕ} (h : Rep Kl K.toFinset) (i : ℕ) : i ∈ Kl ↔ i ∈ K := by
  have := h i; simp only [List.contains_iff_mem, List.mem_toFinset] at this; exact this

/-- Layer B, `m = 3`: a passed `check3` gives `6R ≤ 0` for every valid configuration -/
theorem core3 {n c : ℕ} {tabs : ℕ → List Row} {P : ℕ} (hP : 0 < P) {certs : ℕ → List (Key × DCert Rw)}
    (hchk : ∀ p < P, check3 n c tabs (certs p) P p = true) (hc : c < n) (hne : n % 2 = 0) (hce : c % 2 = 0)
    (hcov : ∀ τ, τ ≠ 0 → τ < n → τ % 2 = 0 → Covers n τ (tabs τ))
    {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c 3 Z z K L)
    (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hrows : ∀ d r, rowOf ⟨n, c, 3, Z, Dof n c Z, z, K, L⟩ d = some r → r.Holds y) :
    (goal ⟨n, c, 3, Z, Dof n c Z, z, K, L⟩).ev y + (const ⟨n, c, 3, Z, Dof n c Z, z, K, L⟩ : ℝ) ≤ 0 := by
  obtain ⟨hZK, hKL, hav⟩ := V.m3 rfl
  have S := setting_of_valid V hc le_rfl hKL
  have hzn : z < n := S.Zn z V.zZ
  have hcz := covers_tau hne hce hcov S rfl rfl rfl
  have h0 := hchk 0 hP
  unfold check3 at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨htabs, hpj⟩, -⟩ := h0
  obtain ⟨p, hpP, hZ⟩ : ∃ p < P, checkZ3 n c tabs (Std.HashMap.ofList (certs p)) Z = true := by
    have hmem : Z ∈ (zs n c).zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact mem_zs V
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hp := hchk (e.2 % P) (Nat.mod_lt _ hP)
    unfold check3 at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    have := hp.2 e he
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    exact ⟨_, Nat.mod_lt _ hP, he1 ▸ this⟩
  unfold checkZ3 at hZ
  simp only [List.all_eq_true] at hZ
  have hz := hZ z V.zZ
  set D := Dof n c Z
  set tab := tabs (tau n c z)
  obtain ⟨p, hp, hA⟩ := boundA S hy0 hrows hcz
  have hrow : rowOK n p = true := by
    unfold tabsOK at htabs
    simp only [List.all_eq_true, List.mem_range] at htabs
    exact htabs _ (Nat.mod_lt _ (by omega)) p hp
  by_cases hpos : ∃ k ∈ kink, 0 < constK n Z D p.1 k.1 k.2 + ∑ i ∈ range n,
      FFg ((Array.range n).map (fI p.1 p.2 k.1 k.2)) ((Array.range n).map (gI p.1 p.2 k.1 k.2)) K.toFinset L.toFinset i
  · obtain ⟨k, hk, hk0⟩ := hpos
    have hscr := hz p hp k hk
    unfold screenP at hscr
    obtain ⟨Kl, Ll, hK, hL, hleaf⟩ := screen_leaf' hzn
      (fun i hi => by simp only [List.mem_toFinset] at hi ⊢; exact hKL i hi)
      (fun y' hy' => by
        simp only [List.mem_toFinset] at hy'
        simp only [D, List.contains_iff_mem]
        exact mem_Dof.2 ⟨(V.LD y' hy').1, inCZZ_false.2 (V.LD y' hy').2⟩)
      (fun y' hy' => by simp only [List.mem_toFinset]; exact hZK y' hy')
      (fun a ha k' hk' l hl => by simp only [List.mem_toFinset] at hk' hl; exact hav a ha k' hk' l hl)
      (fun i hi => by simp only [List.mem_toFinset] at hi; exact Finset.mem_range.mpr ((V.LD i hi).1))
      hpj hscr hk0
    have hKc : canon n Kl = K := by
      rw [canon_congr (rep_toFinset hK)]; exact canon_eq V.Ksort (fun i hi => S.Ln i (hKL i hi))
    have hLc : canon n Ll = L := by
      rw [canon_congr (rep_toFinset hL)]; exact canon_eq V.Lsort S.Ln
    exact leaf_sound S hy0 hy8 hrows hcz hKc hLc hleaf
  · push Not at hpos
    exact kink_sound S rfl hy0 hrows hrow hA hpos

/-- Layer B, `m ≥ 4`: a passed `check4` gives `6R ≤ 0` for every valid configuration -/
theorem core4 {n c m : ℕ} {tabs : ℕ → List Row} {P : ℕ} (hP : 0 < P) {certs : ℕ → List (Key × DCert Rw)}
    (hchk : ∀ p < P, check4 n c m tabs (certs p) P p = true) (hc : c < n) (hm : 4 ≤ m) (hne : n % 2 = 0)
    (hce : c % 2 = 0) (hcov : ∀ τ, τ ≠ 0 → τ < n → τ % 2 = 0 → Covers n τ (tabs τ))
    {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L)
    (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hrows : ∀ d r, rowOf ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ d = some r → r.Holds y) :
    (goal ⟨n, c, m, Z, Dof n c Z, z, K, L⟩).ev y + (const ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : ℝ) ≤ 0 := by
  obtain ⟨hhit, hKdef⟩ := V.m4 (by omega)
  have hKL : ∀ i ∈ K, i ∈ L := by
    intro i hi; rw [hKdef] at hi; exact List.mem_of_mem_filter hi
  have S := setting_of_valid V hc (by omega) hKL
  have hzn : z < n := S.Zn z V.zZ
  have hcz := covers_tau hne hce hcov S rfl rfl rfl
  obtain ⟨p, hpP, hZ⟩ : ∃ p < P, checkZ4 n c m tabs (Std.HashMap.ofList (certs p)) Z = true := by
    have hmem : Z ∈ (zs n c).zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact mem_zs V
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hp := hchk (e.2 % P) (Nat.mod_lt _ hP)
    unfold check4 at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    have := hp.2 e he
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    exact ⟨_, Nat.mod_lt _ hP, he1 ▸ this⟩
  unfold checkZ4 at hZ
  simp only [List.all_eq_true] at hZ
  set D := Dof n c Z
  set T := L.filter fun i => !Z.contains i
  have hmemG : ∀ i, i ∈ Z ++ T ↔ i ∈ L := by
    intro i
    simp only [List.mem_append, T, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact V.ZL i h
      · exact h
    · intro h
      by_cases hi : i ∈ Z
      · exact Or.inl hi
      · exact Or.inr ⟨h, by simpa using hi⟩
  have hTsub : List.Sublist T (D.filter fun i => !Z.contains i) := by
    apply sublist_of_lt (V.Lsort.filter _) ((pairwise_Dof n c Z).filter _)
    intro i hi
    simp only [T, List.mem_filter] at hi ⊢
    exact ⟨mem_Dof.2 ⟨(V.LD i hi.1).1, inCZZ_false.2 (V.LD i hi.1).2⟩, hi.2⟩
  set P : List ℕ → Bool := fun G => !hitZZ n c Z (mulSet n (0 :: G) (m - 2)) with hPdef
  have hP : ∀ A B : List ℕ, (∀ x ∈ A, x ∈ B) → P B = true → P A = true := by
    intro A B hAB hB
    simp only [hPdef, Bool.not_eq_true'] at hB ⊢
    by_contra hA
    rw [Bool.not_eq_false] at hA
    have := hitZZ_mono (mulSet_mono (E := 0 :: A) (E' := 0 :: B) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hAB x hx)) (m - 2)) hA
    rw [hB] at this
    exact absurd this (by simp)
  have hPG : P (Z ++ T) = true := by
    simp only [hPdef, Bool.not_eq_true']
    rw [mulSet_congr (E' := 0 :: L) (fun x => by simp only [List.mem_cons, hmemG x])]
    exact hhit
  have hG := grow_complete P hP _ Z T hTsub hPG
  have hcan : canon n (Z ++ T) = L := by
    rw [canon_congr hmemG]; exact canon_eq V.Lsort S.Ln
  have hleafs := hZ (Z ++ T) hG
  simp only [hcan, ← hKdef, List.all_eq_true] at hleafs
  exact leaf_sound S hy0 hy8 hrows hcz (canon_eq V.Ksort (fun i hi => S.Ln i (hKL i hi)))
    (canon_eq V.Lsort S.Ln) (hleafs z V.zZ)

end Shortcut.W8T.R8General.LB
