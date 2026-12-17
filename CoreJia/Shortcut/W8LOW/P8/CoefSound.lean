module
public import Shortcut.W8LOW.P8.Defs
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.List.GetD

@[expose] public section


/-! # W8LOW: the p8final coefficients are upper bounds of the paper's suprema over all indices

`coefK_sound`: for `k ≥ 3`, if `coefK M L h k = some (p, d, fm)` then for **every** allowed index `i`
(`allowedI i L h`), the window value `w_i = ψ_i(f_k(i))` (as in the loop: `f/2` for prime `i` or `i < M`, `f` otherwise,
`min(f, (f+2/i)/2)` for the exceptions `M = 24`, `i ∈ {24,25,27}`) satisfies `w_i ≤ p`, `f_k(i) ≤ d`, and for the
exceptions `w_i ≤ fm`; moreover `1/k ≤ p, d, fm`. The loop only inspects `i < cutoff`; beyond the cutoff
`f_k(i) ≤ (i+k-2)/(ik)`, which decreases in `i` (`fk_le_tail`, `tail_anti`).

`bound_sound`: `C_{m,t} = bound M L m t` dominates `Z_i = (k + g⌊(i-2-2·1)/g⌋)/i` for every allowed non-prime
`i ≥ M` not excluded by the exception rule (`i ≤ 200` from the fold, `i > 200` by `Z_i ≤ 1 + (k-2)/201`). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

variable {M L : ℕ}

/-- the window value used in the loop -/
def wval (M i : ℕ) (f : ℚ) : ℚ :=
  if exception M i then min f ((f + 2 / (i : ℚ)) / 2) else if M ≤ i ∧ !isPrimeI i then f else f / 2

theorem fk_nonneg (i k : ℕ) : 0 ≤ fk i k := by unfold fk; positivity

theorem wval_le (M i : ℕ) {f : ℚ} (hf : 0 ≤ f) : wval M i f ≤ f := by
  unfold wval
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl
  · linarith

/-- `f_k(i) ≤ (i+k-2)/(ik)` -/
theorem fk_le_tail {i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k) :
    fk i k ≤ (((i + k - 2 : ℕ) : ℚ) / ((i * k : ℕ) : ℚ)) := by
  unfold fk
  have hipos : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  set e : ℕ := if evenB i && evenB k then 2 else 0
  have h1 : (((i - 2 - e) / k : ℕ) : ℚ) ≤ ((i - 2 - e : ℕ) : ℚ) / k := Nat.cast_div_le
  have h2 : ((i - 2 - e : ℕ) : ℚ) ≤ (i : ℚ) - 2 := by
    have : i - 2 - e ≤ i - 2 := Nat.sub_le _ _
    have h' : ((i - 2 : ℕ) : ℚ) = (i : ℚ) - 2 := by rw [Nat.cast_sub hi]; norm_num
    calc ((i - 2 - e : ℕ) : ℚ) ≤ ((i - 2 : ℕ) : ℚ) := by exact_mod_cast this
      _ = (i : ℚ) - 2 := h'
  have hcast : ((i + k - 2 : ℕ) : ℚ) = (i : ℚ) + k - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, Nat.cast_mul, div_le_div_iff₀ hipos (mul_pos hipos hkpos)]
  push_cast
  have h3 : (((i - 2 - e) / k : ℕ) : ℚ) * k ≤ (i : ℚ) - 2 := by
    calc (((i - 2 - e) / k : ℕ) : ℚ) * k ≤ ((i - 2 - e : ℕ) : ℚ) / k * k := by gcongr
      _ = ((i - 2 - e : ℕ) : ℚ) := by field_simp
      _ ≤ (i : ℚ) - 2 := h2
  nlinarith

/-- `(i+k-2)/(ik)` decreases in `i` for `k ≥ 2` -/
theorem tail_anti {i i' k : ℕ} (hi : 1 ≤ i) (hii : i ≤ i') (hk : 2 ≤ k) :
    (((i' + k - 2 : ℕ) : ℚ) / ((i' * k : ℕ) : ℚ)) ≤ (((i + k - 2 : ℕ) : ℚ) / ((i * k : ℕ) : ℚ)) := by
  have hipos : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  have hi'pos : (0 : ℚ) < i' := by exact_mod_cast (show 0 < i' by omega)
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have c1 : ((i + k - 2 : ℕ) : ℚ) = (i : ℚ) + k - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((i' + k - 2 : ℕ) : ℚ) = (i' : ℚ) + k - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1, c2, Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (mul_pos hi'pos hkpos) (mul_pos hipos hkpos)]
  have hii' : (i : ℚ) ≤ i' := by exact_mod_cast hii
  have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (sub_nonneg.2 hii') (sub_nonneg.2 hk2)]

/-- loop invariant -/
theorem coefLoop_sound (M L h k : ℕ) (hk : 3 ≤ k) :
    ∀ (fuel i : ℕ) (p d fm p' d' fm' : ℚ), 1 ≤ i → coefLoop M L h k fuel i (p, d, fm) = some (p', d', fm') →
      p ≤ p' ∧ d ≤ d' ∧ fm ≤ fm' ∧
      ∀ i', i ≤ i' → allowedI i' L h = true →
        wval M i' (fk i' k) ≤ p' ∧ fk i' k ≤ d' ∧ (exception M i' = true → wval M i' (fk i' k) ≤ fm')
  | 0, _, _, _, _, _, _, _, _, hloop => by simp [coefLoop] at hloop
  | fuel + 1, i, p, d, fm, p', d', fm', hi, hloop => by
    have IH := coefLoop_sound M L h k hk fuel (i + 1)
    have step : ∀ W FM : ℚ, coefLoop M L h k fuel (i + 1) (max p W, max d (fk i k), FM) = some (p', d', fm') →
        W = wval M i (fk i k) → fm ≤ FM → (exception M i = true → W ≤ FM) →
        p ≤ p' ∧ d ≤ d' ∧ fm ≤ fm' ∧
        ∀ i', i ≤ i' → allowedI i' L h = true →
          wval M i' (fk i' k) ≤ p' ∧ fk i' k ≤ d' ∧ (exception M i' = true → wval M i' (fk i' k) ≤ fm') := by
      intro W FM hl hW hfm hex
      obtain ⟨h1, h2, h3, h4⟩ := IH _ _ _ p' d' fm' (by omega) hl
      refine ⟨(le_max_left _ _).trans h1, (le_max_left _ _).trans h2, hfm.trans h3, ?_⟩
      intro i' hii' hall'
      rcases eq_or_lt_of_le hii' with rfl | hlt
      · refine ⟨hW ▸ (le_max_right _ _).trans h1, (le_max_right _ _).trans h2, fun hx => ?_⟩
        rw [← hW]; exact (hex hx).trans h3
      · exact h4 i' hlt hall'
    simp only [coefLoop] at hloop
    split_ifs at hloop with hcut hall hex hw0
    · -- cutoff
      simp only [Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl, rfl⟩ := hloop
      refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
      intro i' hii' _
      have hf := (fk_le_tail (i := i') (k := k) (by omega) (by omega)).trans
        (tail_anti (i := i) (i' := i') (k := k) hi hii' (by omega))
      have hf' := hf.trans hcut.2
      have hw := (wval_le M i' (fk_nonneg i' k)).trans hf'
      refine ⟨hw.trans (min_le_left _ _), hf'.trans (min_le_right _ _), ?_⟩
      intro hex
      exfalso
      simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hex
      omega
    · exact step _ _ hloop (by simp [wval, hex]) (by simp) (fun _ => by simp) 
    · exact step _ _ hloop (by unfold wval; rw [if_neg hex, if_pos hw0]) le_rfl (fun h => absurd h hex)
    · exact step _ _ hloop (by unfold wval; rw [if_neg hex, if_neg hw0]) le_rfl (fun h => absurd h hex)
    · -- not allowed
      obtain ⟨h1, h2, h3, h4⟩ := IH _ _ _ p' d' fm' (by omega) hloop
      refine ⟨h1, h2, h3, ?_⟩
      intro i' hii' hall'
      rcases eq_or_lt_of_le hii' with rfl | hlt
      · exact absurd hall' hall
      · exact h4 i' hlt hall'

/-- **soundness of `coefK`** (`k ≥ 3`) -/
theorem coefK_sound {M L h k : ℕ} (hk : 3 ≤ k) {p d fm : ℚ} (hc : coefK M L h k = some (p, d, fm)) :
    1 / (k : ℚ) ≤ p ∧ 1 / (k : ℚ) ≤ d ∧ 1 / (k : ℚ) ≤ fm ∧
      1 / (2 * (max (if L == 7 then 7 else 8) (h + 2) : ℕ) : ℚ) ≤ fm ∧
      ∀ i, allowedI i L h = true →
        wval M i (fk i k) ≤ p ∧ fk i k ≤ d ∧ (exception M i = true → wval M i (fk i k) ≤ fm) := by
  unfold coefK at hc
  simp only [show ¬ k ≤ 2 by omega, if_false] at hc
  obtain ⟨h1, h2, h3, h4⟩ := coefLoop_sound M L h k hk 40000 7 _ _ _ p d fm (by norm_num) hc
  refine ⟨h1, h2, (le_max_left _ _).trans h3, (le_max_right _ _).trans h3, fun i hall => h4 i ?_ hall⟩
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq] at hall
  omega

/-- a monotone fold dominates its start and every recorded value -/
theorem foldl_dom {α : Type*} (s : ℚ → α → ℚ) (P : α → Prop) (F : α → ℚ)
    (hmono : ∀ C i, C ≤ s C i) (hrec : ∀ C i, P i → F i ≤ s C i) :
    ∀ (l : List α) (init : ℚ), init ≤ l.foldl s init ∧ ∀ i ∈ l, P i → F i ≤ l.foldl s init
  | [], init => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: l, init => by
    obtain ⟨h1, h2⟩ := foldl_dom s P F hmono hrec l (s init x)
    refine ⟨(hmono init x).trans h1, ?_⟩
    intro i hi hP
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (hrec init i hP).trans h1
    · exact h2 i hi hP

/-- `Z_i` of the pair `(m,t)` -/
def zval (m t i : ℕ) : ℚ :=
  ((Nat.gcd m t * ((i - 2 - (if evenB i && evenB (Nat.gcd m t) then 2 else 0)) / Nat.gcd m t) + (m + t) : ℕ) : ℚ) / i

/-- **soundness of `C_{m,t}`** -/
theorem bound_sound {M L m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (i : ℕ) (hMi : M ≤ i) (hp : isPrimeI i = false)
    (hall : allowedI i L 0 = true)
    (hex : ¬ (exception M i = true ∧ (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1)) :
    zval m t i ≤ bound M L m t := by
  have hi7 : 7 ≤ i := by
    simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq] at hall; omega
  have hb : bound M L m t = List.foldl (fun C i => if isPrimeI i || !allowedI i L 0 then C else
        if exception M i && (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1 then C else max C (zval m t i))
        (1 + ((m + t - 2 : ℕ) : ℚ) / 201) (List.range' M (201 - M)) := rfl
  rw [hb]
  by_cases h200 : i ≤ 200
  · exact (foldl_dom
      (fun C i => if isPrimeI i || !allowedI i L 0 then C else
        if exception M i && (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1 then C else max C (zval m t i))
      (fun i => isPrimeI i = false ∧ allowedI i L 0 = true ∧
        ¬ (exception M i = true ∧ (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1))
      (zval m t)
      (fun C i => by
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact le_max_left _ _)
      (fun C i hP => by
        obtain ⟨h1, h2, h3⟩ := hP
        rw [if_neg (by simp [h1, h2])]
        rw [if_neg (by simpa using h3)]
        exact le_max_right _ _)
      (List.range' M (201 - M)) (1 + ((m + t - 2 : ℕ) : ℚ) / 201)).2 i
      (List.mem_range'_1.2 ⟨hMi, by omega⟩) ⟨hp, hall, hex⟩
  · -- `i > 200`: the base value
    push Not at h200
    have base := (foldl_dom
      (fun C i => if isPrimeI i || !allowedI i L 0 then C else
        if exception M i && (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1 then C else max C (zval m t i))
      (fun _ => False) (zval m t)
      (fun C i => by
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact le_max_left _ _)
      (fun C i hP => hP.elim) (List.range' M (201 - M)) (1 + ((m + t - 2 : ℕ) : ℚ) / 201)).1
    refine le_trans ?_ base
    · -- `Z_i ≤ (i + k - 2)/i ≤ 1 + (k-2)/201`
      set g := Nat.gcd m t
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
      have hipos : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
      have hnum : g * ((i - 2 - (if evenB i && evenB g then 2 else 0)) / g) ≤ i - 2 := by
        calc g * ((i - 2 - (if evenB i && evenB g then 2 else 0)) / g)
            ≤ i - 2 - (if evenB i && evenB g then 2 else 0) := by
              rw [mul_comm]; exact Nat.div_mul_le_self _ _
          _ ≤ i - 2 := Nat.sub_le _ _
      unfold zval
      rw [div_le_iff₀ hipos]
      have h1 : ((g * ((i - 2 - (if evenB i && evenB g then 2 else 0)) / g) + (m + t) : ℕ) : ℚ) ≤
          (i : ℚ) - 2 + (m + t) := by
        have : g * ((i - 2 - (if evenB i && evenB g then 2 else 0)) / g) + (m + t) ≤ (i - 2) + (m + t) := by
          omega
        have h' : (((i - 2) + (m + t) : ℕ) : ℚ) = (i : ℚ) - 2 + (m + t) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
        calc _ ≤ (((i - 2) + (m + t) : ℕ) : ℚ) := by exact_mod_cast this
          _ = _ := h'
      have h2 : ((m + t - 2 : ℕ) : ℚ) = (m : ℚ) + t - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2]
      have hk : (2 : ℚ) ≤ m + t := by
        have : (2 : ℕ) ≤ m + t := by omega
        exact_mod_cast this
      have hi201 : (201 : ℚ) ≤ i := by exact_mod_cast (show 201 ≤ i by omega)
      have : ((m : ℚ) + t - 2) / 201 * i ≥ (m + t - 2) := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
        nlinarith
      nlinarith

theorem mapM_range' {β : Type*} (f : ℕ → Option β) (d : β) :
    ∀ (n s : ℕ) (l' : List β), (List.range' s n).mapM f = some l' → ∀ j < n, f (s + j) = some (l'.getD j d)
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, s, l', h, j, hj => by
    rw [List.range'_succ, List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases j with _ | j
    · simpa using hb
    · have := mapM_range' f d n (s + 1) bs hbs j (by omega)
      rw [show s + (j + 1) = s + 1 + j by omega, this]
      simp

theorem bnd_eq (C : Coef) (hC : C.Cb = bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)) (m t : ℕ) :
    C.bnd M L m t = bound M L m t := by
  unfold Coef.bnd
  rw [hC]
  generalize bndPairs = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons]
    cases hx : ((m, t) == x)
    · simpa using ih
    · simp only [beq_iff_eq] at hx; subst hx; simp

/-- **soundness of `mkCoef`**: the tables dominate the paper's suprema over all allowed indices -/
theorem mkCoef_sound {M L h : ℕ} {C : Coef} (hC : mkCoef M L h = some C) :
    (∀ k : ℕ, 3 ≤ k → k ≤ 60 →
      1 / (k : ℚ) ≤ C.p k ∧ 1 / (k : ℚ) ≤ C.d (k + 2) ∧ 1 / (k : ℚ) ≤ C.f k ∧
      1 / (2 * (max (if L == 7 then 7 else 8) (h + 2) : ℕ) : ℚ) ≤ C.f k ∧
      ∀ i, allowedI i L h = true →
        wval M i (fk i k) ≤ C.p k ∧ fk i k ≤ C.d (k + 2) ∧ (exception M i = true → wval M i (fk i k) ≤ C.f k)) ∧
    (∀ m t, 1 ≤ m → 1 ≤ t → ∀ i, M ≤ i → isPrimeI i = false → allowedI i L 0 = true →
      ¬ (exception M i = true ∧ (zval m t i + 2 * ((m + t : ℕ) : ℚ) / i) / 2 ≤ 1) →
      zval m t i ≤ C.bnd M L m t) := by
  unfold mkCoef at hC
  cases hcs : (List.range' 2 59).mapM (coefK M L h) with
  | none => simp [hcs] at hC
  | some cs =>
  simp only [hcs, Option.some.injEq] at hC
  subst hC
  refine ⟨?_, fun m t hm ht i hMi hp hall hex => ?_⟩
  · intro k hk3 hk60
    have hck := mapM_range' (coefK M L h) (0, 0, 0) 59 2 cs hcs (k - 2) (by omega)
    rw [show 2 + (k - 2) = k by omega] at hck
    have hP : Coef.p ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
        bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ k = (cs.getD (k - 2) (0, 0, 0)).1 := by
      unfold Coef.p
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.1)
    have hD : Coef.d ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
        bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ (k + 2) = (cs.getD (k - 2) (0, 0, 0)).2.1 := by
      unfold Coef.d
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      rw [show k + 2 - [(0 : ℚ), 0, 0, 1].length = k - 2 by simp <;> omega]
      exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.2.1)
    have hF : Coef.f ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
        bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ k = (cs.getD (k - 2) (0, 0, 0)).2.2 := by
      unfold Coef.f
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.2.2)
    rw [hP, hD, hF]
    exact coefK_sound (M := M) (L := L) (h := h) hk3 hck
  · rw [bnd_eq _ rfl]
    exact bound_sound hm ht i hMi hp hall hex

/-- the `k = 2` entries: `P_2 = 1/2 ≤ P_2^0` -/
theorem mkCoef_two {M L h : ℕ} {C : Coef} (hC : mkCoef M L h = some C) :
    C.p 2 = 1 / 2 ∧ (1 / 2 : ℚ) ≤ C.f 2 := by
  unfold mkCoef at hC
  cases hcs : (List.range' 2 59).mapM (coefK M L h) with
  | none => simp [hcs] at hC
  | some cs =>
  simp only [hcs, Option.some.injEq] at hC
  subst hC
  have hck := mapM_range' (coefK M L h) (0, 0, 0) 59 2 cs hcs 0 (by omega)
  simp only [add_zero, coefK, show (2 : ℕ) ≤ 2 from le_rfl, if_true, Option.some.injEq] at hck
  have hP : Coef.p ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
      bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ 2 = (cs.getD 0 (0, 0, 0)).1 := by
    unfold Coef.p
    rw [List.getD_append_right _ _ _ _ (by simp)]
    exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.1)
  have hF : Coef.f ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
      bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩ 2 = (cs.getD 0 (0, 0, 0)).2.2 := by
    unfold Coef.f
    rw [List.getD_append_right _ _ _ _ (by simp)]
    exact List.getD_map (l := cs) (d := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (f := fun x : ℚ × ℚ × ℚ => x.2.2)
  rw [hP, hF, ← hck]
  refine ⟨by norm_num, ?_⟩
  simp only
  exact le_trans (by norm_num) (le_max_left _ _)

end Shortcut.W8LOW.P8

#print axioms Shortcut.W8LOW.P8.coefK_sound
#print axioms Shortcut.W8LOW.P8.bound_sound
#print axioms Shortcut.W8LOW.P8.mkCoef_sound
#print axioms Shortcut.W8LOW.P8.mkCoef_two
