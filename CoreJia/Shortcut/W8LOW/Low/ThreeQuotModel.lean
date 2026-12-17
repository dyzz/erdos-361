module
public import Shortcut.W8LOW.Low.ThreeQuot
public import Shortcut.W8LOW.Low.FamWord
public import Shortcut.W8LOW.Low.IdxModel
public import Shortcut.W8LOW.W8.Main

@[expose] public section


/-!
# `lem:cj-threequot` at model level (paper 8.157)

For an unpaid model with first clock `(a, ρ)`, zero time only at the origin, generating bottom labels,
`1/6 ≤ d ≤ 1/4`, `ℓ > 7`, and all half-full subgroups `∋ σ, ∌ ν` of index `≥ 24`: every subgroup
`H ∋ σ, ∌ ν` of index `n ∈ {24,25,27}` has at most two half-full classes.

Proof as in the paper: `G/H ≅ ℤ/n` with the target normalised to `c ∈ {12,5,3,9}` (indices `3,4,5` excluded by
lem:cj-d23-indices (i)), `k ∈ {4,5}` with `k ≤ 1/d ≤ k+1`, `B = bound/d`; the budget rows come from
eq:cj-Slow and lem:cj-gate (i); `|A| ≥ ⌊2n/(k+3)⌋` from lem:cj-prefix-rank (`Q_0 = 24`); generation of `A` from
the bottom labels (`ℓ ∤ n`); the class rows from `hyp_rows`; then the finite certificate `W8.w8_finite`
gives `n·score/d ≤ n·B`, i.e. paid.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Shortcut.W8LOW.W8

/-! ### reductions `G → ℤ/n → ℤ/m` -/

section Psi
variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {n : ℕ} [NeZero n]

def psi (e : (G ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) : G →+ ZMod m :=
  (ZMod.castHom hm (ZMod m)).toAddMonoidHom.comp (e.toAddMonoidHom.comp (QuotientAddGroup.mk' H))

theorem psi_apply (e : (G ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) (x : G) :
    psi e m hm x = ((e (x : G ⧸ H)).val : ZMod m) := by
  show ZMod.castHom hm (ZMod m) (e (x : G ⧸ H)) = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem psi_surj (e : (G ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) : Function.Surjective (psi e m hm) := by
  intro t
  obtain ⟨i, hi⟩ := ZMod.ringHom_surjective (ZMod.castHom hm (ZMod m)) t
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective H (e.symm i)
  refine ⟨x, ?_⟩
  simp only [psi, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, hx,
    AddEquiv.apply_symm_apply]
  exact hi

theorem psi_index (e : (G ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) : (psi e m hm).ker.index = m := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (psi_surj e m hm)]
  have : NeZero m := ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hm))⟩
  simp

end Psi

/-! ### normalising the target -/

def mulE {n : ℕ} (u v : ZMod n) (huv : u * v = 1) : ZMod n ≃+ ZMod n where
  toFun x := u * x
  invFun x := v * x
  left_inv x := by simp only; rw [← mul_assoc, mul_comm v u, huv, one_mul]
  right_inv x := by simp only; rw [← mul_assoc, huv, one_mul]
  map_add' := mul_add u

theorem normalize {Q : Type*} [AddCommGroup Q] {n : ℕ} (hn : n = 24 ∨ n = 25 ∨ n = 27) (e0 : Q ≃+ ZMod n)
    (y : Q) (h0 : e0 y ≠ 0) (h3 : 3 ∣ n → 3 ∣ (e0 y).val) (h4 : 4 ∣ n → 4 ∣ (e0 y).val)
    (h5 : 5 ∣ n → 5 ∣ (e0 y).val) :
    ∃ (e : Q ≃+ ZMod n) (c : ℕ), ((n = 24 ∧ c = 12) ∨ (n = 25 ∧ c = 5) ∨ (n = 27 ∧ c = 3) ∨ (n = 27 ∧ c = 9))
      ∧ e y = c := by
  generalize ht : e0 y = t at h0 h3 h4 h5
  rcases hn with rfl | rfl | rfl
  · have key : ∀ t : ZMod 24, t ≠ 0 → 3 ∣ t.val → 4 ∣ t.val → ∃ u v : ZMod 24, u * v = 1 ∧ u * t = 12 := by
      decide
    obtain ⟨u, v, huv, hut⟩ := key t h0 (h3 (by norm_num)) (h4 (by norm_num))
    refine ⟨e0.trans (mulE u v huv), 12, Or.inl ⟨rfl, rfl⟩, ?_⟩
    simp only [AddEquiv.trans_apply, ht]
    exact hut
  · have key : ∀ t : ZMod 25, t ≠ 0 → 5 ∣ t.val → ∃ u v : ZMod 25, u * v = 1 ∧ u * t = 5 := by
      decide
    obtain ⟨u, v, huv, hut⟩ := key t h0 (h5 (by norm_num))
    refine ⟨e0.trans (mulE u v huv), 5, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    simp only [AddEquiv.trans_apply, ht]
    exact hut
  · have key : ∀ t : ZMod 27, t ≠ 0 → 3 ∣ t.val →
        ∃ u v : ZMod 27, u * v = 1 ∧ (u * t = 3 ∨ u * t = 9) := by
      decide
    obtain ⟨u, v, huv, hut | hut⟩ := key t h0 (h3 (by norm_num))
    · refine ⟨e0.trans (mulE u v huv), 3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      simp only [AddEquiv.trans_apply, ht]
      exact hut
    · refine ⟨e0.trans (mulE u v huv), 9, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      simp only [AddEquiv.trans_apply, ht]
      exact hut

/-! ### budget rows -/

theorem budget_rows {k : ℕ} (hk : k = 4 ∨ k = 5) {h B : ℝ} (hkh : (k : ℝ) ≤ h) (hh1 : h ≤ k + 1)
    (g1 : 1 - h / (k + 1) ≤ B) (g2 : h / ((k + 1) * (k + 2)) ≤ B) :
    1 ≤ ((k : ℝ) + 3) * B ∧ 12 - h ≤ 54 * B := by
  rcases hk with rfl | rfl <;> norm_num at hkh hh1 g1 g2 ⊢
  · rcases le_total h (30 / 7) with h' | h' <;> constructor <;> linarith
  · rcases le_total h (21 / 4) with h' | h' <;> constructor <;> linarith

theorem no_big_prime {p n : ℕ} (hp : p.Prime) (h7 : 7 < p) (hn : n = 24 ∨ n = 25 ∨ n = 27) (hpn : p ∣ n) :
    False := by
  have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn
  rcases hn with rfl | rfl | rfl <;> interval_cases p <;> first | omega | norm_num at hp

theorem card_of_real {n k c : ℕ} (hn : n = 24 ∨ n = 25 ∨ n = 27) (hk : k = 4 ∨ k = 5)
    (h : (n : ℝ) * (2 / ((k : ℝ) + 3) - 1 / 24) < c) : 2 * n / (k + 3) ≤ c := by
  rcases hn with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> norm_num at h ⊢ <;>
    by_contra hc <;> push Not at hc <;> interval_cases c <;> norm_num at h

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem B_lower (X : Model q ℓ) {k : ℕ} (hk1 : 1 ≤ k) (h1 : 1 / ((k : ℝ) + 1) ≤ X.d) (h2 : X.d ≤ 1 / (k : ℝ)) :
    1 - (1 / X.d) / ((k : ℝ) + 1) ≤ X.bound / X.d ∧
      (1 / X.d) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ X.bound / X.d := by
  have hd := X.positive
  have e1 := (env_ge_gap hk1 h1 h2).trans (env_le_bound X)
  have e2 := (env_ge_band k h1).trans (env_le_bound X)
  constructor
  · rw [le_div_iff₀ hd]
    have : (1 - 1 / X.d / ((k : ℝ) + 1)) * X.d = X.d - 1 / ((k : ℝ) + 1) := by field_simp
    linarith
  · rw [le_div_iff₀ hd]
    have : 1 / X.d / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * X.d = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
    linarith

/-! ### the target's residues and generation -/

/-- lem:cj-d23-indices (i) at `k = 4`: the target lies in every subgroup of index `3, 4, 5` -/
theorem c_dvd (X : Model q ℓ) (hu : ¬ X.Paid) (hd4 : X.d ≤ 1 / 4) (H : AddSubgroup (ZMod q × ZMod ℓ))
    {n : ℕ} [NeZero n] (e : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) (m : ℕ) (hm : m ∣ n) (hm5 : m ≤ 5) :
    m ∣ (e (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H)).val := by
  by_contra hc
  have hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ (psi e m hm).ker := by
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc
  have := indices_i X hu _ hν 4 (by norm_num) (by push_cast; linarith)
  rw [psi_index] at this
  omega

theorem gen_act (X : Model q ℓ) (hgenX : AddSubgroup.closure {g : ZMod q | 0 < intervalMass (X.layers 0 g) X.d} = ⊤)
    (hl : 7 < ℓ) (H : AddSubgroup (ZMod q × ZMod ℓ)) {n : ℕ} [NeZero n] (hn : n = 24 ∨ n = 25 ∨ n = 27)
    (e : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) (g : ℕ) (hg1 : 1 < g) (hg : g ∣ n) :
    ∃ i ∈ actZ (lift X) X.d H e, ¬ g ∣ i.val := by
  by_contra hc
  push Not at hc
  set ψ := psi e g hg
  have h1 : ∀ x : ZMod q, x ∈ {g : ZMod q | 0 < intervalMass (X.layers 0 g) X.d} →
      x ∈ (ψ.comp (AddMonoidHom.inl (ZMod q) (ZMod ℓ))).ker := by
    intro x hx
    simp only [Set.mem_ofPred_eq, intervalMass] at hx
    have hne : volume (X.layers 0 x ∩ Icc 0 X.d) ≠ 0 := fun h0 => by simp [h0] at hx
    obtain ⟨t, ht1, ht2⟩ := nonempty_of_measure_ne_zero hne
    have hact : e (((x, 0) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H) ∈ actZ (lift X) X.d H e := by
      simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and, AddEquiv.symm_apply_apply]
      exact ⟨(x, 0), mem_lab.2 rfl, t, by simpa [lift] using ht1, ht2.2⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.inl_apply, psi_apply,
      ZMod.natCast_eq_zero_iff]
    exact hc _ hact
  have h2 : ∀ x : ZMod q, ψ (x, 0) = 0 := by
    intro x
    have hle := (AddSubgroup.closure_le _).2 h1
    rw [hgenX] at hle
    have := hle (AddSubgroup.mem_top x)
    simpa using this
  have hcop : Nat.Coprime ℓ g := by
    rw [Nat.Prime.coprime_iff_not_dvd X.prime]
    intro hlg
    exact no_big_prime X.prime hl hn (hlg.trans hg)
  have h3 : ∀ y : ZMod ℓ, ψ (0, y) = 0 := by
    intro y
    have hy : ℓ • ((0, y) : ZMod q × ZMod ℓ) = 0 := by
      ext
      · simp
      · simp [nsmul_eq_mul]
    have h := congrArg ψ hy
    rw [map_nsmul, map_zero, nsmul_eq_mul, ← ZMod.coe_unitOfCoprime ℓ hcop] at h
    exact (Units.mul_right_eq_zero _).1 h
  have h4 : ∀ z, ψ z = 0 := by
    rintro ⟨x, y⟩
    have : ((x, y) : ZMod q × ZMod ℓ) = (x, 0) + (0, y) := by simp
    rw [this, map_add, h2, h3, add_zero]
  obtain ⟨z, hz⟩ := psi_surj e g hg 1
  rw [h4] at hz
  have : ((1 : ℕ) : ZMod g) = 0 := by rw [Nat.cast_one]; exact hz.symm
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this
  omega

/-! ### cardinalities -/

theorem halfZ_card {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a d : ℝ} {H : AddSubgroup Q}
    {n : ℕ} [NeZero n] (e : (Q ⧸ H) ≃+ ZMod n) :
    (halfZ Ω a d H e).card = (Finset.univ.filter (HalfFull Ω a d H)).card := by
  apply Finset.card_bij' (fun i _ => e.symm i) (fun y _ => e y)
  · intro i hi; simpa [halfZ] using hi
  · intro y hy; simpa [halfZ] using hy
  · intro i _; simp
  · intro y _; simp

theorem cls_card_le_actZ {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {d : ℝ} {H : AddSubgroup Q}
    {n : ℕ} [NeZero n] (e : (Q ⧸ H) ≃+ ZMod n) :
    (cls Ω d H).card ≤ (actZ Ω d H e).card := by
  apply Finset.card_le_card_of_injOn (fun y => e y)
  · intro y hy
    simp only [Finset.mem_coe] at hy ⊢
    obtain ⟨g, hg, rfl⟩ := mem_img.1 hy
    simp only [At, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨t, ht1, ht2⟩ := hg
    simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and, AddEquiv.symm_apply_apply]
    exact ⟨g, mem_lab.2 rfl, t, ht1, ht2.2⟩
  · intro y _ y' _ h
    exact e.injective h

/-! ### the lemma -/

theorem threequot_core (X : Model q ℓ) (hu : ¬ X.Paid)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t)
    (hgenX : AddSubgroup.closure {g : ZMod q | 0 < intervalMass (X.layers 0 g) X.d} = ⊤)
    (hd1 : 1 / 6 ≤ X.d) (hd2 : X.d ≤ 1 / 4) (hl : 7 < ℓ)
    (hQ0 : ∀ K : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ K →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K → ∀ y, HalfFull (lift X) a X.d K y → 24 ≤ K.index)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσH : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hνH : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H)
    {n : ℕ} [NeZero n] (hn : H.index = n) (e : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n) (c : ℕ)
    (hnc : (n = 24 ∧ c = 12) ∨ (n = 25 ∧ c = 5) ∨ (n = 27 ∧ c = 3) ∨ (n = 27 ∧ c = 9))
    (he : e (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H) = c) :
    (Finset.univ.filter (HalfFull (lift X) a X.d H)).card ≤ 2 := by
  by_contra hc
  push Not at hc
  have hn3 : n = 24 ∨ n = 25 ∨ n = 27 := by omega
  have C := lift_clock X ha had hρ hleast
  have hz := lift_hz X hz0
  have hd := X.positive
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℕ, (k = 4 ∨ k = 5) ∧ 1 / ((k : ℝ) + 1) ≤ X.d ∧ X.d ≤ 1 / (k : ℝ) := by
    rcases le_total (1 / 5 : ℝ) X.d with h | h
    · exact ⟨4, Or.inl rfl, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨5, Or.inr rfl, by norm_num; linarith, by norm_num; linarith⟩
  have hk0 : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hkd : (k : ℝ) * X.d ≤ 1 := by
    rw [le_div_iff₀ hk0] at hk2; linarith
  have hkh : (k : ℝ) ≤ 1 / X.d := by rw [le_div_iff₀ hd]; exact hkd
  have hkh1 : 1 / X.d ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hd]; rw [div_le_iff₀ (by positivity)] at hk1; linarith
  obtain ⟨g1, g2⟩ := B_lower X (by omega) hk1 hk2
  obtain ⟨b2, b6⟩ := budget_rows hk hkh hkh1 g1 g2
  have b3 : (k : ℝ) + 1 - 1 / X.d ≤ ((k : ℝ) + 1) * (X.bound / X.d) := by
    have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] at this
    exact this
  have b4 : 1 / X.d ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * (X.bound / X.d) := by
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2))
    rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≠ 0)] at this
    exact this
  have hB0 : 0 ≤ X.bound / X.d := div_nonneg ((envelope_nonneg X.d).trans (env_le_bound X)) hd.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have b5 : 1 ≤ (n : ℝ) * (X.bound / X.d) := by
    have gi := gate_i X H hνH
    rw [hn, div_le_iff₀ hn0] at gi
    rw [show (n : ℝ) * (X.bound / X.d) = X.bound * n / X.d by ring, le_div_iff₀ hd]
    linarith
  have HY := hyp_rows (e := e) C hz hσH (by rcases hk with rfl | rfl <;> norm_num) hkh hkh1 hB0 b2 b3 b4 b5 b6
  rw [he] at HY
  -- `|Z| ≥ 3`
  have hZ3 : 3 ≤ (halfZ (lift X) a X.d H e).card := by rw [halfZ_card]; omega
  -- generation
  have hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ i ∈ actZ (lift X) X.d H e, ¬ g ∣ i.val :=
    fun g hg1 hg => gen_act X hgenX hl H hn3 e g hg1 hg
  -- `|A| ≥ ⌊2n/(k+3)⌋` (lem:cj-prefix-rank with `Q_0 = 24`)
  have hcard : 2 * n / (k + 3) ≤ (actZ (lift X) X.d H e).card := by
    have hpr := prefix_rank_F (lift_admissible X) ha C.root C.least hd le_rfl (by linarith) hσH hνH 24
      (by norm_num) (fun K hσK hνK hKI y hy => by have := hQ0 K hσK hνK y hy; omega)
    have hS : X.bound < prefixMass (lift X) X.d := by rw [prefixMass_lift]; exact lt_of_not_ge hu
    have hm : max 0 (1 - 2 * a / X.d) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ 2 * a / X.d := by positivity
      linarith)
    have hBk : 1 / ((k : ℝ) + 3) ≤ X.bound / X.d := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hFd : X.bound / X.d < prefixMass (lift X) X.d / X.d := div_lt_div_of_pos_right hS hd
    have hcl : ((cls (lift X) X.d H).card : ℝ) ≤ (actZ (lift X) X.d H e).card := by
      exact_mod_cast cls_card_le_actZ e
    rw [hn] at hpr
    apply card_of_real hn3 hk
    have h5 : 2 / ((k : ℝ) + 3) - 1 / 24 < ((cls (lift X) X.d H).card : ℝ) / n := by
      have : 2 * prefixMass (lift X) X.d / X.d = 2 * (prefixMass (lift X) X.d / X.d) := by ring
      have h6 : max 0 (1 - 2 * a / X.d) / 24 ≤ 1 / 24 := by linarith
      have h7 : 2 / ((k : ℝ) + 3) = 2 * (1 / ((k : ℝ) + 3)) := by ring
      linarith
    rw [lt_div_iff₀ hn0] at h5
    nlinarith
  -- avoidance
  have havoid : ∀ z ∈ halfZ (lift X) a X.d H e, ∀ z' ∈ halfZ (lift X) a X.d H e, ∀ l : List (ZMod n),
      l.length + 2 = k → (∀ b ∈ l, b ∈ actZ (lift X) X.d H e) → z + z' + l.sum ≠ (c : ZMod n) := by
    have := avoidZ (e := e) C hσH hkd
    rwa [he] at this
  have hfin := w8_finite c hnc k hk _ _ (zero_mem_actZ C) (halfZ_sub C) hZ3 hgen hcard havoid HY
  rw [sum_fZ C, prefixMass_lift, hn] at hfin
  apply hu
  rw [mul_div_assoc] at hfin
  have := le_of_mul_le_mul_left hfin hn0
  rwa [div_le_div_iff_of_pos_right hd] at this

/-- **lem:cj-threequot** (model level) -/
theorem threequot_model (X : Model q ℓ) (hu : ¬ X.Paid)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t)
    (hgenX : AddSubgroup.closure {g : ZMod q | 0 < intervalMass (X.layers 0 g) X.d} = ⊤)
    (hd1 : 1 / 6 ≤ X.d) (hd2 : X.d ≤ 1 / 4) (hl : 7 < ℓ)
    (hQ0 : ∀ K : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ K →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K → ∀ y, HalfFull (lift X) a X.d K y → 24 ≤ K.index)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσH : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hνH : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (hn : H.index = 24 ∨ H.index = 25 ∨ H.index = 27) :
    (Finset.univ.filter (HalfFull (lift X) a X.d H)).card ≤ 2 := by
  have := model_cyclic X
  have hcyc : IsAddCyclic ((ZMod q × ZMod ℓ) ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  obtain ⟨n, hn'⟩ : ∃ n, H.index = n := ⟨_, rfl⟩
  have : NeZero n := ⟨by rw [← hn']; exact AddSubgroup.index_ne_zero_of_finite⟩
  let e1 : ((ZMod q × ZMod ℓ) ⧸ H) ≃+ ZMod n :=
    (zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hn').toAddEquiv
  rw [hn'] at hn
  have h0 : e1 (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ H) ≠ 0 := by
    intro h
    rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
    exact hνH h
  obtain ⟨e, c, hnc, he⟩ := normalize hn e1 _ h0
    (fun h => c_dvd X hu hd2 H e1 3 h (by norm_num))
    (fun h => c_dvd X hu hd2 H e1 4 h (by norm_num))
    (fun h => c_dvd X hu hd2 H e1 5 h (by norm_num))
  exact threequot_core X hu hz0 ha had hρ hleast hgenX hd1 hd2 hl hQ0 H hσH hνH hn' e c hnc he

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.threequot_model
