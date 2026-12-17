module
public import Shortcut.WIN.SmallIdxOrd
public import Shortcut.W8LOW.Low.ThreeQuotModel
public import Shortcut.W8T.Model.ThirdLarge
public import Shortcut.W8LOW.Low.UnirecModel

@[expose] public section

-- Shortcut.WIN.ThreeQuotOrd
section
/-! # P8 (part): ordinary 8.57 (`lem:cj-threequot`)

For `1/6 ≤ d ≤ 1/4` and no half-full avoiding index `< 24`, a quotient of order `24, 25, 27` has at most two half-full
classes.  Ordinary port of W8LOW `Low.threequot_core`/`threequot_model`: the class-level pieces (`hyp_rows`,
`avoidZ`, `halfZ_sub`, `sum_fZ`, `prefix_rank_F`, `normalize`) and the finite check `W8.w8_finite` are reused
unchanged; the model accessors are replaced:
* `c_dvd` → `WindowInput.dvd_lt` (avoiding indices are `≥ n+2 ≥ 6`);
* `gen_act` → `WindowInput.gen_act` (generation of `A(d)`, `WindowInput.gen`);
* `B_lower`, `gate_i`, `env_le_bound` → the window budget `b`. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.W8
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- the target vanishes in every quotient of order `< n+2` -/
theorem dvd_lt (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (m : ℕ) (hm : m ∣ N) (hmn : m < n + 2) :
    m ∣ (e (ν : Q ⧸ H)).val := by
  by_contra hc
  have := W.idx (psi e m hm).ker (by
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc)
  rw [psi_index] at this
  omega

/-- every nontrivial quotient of `Z/N` is reached by an active class -/
theorem gen_act (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (g : ℕ) (hg1 : 1 < g) (hg : g ∣ N) :
    ∃ i ∈ actZ Ω d H e, ¬ g ∣ i.val := by
  by_contra hc
  push Not at hc
  set ψ := psi e g hg
  have h1 : ∀ x : Q, x ∈ ((At Ω d : Finset Q) : Set Q) → x ∈ ψ.ker := by
    intro x hx
    simp only [At, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    obtain ⟨t, ht1, ht2⟩ := hx
    have hact : e (x : Q ⧸ H) ∈ actZ Ω d H e := by
      simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and, AddEquiv.symm_apply_apply]
      exact ⟨x, mem_lab.2 rfl, t, ht1, ht2.2⟩
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]
    exact hc _ hact
  have hle := (AddSubgroup.closure_le _).2 h1
  rw [W.gen] at hle
  obtain ⟨z, hz⟩ := psi_surj e g hg 1
  rw [AddMonoidHom.mem_ker.mp (hle (AddSubgroup.mem_top z))] at hz
  have : ((1 : ℕ) : ZMod g) = 0 := by rw [Nat.cast_one]; exact hz.symm
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this
  omega

theorem budget_lower (W : WindowInput Ω ν σ a d b n) {k : ℕ} (hk1 : 1 ≤ k) (h1 : 1 / ((k : ℝ) + 1) ≤ d)
    (h2 : d ≤ 1 / (k : ℝ)) :
    1 - (1 / d) / ((k : ℝ) + 1) ≤ b / d ∧ (1 / d) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ b / d := by
  have hd := W.d_pos
  have e1 := (env_ge_gap hk1 h1 h2).trans W.env
  have e2 := (env_ge_band k h1).trans W.env
  constructor
  · rw [le_div_iff₀ hd]
    have : (1 - 1 / d / ((k : ℝ) + 1)) * d = d - 1 / ((k : ℝ) + 1) := by field_simp
    linarith
  · rw [le_div_iff₀ hd]
    have : 1 / d / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * d = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
    linarith

theorem threequot_core (W : WindowInput Ω ν σ a d b n) (hd1 : 1 / 6 ≤ d) (hd2 : d ≤ 1 / 4)
    (hQ0 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index)
    (H : AddSubgroup Q) (hσH : σ ∈ H) (hνH : ν ∉ H)
    {N : ℕ} [NeZero N] (hn : H.index = N) (e : (Q ⧸ H) ≃+ ZMod N) (c : ℕ)
    (hnc : (N = 24 ∧ c = 12) ∨ (N = 25 ∧ c = 5) ∨ (N = 27 ∧ c = 3) ∨ (N = 27 ∧ c = 9))
    (he : e (ν : Q ⧸ H) = c) :
    (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := by
  by_contra hc
  push Not at hc
  have hn3 : N = 24 ∨ N = 25 ∨ N = 27 := by omega
  have C := W.clock
  have ha := C.ha
  have hz := W.zero
  have hd := W.d_pos
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℕ, (k = 4 ∨ k = 5) ∧ 1 / ((k : ℝ) + 1) ≤ d ∧ d ≤ 1 / (k : ℝ) := by
    rcases le_total (1 / 5 : ℝ) d with h | h
    · exact ⟨4, Or.inl rfl, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨5, Or.inr rfl, by norm_num; linarith, by norm_num; linarith⟩
  have hk0 : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hkd : (k : ℝ) * d ≤ 1 := by
    rw [le_div_iff₀ hk0] at hk2; linarith
  have hkh : (k : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; exact hkd
  have hkh1 : 1 / d ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hd]; rw [div_le_iff₀ (by positivity)] at hk1; linarith
  obtain ⟨g1, g2⟩ := W.budget_lower (by omega) hk1 hk2
  obtain ⟨b2, b6⟩ := budget_rows hk hkh hkh1 g1 g2
  have b3 : (k : ℝ) + 1 - 1 / d ≤ ((k : ℝ) + 1) * (b / d) := by
    have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] at this
    exact this
  have b4 : 1 / d ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * (b / d) := by
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2))
    rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≠ 0)] at this
    exact this
  have hB0 : 0 ≤ b / d := div_nonneg W.b0 hd.le
  have hn0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have b5 : 1 ≤ (N : ℝ) * (b / d) := by
    have gi := W.div H hνH
    rw [hn, div_le_iff₀ hn0] at gi
    rw [show (N : ℝ) * (b / d) = b * N / d by ring, le_div_iff₀ hd]
    linarith
  have HY := hyp_rows (e := e) C hz hσH (by rcases hk with rfl | rfl <;> norm_num) hkh hkh1 hB0 b2 b3 b4 b5 b6
  rw [he] at HY
  have hZ3 : 3 ≤ (halfZ Ω a d H e).card := by rw [halfZ_card]; omega
  have hgen : ∀ g : ℕ, 1 < g → g ∣ N → ∃ i ∈ actZ Ω d H e, ¬ g ∣ i.val :=
    fun g hg1 hg => W.gen_act H e g hg1 hg
  have hcard : 2 * N / (k + 3) ≤ (actZ Ω d H e).card := by
    have hpr := prefix_rank_F C.adm ha C.root C.least hd le_rfl (by linarith) hσH hνH 24
      (by norm_num) (fun K hσK hνK hKI y hy => by have := hQ0 K hσK hνK y hy; omega)
    have hS := W.ex
    have hm : max 0 (1 - 2 * a / d) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ 2 * a / d := by positivity
      linarith)
    have hBk : 1 / ((k : ℝ) + 3) ≤ b / d := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hFd : b / d < prefixMass Ω d / d := div_lt_div_of_pos_right hS hd
    have hcl : ((cls Ω d H).card : ℝ) ≤ (actZ Ω d H e).card := by
      exact_mod_cast cls_card_le_actZ e
    rw [hn] at hpr
    apply card_of_real hn3 hk
    have h5 : 2 / ((k : ℝ) + 3) - 1 / 24 < ((cls Ω d H).card : ℝ) / N := by
      have : 2 * prefixMass Ω d / d = 2 * (prefixMass Ω d / d) := by ring
      have h6 : max 0 (1 - 2 * a / d) / 24 ≤ 1 / 24 := by linarith
      have h7 : 2 / ((k : ℝ) + 3) = 2 * (1 / ((k : ℝ) + 3)) := by ring
      linarith
    rw [lt_div_iff₀ hn0] at h5
    nlinarith
  have havoid : ∀ z ∈ halfZ Ω a d H e, ∀ z' ∈ halfZ Ω a d H e, ∀ l : List (ZMod N),
      l.length + 2 = k → (∀ b ∈ l, b ∈ actZ Ω d H e) → z + z' + l.sum ≠ (c : ZMod N) := by
    have := avoidZ (e := e) C hσH hkd
    rwa [he] at this
  have hfin := w8_finite c hnc k hk _ _ (zero_mem_actZ C) (halfZ_sub C) hZ3 hgen hcard havoid HY
  rw [sum_fZ C, hn] at hfin
  rw [mul_div_assoc] at hfin
  have := le_of_mul_le_mul_left hfin hn0
  rw [div_le_div_iff_of_pos_right hd] at this
  linarith [W.ex]

/-- **8.57 (`lem:cj-threequot`), ordinary** -/
theorem threequot (W : WindowInput Ω ν σ a d b n) (hd1 : 1 / 6 ≤ d) (hd2 : d ≤ 1 / 4)
    (hQ0 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index)
    (H : AddSubgroup Q) (hσH : σ ∈ H) (hνH : ν ∉ H) (hn : H.index = 24 ∨ H.index = 25 ∨ H.index = 27) :
    (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, H.index = N := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by rw [← hN]; exact AddSubgroup.index_ne_zero_of_finite⟩
  obtain ⟨_, ⟨e0⟩⟩ := quot_coord H
  let e1 : (Q ⧸ H) ≃+ ZMod N := e0.trans (ZMod.ringEquivCongr hN).toAddEquiv
  rw [hN] at hn
  have h0 : e1 (ν : Q ⧸ H) ≠ 0 := by
    intro h
    rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
    exact hνH h
  have hn4 : 4 ≤ n := by
    by_contra h
    have h3 : n = 3 := by have := W.n3; omega
    have := W.nd'
    rw [h3] at this
    push_cast at this
    linarith
  obtain ⟨e, c, hnc, he⟩ := normalize hn e1 _ h0
    (fun h => W.dvd_lt H e1 3 h (by omega))
    (fun h => W.dvd_lt H e1 4 h (by omega))
    (fun h => W.dvd_lt H e1 5 h (by omega))
  exact W.threequot_core hd1 hd2 hQ0 H hσH hνH hN e c hnc he

end WindowInput
end Shortcut.WIN
end
end

-- Shortcut.WIN.Third
section
/-! # P9 (part): ordinary 8.65 (`prop:cj-third-large`), `73/252 < d < 1/3`

The ordinary window input is turned into W8T's class-level hypotheses `Model.TH` (the `Q = 24` branch:
`IdxHyp _ 23 11 3`, no half-full avoiding index `< 24`) and closed by `Model.TH.false`.
Ordinary replacements of the model inputs of `RC.toTH`:
* `model_target_even` → `WindowInput.even` (radical target, cyclic group);
* `idx_allowed`, `primeidx` → `allowed_of_ppow`, `WindowInput.not_prime` (avoiding indices have a factor `p^e`,
  `e ≥ 2`, `p^e ≥ 5`);
* `hQ0_big` → `WindowInput.hQ0_24`: a minimal half-full avoiding index `< 24` is one of `8, 9, 16, 18`
  (prime-power factor), excluded by the ordinary 8.62 `WindowInput.smallidx`;
* `third_long_model` → class-level `Low.third_long` with the window budget;
* `hfam_of_unpaid` → `WindowInput.fam`. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
  Shortcut.W8T.Model
namespace Shortcut.WIN

theorem sq_part {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) :
    (p = 2 ∧ 8 ∣ p ^ e) ∨ (2 < p ∧ p * p ∣ p ^ e) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · left
    refine ⟨rfl, ?_⟩
    have : 3 ≤ e := by
      by_contra h
      interval_cases e <;> norm_num at h5
    exact (show 8 = 2 ^ 3 by norm_num) ▸ pow_dvd_pow 2 this
  · right
    refine ⟨by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega, ?_⟩
    rw [← pow_two]; exact pow_dvd_pow p he

theorem not_dvd_420 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) {I : ℕ} (hpI : p ^ e ∣ I)
    (h : I ∣ 420) : False := by
  rcases sq_part hp he h5 with ⟨rfl, h8⟩ | ⟨h2, hpp⟩
  · have := (h8.trans hpI).trans h; norm_num at this
  · have h' := (hpp.trans hpI).trans h
    have hle : p * p ≤ 420 := Nat.le_of_dvd (by norm_num) h'
    have : p ≤ 20 := by nlinarith
    interval_cases p <;> revert hp h2 h' <;> norm_num

/-- an index with a prime-power factor `p^e ≥ 5`, `e ≥ 2`, and `I ≥ h'+2` is allowed (any `L`) -/
theorem allowed_of_ppow {p e I L h' : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) (hpI : p ^ e ∣ I)
    (hI : 0 < I) (hh : h' + 2 ≤ I) : allowedI I L h' = true := by
  have h8 : 8 ≤ I := (ppow_ge8 hp he h5).trans (Nat.le_of_dvd hI hpI)
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  refine ⟨⟨⟨max_le (by omega) (by omega), fun h => not_dvd_420 hp he h5 hpI
      ((Nat.dvd_of_mod_eq_zero h).trans (by norm_num))⟩,
    Or.inr fun h => not_dvd_420 hp he h5 hpI (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩
  refine ⟨p, (mem_primes (by omega)).2 ⟨hp, (dvd_pow_self p (by omega)).trans hpI⟩, ?_⟩
  rcases sq_part hp he h5 with ⟨-, h8⟩ | ⟨h2, hpp⟩
  · exact Or.inr (Nat.mod_eq_zero_of_dvd (h8.trans hpI))
  · exact Or.inl (Or.inr ⟨h2, Nat.mod_eq_zero_of_dvd (hpp.trans hpI)⟩)

/-- the prime-power-divisible indices below `24` -/
theorem small_ppow {p e I : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) (hpI : p ^ e ∣ I) (hI : 0 < I)
    (h24 : I < 24) : I = 8 ∨ I = 9 ∨ I = 16 ∨ I = 18 := by
  have hle : p ^ e ≤ I := Nat.le_of_dvd hI hpI
  rcases sq_part hp he h5 with ⟨rfl, h8⟩ | ⟨h2, hpp⟩
  · have := h8.trans hpI; omega
  · have h' := hpp.trans hpI
    have : p * p ≤ I := Nat.le_of_dvd hI h'
    have : p ≤ 4 := by nlinarith
    interval_cases p
    · have h9 : 9 ∣ I := h'; omega
    · norm_num at hp

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- a radical target in a finite cyclic group is a double -/
theorem even (W : WindowInput Ω ν σ a d b n) : ∃ μ : Q, ν = μ + μ := by
  by_cases h2 : 2 ∣ Fintype.card Q
  · obtain ⟨x, hx⟩ := W.rad 2 Nat.prime_two h2
    exact ⟨x, by rw [← hx, two_nsmul]⟩
  · refine ⟨((Fintype.card Q + 1) / 2) • ν, ?_⟩
    rw [← two_nsmul, ← mul_nsmul', show 2 * ((Fintype.card Q + 1) / 2) = Fintype.card Q + 1 by omega,
      add_nsmul, card_nsmul_eq_zero, zero_add, one_nsmul]

/-- no half-full avoiding subgroup `∋ σ` of index `< 24` (`n ≤ 6`) -/
theorem hQ0_24 (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) (K : AddSubgroup Q) (hσK : σ ∈ K)
    (hνK : ν ∉ K) (h24 : K.index < 24) (k : Q ⧸ K) (hk : HalfFull Ω a d K k) : False := by
  let P : ℕ → Prop := fun m => ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m
  have hP : ∃ m, P m := ⟨_, K, hσK, hνK, ⟨k, hk⟩, rfl⟩
  obtain ⟨H, h1, h2, ⟨y, hy⟩, h4⟩ := Nat.find_spec hP
  have hle : H.index ≤ K.index := h4 ▸ Nat.find_min' hP ⟨K, hσK, hνK, ⟨k, hk⟩, rfl⟩
  have hmin : ∀ K' : AddSubgroup Q, σ ∈ K' → ν ∉ K' → K'.index < H.index → ∀ k', ¬ HalfFull Ω a d K' k' := by
    intro K' k1 k2 hlt k' hk'
    have := Nat.find_min' hP ⟨K', k1, k2, ⟨k', hk'⟩, rfl⟩
    omega
  obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H h2
  have := W.n3
  have hI := small_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
  have hs := W.smallidx hn6 H h1 h2 y hy hmin
  omega

/-- **8.65 (`prop:cj-third-large`), ordinary**: no window input with `73/252 < d < 1/3`. -/
theorem third_false (W : WindowInput Ω ν σ a d b n) (hd1 : 73 / 252 < d) (hd2 : d < 1 / 3) : False := by
  have hd := W.d_pos
  have C := W.clock
  have ha := C.ha
  have hn3 : n = 3 := by
    have h1 := W.nd
    have h4 : (n : ℝ) < 4 := by nlinarith
    have : n < 4 := by exact_mod_cast h4
    have := W.n3
    omega
  obtain ⟨μ, hμ⟩ := W.even
  have hidx7 : ∀ J : AddSubgroup Q, σ ∈ J → ν ∉ J → 7 ≤ J.index :=
    fun J _ hJ => le_trans (by norm_num) (W.idx8 J hJ)
  have hb1 : 3 / 56 ≤ b := by
    have := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right (by linarith)] at this
    linarith [W.env]
  have hb2 : d - 1 / 4 ≤ b := (env_gap3 (by linarith) hd2.le).trans W.env
  have hlong := third_long C.adm ha C.root C.least hμ hidx7 C.had (by linarith) hd2 hb1 hb2 W.ex
  obtain ⟨hU, hrelax⟩ := third_norm hd ha ((env_third (by linarith) hd2.le).trans W.env) hb2
  have hX : IdxHyp Ω a d σ ν 23 11 3 :=
    { idx := fun H _ hνH => by
        obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H hνH
        have := W.idx H hνH
        exact allowed_of_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
      half := fun H hσH hνH hc y hy => by
        rcases hc with h | h
        · exact W.hQ0_24 (by omega) H hσH hνH (by omega) y hy
        · exact W.not_prime H hνH (isPrimeI_prime h)
      exc := fun H _ _ h => by simp [exception] at h }
  have T : TH Ω a d σ ν μ (b / (a * (12 / 67))) :=
    { adm := C.adm, ha := ha, hσ := C.root, least := C.least, hμ := hμ
      had := by linarith
      hd3 := by linarith
      hX := hX
      hmin := fun K hσK hνK hlt k hk => W.hQ0_24 (by omega) K hσK hνK hlt k hk
      hfam := W.fam
      hU := hU
      relax := hrelax
      big := by
        have e : 12 / 67 * (b / (a * (12 / 67))) = b / a := by field_simp
        rw [e]
        exact div_lt_div_of_pos_right W.ex ha }
  exact T.false

end WindowInput
end Shortcut.WIN
end
end

-- Shortcut.WIN.RowsOrd
section
/-! # P8 (part): ordinary 8.58 (`prop:cj-unirec`), the five parameter groups

For ordinary input only the rows of W8LOW's `rowsR` without an `ℓ`-condition are used (`x.2.2.2 = 0`); they are
exactly the five groups of E361_Window §4:
`[252/73,7/2]`, `[7/2,4]` (`Q_0 = 22`), `[4,5]` (`H = 30/7, L = 17, Q_0 = 24`), `[5,6]` (`Q_0 = 24`),
`[r,r+1], r = 6,7` (`Q_0 = 25`).  The budget inputs are envelope bounds only (`row_norm_ord`, a copy of the
ℓ-free cases of W8LOW `Low.row_norm` with the window budget `b` in place of the model bound); "relabelling below
`H`" is W8LOW's class-level `Low.normalise` (`U = u(1-h/(r+1))/B`).  The class-level recursion
`Low.unirec_model` with its finite certificates is reused unchanged. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
namespace Shortcut.WIN

/-- the ℓ-free cases of `Low.row_norm` for any budget `b ≥ envelope` that is exceeded -/
theorem row_norm_ord {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) (hfree : x.2.2.2 = 0)
    {d b F : ℝ} (hd : 0 < d) (hd1 : (x.2.1.1 : ℝ) ≤ d) (hd2 : d ≤ (x.2.1.2 : ℝ)) (hE : envelope d ≤ b)
    (hu : b < F) : NormHyp d F (x.1.2.1 : ℝ) (x.1.2.2.1 : ℝ) := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold NormHyp
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd1 hd2 hfree ⊢ <;> push_cast at hd1 hd2 ⊢ <;> (try norm_num at hfree)
  · have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right (by linarith)] at h7
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_left hd2] at h7
    have hb := env_ge_band 3 (d := d) (by norm_num; linarith)
    norm_num at hb
    left
    refine ⟨le_inv_of hd (by linarith), ?_⟩
    rcases le_total d (79 / 280) with h | h <;> linarith
  · have hb := env_ge_band 4 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 4) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(30 / 7 : ℝ)⌋₊ = 4 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (30 / 7)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 5 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 5) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(42 / 8 : ℝ)⌋₊ = 5 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (42 / 8)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 6 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 6) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(56 / 9 : ℝ)⌋₊ = 6 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (56 / 9)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 7 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 7) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(72 / 10 : ℝ)⌋₊ = 7 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (72 / 10)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩

/-- `⌊H⌋ ≤ h` on the range of each row (copy of `Low.row_floor` for a plain `d`) -/
theorem row_floor_ord {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) {d : ℝ} (hd : 0 < d)
    (hd2 : d ≤ (x.2.1.2 : ℝ)) : (⌊((x.1.2.1 : ℚ) : ℝ)⌋₊ : ℝ) ≤ 1 / d := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd2 ⊢ <;> push_cast at hd2 ⊢
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 5) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 6) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 7) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- `IdxHyp` for a window input: `idx` from the prime-power factor, `half` from the row's `Q_0` hypothesis -/
theorem idxHyp (W : WindowInput Ω ν σ a d b n) {M L h' : ℕ} (hh : h' ≤ n)
    (hM : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ y, ¬ HalfFull Ω a d K y)
    (hE : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception M H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2) :
    IdxHyp Ω a d σ ν M L h' where
  idx H _ hνH := by
    obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H hνH
    have := W.idx H hνH
    have := W.n3
    exact allowed_of_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
  half H hσH hνH hc y hy := by
    rcases hc with h | h
    · exact hM H hσH hνH h y hy
    · exact W.not_prime H hνH (isPrimeI_prime h)
  exc := hE

/-- **8.58, one ℓ-free row, ordinary**: an `IdxHyp` for the row contradicts the window input -/
theorem row (W : WindowInput Ω ν σ a d b n) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hfree : x.2.2.2 = 0) (hd1 : (x.2.1.1 : ℝ) ≤ d) (hd2 : d ≤ (x.2.1.2 : ℝ))
    (hX : IdxHyp Ω a d σ ν x.1.1 x.1.2.2.2 (floorN x.1.2.1)) : False := by
  have C := W.clock
  have ha := C.ha
  have hd := W.d_pos
  have hr := rowsR_mem hx
  obtain ⟨Cf, hC⟩ := rows_coef hr
  obtain ⟨μ, hμ⟩ := W.even
  have hd3 : 3 * d ≤ 1 + 2 * a := by
    have : d ≤ 73 / 252 := by
      refine hd2.trans ?_
      simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    linarith
  have hM : 1 ≤ x.1.1 := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hN := row_norm_ord hx hfree hd hd1 hd2 W.env W.ex
  have hB : (0 : ℝ) < (x.1.2.2.1 : ℝ) := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨U, hU, hrelax, hmass⟩ := normalise hd ha hB hN
  have hsum := unirec_model hr hC C.adm ha C.root C.least hμ C.had hd3 hM hX W.fam
    (row_floor_ord hx hd hd2) hU hrelax
  rw [sum_wq_eq C.adm ha C.least hd.le hU] at hsum
  linarith

end WindowInput
end Shortcut.WIN
end
end

-- Shortcut.WIN.Merge
section
/-! # P9: the window merge (E361_Window §4) — `Radical` from the ordinary 8.56

For an ordinary window input with `n = ⌊1/d⌋`:
* `n = 3`: `73/252 < d < 1/3` by 8.65 (`third_false`); `1/4 < d ≤ 73/252` by the two `Q_0 = 22` rows of 8.58;
* `n = 4, 5`: the `Q_0 = 24` rows of 8.58, with 8.57 (`threequot`) at the exceptional indices `24, 25, 27`;
* `n = 6, 7`: the `Q_0 = 25` rows of 8.58 when the minimal half-full avoiding index is `≥ 25`; otherwise 8.56(ii);
* `n ≥ 8`: 8.56(i).
The two parts of 8.56 for ordinary input are stated as `LowCutI` / `LowCutII` (W8LOW's `lowcut_i_core` /
`lowcut_ii_core` with ordinary hypotheses); with the endpoint `ThirdEndpoint` (`d = 1/3`, discharged at the root by W8UP) they are the only inputs of
`radical_of_lowcut`; the window chain itself imports nothing from W8UP. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
namespace Shortcut.WIN

/-- 8.56(i), ordinary: no window input with `n ≥ 8`. -/
def LowCutI : Prop :=
  ∀ (Q : Type) [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q] (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ),
    WindowInput Ω ν σ a d b n → 8 ≤ n → False

/-- 8.56(ii), ordinary: for `n = 6, 7` the minimal half-full avoiding index is not `≤ 24`. -/
def LowCutII : Prop :=
  ∀ (Q : Type) [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q] (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ),
    WindowInput Ω ν σ a d b n → 6 ≤ n → n ≤ 7 →
    ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → (∃ y, HalfFull Ω a d H y) →
      (∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k, ¬ HalfFull Ω a d K k) →
      H.index ≤ 24 → False

variable {Q : Type} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

theorem d_gt (W : WindowInput Ω ν σ a d b n) : 1 / ((n : ℝ) + 1) < d := by
  rw [div_lt_iff₀ (by positivity)]; linarith [W.nd']

theorem d_le (W : WindowInput Ω ν σ a d b n) : d ≤ 1 / (n : ℝ) := by
  have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := W.n3; omega)
  rw [le_div_iff₀ this]; linarith [W.nd]

theorem hQ24 (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) :
    ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index := by
  intro K h1 h2 y hy
  by_contra h
  exact W.hQ0_24 hn6 K h1 h2 (by omega) y hy

/-- `1/8 < d < 1/3` with `n ≤ 5`: 8.65 and the rows of 8.58 -/
theorem mid_false (W : WindowInput Ω ν σ a d b n) (hd3 : d < 1 / 3) (hn5 : n ≤ 5) : False := by
  have h1 := W.d_gt
  have h2 := W.d_le
  have hn3 := W.n3
  have hlt : ∀ M : ℕ, M ≤ 24 → ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ y,
      ¬ HalfFull Ω a d K y :=
    fun M hM K k1 k2 hK y hy => W.hQ0_24 (by omega) K k1 k2 (by omega) y hy
  have hE22 : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 22 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := fun H _ _ h => by simp [exception] at h
  have hE24 : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 24 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 → True := fun _ _ _ _ _ => trivial
  clear hE24
  interval_cases n
  · -- `n = 3`
    push_cast at h1 h2
    rcases lt_or_ge (73 / 252 : ℝ) d with h | h
    · exact W.third_false h hd3
    rcases le_total d (2 / 7) with h' | h'
    · exact W.row (x := ((22, 7/2, 14/79, 11), (1/4, 2/7), (8, 0))) (by simp [rowsR]) rfl
        (by norm_num; linarith) (by norm_num; linarith)
        (W.idxHyp (by show floorN (7/2) ≤ 3; rw [floorN_eq (n := 3) (by norm_num) (by norm_num)])
          (hlt 22 (by norm_num)) hE22)
    · exact W.row (x := ((22, 252/73, 27/146, 11), (2/7, 73/252), (8, 0))) (by simp [rowsR]) rfl
        (by norm_num; linarith) (by norm_num; linarith)
        (W.idxHyp (by show floorN (252/73) ≤ 3; rw [floorN_eq (n := 3) (by norm_num) (by norm_num)])
          (hlt 22 (by norm_num)) hE22)
  · -- `n = 4`
    push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((24, 30/7, 1/7, 17), (1/5, 1/4), (17, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (30/7) ≤ 4; rw [floorN_eq (n := 4) (by norm_num) (by norm_num)])
        (hlt 24 le_rfl) fun H hσ hν h => by
          simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          exact W.threequot (by linarith) h2 (W.hQ24 (by norm_num)) H hσ hν (by omega))
  · -- `n = 5`
    push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((24, 42/8, 1/8, 11), (1/6, 1/5), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (42/8) ≤ 5; rw [floorN_eq (n := 5) (by norm_num) (by norm_num)])
        (hlt 24 le_rfl) fun H hσ hν h => by
          simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          exact W.threequot h1.le (by linarith) (W.hQ24 (by norm_num)) H hσ hν (by omega))

/-- `1/8 < d ≤ 1/6` (`n = 6, 7`) when the minimal half-full avoiding index is `≥ 25`: the last rows of 8.58 -/
theorem low_rows_false (W : WindowInput Ω ν σ a d b n) (hn6 : 6 ≤ n) (hn7 : n ≤ 7)
    (hQ25 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 25 ≤ K.index) : False := by
  have h1 := W.d_gt
  have h2 := W.d_le
  have hM : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < 25 → ∀ y, ¬ HalfFull Ω a d K y :=
    fun K k1 k2 hK y hy => by have := hQ25 K k1 k2 y hy; omega
  have hE : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 25 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := fun H _ _ h => by simp [exception] at h
  interval_cases n
  · push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((25, 56/9, 1/9, 11), (1/7, 1/6), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (56/9) ≤ 6; rw [floorN_eq (n := 6) (by norm_num) (by norm_num)]) hM hE)
  · push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((25, 72/10, 1/10, 11), (1/8, 1/7), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (72/10) ≤ 7; rw [floorN_eq (n := 7) (by norm_num) (by norm_num)]) hM hE)

/-- **the ordinary window proposition**, conditional on the ordinary 8.56 -/
theorem false_of_lowcut (hI : LowCutI) (hII : LowCutII) (W : WindowInput Ω ν σ a d b n)
    (hd3 : d < 1 / 3) : False := by
  rcases le_or_gt n 5 with h5 | h5
  · exact W.mid_false hd3 h5
  rcases le_or_gt n 7 with h7 | h7
  · refine W.low_rows_false (by omega) h7 ?_
    intro K hσK hνK y hy
    by_contra hlt
    push Not at hlt
    let P : ℕ → Prop := fun m => ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m
    have hP : ∃ m, P m := ⟨_, K, hσK, hνK, ⟨y, hy⟩, rfl⟩
    obtain ⟨H, k1, k2, k3, k4⟩ := Nat.find_spec hP
    have hle : H.index ≤ K.index := k4 ▸ Nat.find_min' hP ⟨K, hσK, hνK, ⟨y, hy⟩, rfl⟩
    refine hII Q Ω ν σ a d b n W (by omega) h7 H k1 k2 k3 ?_ (by omega)
    intro K' h1 h2 hK' k' hk'
    have := Nat.find_min' hP ⟨K', h1, h2, ⟨k', hk'⟩, rfl⟩
    omega
  · exact hI Q Ω ν σ a d b n W (by omega)

end WindowInput

/-- **`Radical` from the ordinary 8.56** (E361_Window §1, §4; the only open inputs are `LowCutI`, `LowCutII`). -/
theorem radical_of_lowcut (hthird : ThirdEndpoint) (hI : LowCutI) (hII : LowCutII) : Summit.Radical :=
  Prep.radical_of_trunc (radicalTrunc_of_window hthird fun _ _ _ _ _ _ _ _ _ hd W =>
    W.false_of_lowcut hI hII hd)

end Shortcut.WIN
end
end
