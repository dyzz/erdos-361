module
public import Shortcut.W8LOW.Low.Lift

@[expose] public section


/-! # W8LOW: lem:cj-primeidx (prime index)

A subgroup `H ≤ ℤ/q × ℤ/ℓ` with `σ = (ρ,0) ∈ H`, `ν = (η,-1) ∉ H` and prime index `p` is not half-full, provided
`top(X) > 0`, `d ≤ 1/3` and every prime dividing `q` divides `η`.

Proof organisation (equivalent to the paper's `p ≠ ℓ` / `p = ℓ` split): if `p ∣ q` then `p ≠ ℓ`, so `(0,1) ∈ H`
and `(η,0) = p·(η/p,0) ∈ H`, whence `ν ∈ H`; if `p ∤ q` then `ℤ/q × 0 ≤ H`, so the classes are unions of
layers, each class strip is dominated by the zero-class strip (nesting), and the zero class has strip density at most
`a/(2I)` by `classstrips_ii` against a top-layer point. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open CoreJia Erdos361.Final Erdos361.W0Contract

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- Bezout: `m•x, n•x ∈ H` with `gcd(m,n)=1` gives `x ∈ H` -/
theorem mem_of_coprime {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {x : G} {m n : ℕ}
    (hmn : Nat.Coprime m n) (hm : m • x ∈ H) (hn : n • x ∈ H) : x ∈ H := by
  have h := Nat.gcd_eq_gcd_ab m n
  rw [hmn] at h
  have : x = (Nat.gcdA m n) • (m • x) + (Nat.gcdB m n) • (n • x) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
    rw [mul_comm (Nat.gcdA m n), mul_comm (Nat.gcdB m n), ← h]
    simp
  rw [this]
  exact H.add_mem (H.zsmul_mem hm _) (H.zsmul_mem hn _)

/-- a point of the top layer from `top(X) > 0` -/
theorem top_point (X : Model q ℓ) (htop : 0 < X.topMass) :
    ∃ g, ∃ e ∈ X.layers (ℓ - 1) g, e ≤ X.d := by
  unfold Model.topMass prefixMass intervalMass at htop
  by_contra hno
  push Not at hno
  have : ∀ g, X.layers (ℓ - 1) g ∩ Icc 0 X.d = ∅ := fun g => by
    ext e; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro he _ hle; exact absurd hle (not_le.2 (hno g e he))
  simp [this] at htop

/-- **lem:cj-primeidx** -/
theorem primeidx (X : Model q ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (htop : 0 < X.topMass) (hd3 : X.d ≤ 1 / 3)
    (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσH : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hνH : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (hp : H.index.Prime) (y : _ ⧸ H) :
    ¬ HalfFull (lift X) a X.d H y := by
  classical
  set p := H.index with hpdef
  have hadm := lift_admissible X
  have hroot : a ∈ lift X (ρ, 0) := by show a ∈ X.layers (0 : ZMod ℓ).val ρ; rw [ZMod.val_zero]; exact hρ
  have hpx : ∀ x, p • x ∈ H := fun x => H.nsmul_index_mem x
  by_cases hpq : p ∣ q
  · -- `ν ∈ H`
    exfalso
    have hpl : Nat.Coprime p ℓ := by
      rw [Nat.coprime_primes hp X.prime]
      intro h
      rw [h] at hpq hp
      have h' : Nat.Coprime ℓ ℓ := Nat.Coprime.coprime_dvd_left hpq X.coprime
      exact hp.one_lt.ne' ((Nat.coprime_self _).1 h')
    have h01 : ((0, 1) : ZMod q × ZMod ℓ) ∈ H := by
      refine mem_of_coprime hpl (hpx _) ?_
      have : ℓ • ((0, 1) : ZMod q × ZMod ℓ) = 0 := by ext <;> simp
      rw [this]; exact H.zero_mem
    obtain ⟨c, hc⟩ := hdiv p hp hpq
    have hη0 : ((X.eta, 0) : ZMod q × ZMod ℓ) ∈ H := by
      have : ((X.eta, 0) : ZMod q × ZMod ℓ) = p • ((c : ZMod q), 0) := by
        ext
        · change X.eta = p • (c : ZMod q)
          rw [nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
        · simp
      rw [this]; exact hpx _
    apply hνH
    have : ((X.eta, -1) : ZMod q × ZMod ℓ) = (X.eta, 0) - (0, 1) := by ext <;> simp
    rw [this]; exact H.sub_mem hη0 h01
  · -- `ℤ/q × 0 ≤ H`
    have hpq' : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).2 hpq
    have hbot : ∀ g : ZMod q, ((g, 0) : ZMod q × ZMod ℓ) ∈ H := fun g => by
      refine mem_of_coprime hpq' (hpx _) ?_
      have : q • ((g, 0) : ZMod q × ZMod ℓ) = 0 := by ext <;> simp
      rw [this]; exact H.zero_mem
    -- zero class strip
    obtain ⟨g, e, he, hed⟩ := top_point X htop
    have he' : e ∈ lift X (g, -1) := by show e ∈ X.layers (-1 : ZMod ℓ).val g; rw [val_neg_one' X]; exact he
    have he0 : 0 ≤ e := X.valid.nonnegative _ le_rfl _ _ he
    have hzero : ∀ v, v ≤ X.d → 2 * str (lift X) a H 0 v ≤ a / H.index := by
      intro v hv
      have hy : (((X.eta, -1) - (g, -1) : ZMod q × ZMod ℓ) : _ ⧸ H) = 0 + 0 := by
        rw [add_zero, QuotientAddGroup.eq_zero_iff]
        have : ((X.eta, -1) - (g, -1) : ZMod q × ZMod ℓ) = (X.eta - g, 0) := by ext <;> simp
        rw [this]; exact hbot _
      have := classstrips_ii hadm ha hroot hσH 0 0 he' hy (t := v) (u := v) (by linarith)
      linarith
    -- domination of every class by the zero class
    have hdom : ∀ v, str (lift X) a H y v ≤ str (lift X) a H 0 v := by
      intro v
      unfold str
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hinj : Set.InjOn (fun x : ZMod q × ZMod ℓ => (x.1, (0 : ZMod ℓ))) (lab H y) := by
        intro x hx x' hx' hxx
        simp only [Finset.mem_coe, mem_lab] at hx hx'
        have h1 : x.1 = x'.1 := by simpa using congrArg Prod.fst hxx
        have hm : -x + x' ∈ H := QuotientAddGroup.eq.1 (hx.trans hx'.symm)
        by_contra hne
        have h2 : x'.2 - x.2 ≠ 0 := fun h => hne (Prod.ext h1 (sub_eq_zero.1 h).symm)
        have hk : ((0, x'.2 - x.2) : ZMod q × ZMod ℓ) ∈ H := by
          have : ((0, x'.2 - x.2) : ZMod q × ZMod ℓ) = -x + x' := by
            ext
            · simp [h1]
            · simp; abel
          rw [this]; exact hm
        have : Fact ℓ.Prime := ⟨X.prime⟩
        have h01 : ((0, 1) : ZMod q × ZMod ℓ) ∈ H := by
          have : ((0, 1) : ZMod q × ZMod ℓ) = ((x'.2 - x.2)⁻¹).val • ((0, x'.2 - x.2) : ZMod q × ZMod ℓ) := by
            ext
            · simp
            · change (1 : ZMod ℓ) = ((x'.2 - x.2)⁻¹).val • (x'.2 - x.2)
              rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ h2]
          rw [this]; exact H.nsmul_mem hk _
        apply hνH
        have : ((X.eta, -1) : ZMod q × ZMod ℓ) = (X.eta, 0) - (0, 1) := by ext <;> simp
        rw [this]; exact H.sub_mem (hbot _) h01
      have himg : (lab H y).image (fun x : ZMod q × ZMod ℓ => (x.1, (0 : ZMod ℓ))) ⊆ lab H 0 := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hz
        rw [mem_lab, QuotientAddGroup.eq_zero_iff]; exact hbot _
      calc ∑ x ∈ lab H y, (volume (win (lift X) a v x)).toReal
          ≤ ∑ x ∈ lab H y, (volume (win (lift X) a v (x.1, 0))).toReal := by
            apply Finset.sum_le_sum
            intro x _
            apply ENNReal.toReal_mono
              (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_Ioc_lt_top))
            · apply measure_mono
              apply inter_subset_inter_left
              show X.layers x.2.val x.1 ⊆ X.layers (0 : ZMod ℓ).val x.1
              rw [ZMod.val_zero]; exact lift_sub_bottom X x
        _ = ∑ z ∈ (lab H y).image (fun x : ZMod q × ZMod ℓ => (x.1, (0 : ZMod ℓ))),
              (volume (win (lift X) a v z)).toReal := (Finset.sum_image (f := fun z => (volume (win (lift X) a v z)).toReal) hinj).symm
        _ ≤ ∑ z ∈ lab H 0, (volume (win (lift X) a v z)).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => ENNReal.toReal_nonneg)
    rintro ⟨v, hv0, hvd, hlt⟩
    have h1 := hdom v
    have h2 := hzero v hvd
    have hI : (0 : ℝ) < H.index := by exact_mod_cast hp.pos
    rw [div_lt_iff₀ (by positivity)] at hlt
    have : a / H.index * H.index = a := div_mul_cancel₀ a hI.ne'
    nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.primeidx
