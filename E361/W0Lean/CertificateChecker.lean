module
public import W0Lean.CertificateProfile

@[expose] public section


/-!
# Reflection checker for W0 profile certificates (generic, proved once)

A certificate is a list of pairs `(λ, s)`: `λ : ℚ` (≥ 0, checked) and `s : Spec` naming one
field of `Profile a G` instantiated at affine points (affine functions of `a`).

An affine function `f` of `a` is stored by its scaled values at the two endpoints of the
parameter interval: `p = (u, v) : ℤ × ℤ` means `f lo = u / M`, `f hi = v / M`, i.e.
`f a = (u * (hi - a) + v * (a - lo)) / (M * (hi - lo))`.  Then `f ≤ g` on `[lo,hi]` is just
`u_f ≤ u_g ∧ v_f ≤ v_g`, and all point operations are integer additions.

`check C x0 y0 cert : Bool` is evaluated by the kernel (`decide +kernel`, no `native_decide`);
`check_sound` turns `check … = true` into `G (x0 a) ≤ y0` for every profile `G` with
parameter `a ∈ [lo, hi]`.  The hot paths (merge sort of the linear form) are written with raw
recursors so that kernel reduction is cheap; nothing uses well-founded recursion.
-/

noncomputable section
namespace Erdos361.W0Reflect
open Erdos361.W0CertificateProfile

/-- per-certificate context: interval `[lo,hi]`, scale `M`, the scaled endpoint
values `aU = lo*M`, `aV = hi*M` of the function `a ↦ a` (all checked by `Ctx.ok`), and the
extra hypotheses between constants `G (k₁/M) < G (k₂/M)` / `G (k₁/M) = G (k₂/M)`. -/
structure Ctx where
  lo : ℚ
  hi : ℚ
  M : ℕ
  aU : Int
  aV : Int
  /-- extra hypotheses `G x < G y` (`true`) or `G x = G y` (`false`) of the certificate -/
  hyps : List (Int × Int × Bool) := []

def Ctx.ok (C : Ctx) : Bool :=
  decide (C.lo < C.hi) && Nat.blt 0 C.M && Nat.beq (C.M % 2) 0 &&
  decide ((C.aU : ℚ) = C.lo * C.M) && decide ((C.aV : ℚ) = C.hi * C.M)

structure Ctx.OK (C : Ctx) : Prop where
  lt : C.lo < C.hi
  M_pos : 0 < C.M
  M_even : C.M % 2 = 0
  hU : (C.aU : ℚ) = C.lo * C.M
  hV : (C.aV : ℚ) = C.hi * C.M

theorem Ctx.ok_sound {C : Ctx} (h : C.ok = true) : C.OK := by
  simp only [Ctx.ok, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## affine points -/

abbrev Aff := Int × Int

noncomputable def Aff.eval (C : Ctx) (a : ℝ) (p : Aff) : ℝ :=
  ((p.1 : ℝ) * (C.hi - a) + (p.2 : ℝ) * (a - C.lo)) / ((C.M : ℝ) * (C.hi - C.lo))

def Aff.add (p q : Aff) : Aff := (p.1 + q.1, p.2 + q.2)
def Aff.sub (p q : Aff) : Aff := (p.1 - q.1, p.2 - q.2)
def Aff.smul (n : Int) (p : Aff) : Aff := (n * p.1, n * p.2)
/-- the function `n * a` -/
def Aff.na (C : Ctx) (n : ℕ) : Aff := ((n : Int) * C.aU, (n : Int) * C.aV)
def Aff.zero : Aff := (0, 0)
def Aff.one (C : Ctx) : Aff := ((C.M : Int), (C.M : Int))
def Aff.half (C : Ctx) : Aff := (((C.M / 2 : ℕ) : Int), ((C.M / 2 : ℕ) : Int))
/-- the function `a` -/
def Aff.a (C : Ctx) : Aff := (C.aU, C.aV)

section evalLemmas
variable (C : Ctx) (a : ℝ)
@[simp] theorem Aff.eval_add (p q : Aff) : (p.add q).eval C a = p.eval C a + q.eval C a := by
  simp only [Aff.eval, Aff.add]; push_cast; ring
@[simp] theorem Aff.eval_sub (p q : Aff) : (p.sub q).eval C a = p.eval C a - q.eval C a := by
  simp only [Aff.eval, Aff.sub]; push_cast; ring
@[simp] theorem Aff.eval_smul (n : Int) (p : Aff) : (p.smul n).eval C a = (n : ℝ) * p.eval C a := by
  simp only [Aff.eval, Aff.smul]; push_cast; ring
@[simp] theorem Aff.eval_zero : Aff.zero.eval C a = 0 := by simp [Aff.eval, Aff.zero]
variable {C}

theorem Ctx.OK.den_ne (h : C.OK) : (C.M : ℝ) * (C.hi - C.lo) ≠ 0 := by
  have h1 : (0 : ℝ) < C.M := by exact_mod_cast h.M_pos
  have h2 : (C.lo : ℝ) < C.hi := by exact_mod_cast h.lt
  have : (0 : ℝ) < C.hi - C.lo := by linarith
  positivity

/-- a constant point `(k, k)` is the constant `k / M` -/
theorem Aff.eval_const (h : C.OK) (k : Int) : Aff.eval C a (k, k) = (k : ℝ) / C.M := by
  have hd := h.den_ne
  have h1 : (C.M : ℝ) ≠ 0 := by have := h.M_pos; positivity
  have h2 : (C.hi : ℝ) - C.lo ≠ 0 := by
    have : (C.lo : ℝ) < C.hi := by exact_mod_cast h.lt
    linarith
  simp only [Aff.eval]
  field_simp
  ring

theorem Aff.eval_one (h : C.OK) : (Aff.one C).eval C a = 1 := by
  have h1 : (C.M : ℝ) ≠ 0 := by have := h.M_pos; positivity
  rw [Aff.one, Aff.eval_const a h]; push_cast; field_simp

theorem Aff.eval_half (h : C.OK) : (Aff.half C).eval C a = 1 / 2 := by
  have h1 : (C.M : ℝ) ≠ 0 := by have := h.M_pos; positivity
  have h2 : ((C.M / 2 : ℕ) : ℝ) * 2 = C.M := by
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.M_even); exact_mod_cast this
  rw [Aff.half, Aff.eval_const a h, Int.cast_natCast]
  rw [div_eq_iff h1]; linarith

theorem Aff.eval_a (h : C.OK) : (Aff.a C).eval C a = a := by
  have hd := h.den_ne
  have hU : (C.aU : ℝ) = C.lo * C.M := by exact_mod_cast h.hU
  have hV : (C.aV : ℝ) = C.hi * C.M := by exact_mod_cast h.hV
  simp only [Aff.eval, Aff.a, hU, hV]
  rw [div_eq_iff hd]; ring

theorem Aff.eval_na (h : C.OK) (n : ℕ) : (Aff.na C n).eval C a = (n : ℝ) * a := by
  have : Aff.na C n = (Aff.a C).smul n := rfl
  rw [this, Aff.eval_smul, Aff.eval_a a h]; push_cast; ring
end evalLemmas

/-- `a ≤ b` on `Int`, by cases on the constructors (cheap kernel reduction) -/
def intLe (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool)
    (fun m => @Int.rec (fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) b) a

theorem intLe_iff (a b : Int) : intLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [intLe] <;> omega

/-- `a = b` on `Int`, by cases on the constructors -/
def intEq (a b : Int) : Bool :=
  @Int.rec (fun _ => Bool)
    (fun m => @Int.rec (fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => @Int.rec (fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a

theorem intEq_iff (a b : Int) : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq]

/-- `p ≤ q` on `[lo,hi]`: compare endpoint values -/
def Aff.le (p q : Aff) : Bool := Bool.and (intLe p.1 q.1) (intLe p.2 q.2)

theorem Aff.le_sound {C : Ctx} (h : C.OK) {p q : Aff} (hpq : Aff.le p q = true)
    {a : ℝ} (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) : p.eval C a ≤ q.eval C a := by
  simp only [Aff.le, Bool.and_eq_true, intLe_iff] at hpq
  have h1 : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hpq.1
  have h2 : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hpq.2
  have hM : (0 : ℝ) < C.M := by exact_mod_cast h.M_pos
  have hlt : (C.lo : ℝ) < C.hi := by exact_mod_cast h.lt
  have hden : (0 : ℝ) < C.M * (C.hi - C.lo) := mul_pos hM (by linarith)
  simp only [Aff.eval]
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ C.hi - a by linarith),
    mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ a - C.lo by linarith)]

/-- cheap sort key (zig-zag encoding); collisions only cost completeness, never soundness -/
def zz : Int → Nat
  | .ofNat m => 2 * m
  | .negSucc m => 2 * m + 1

def Aff.key (p : Aff) : Nat := zz p.1 * 18446744073709551616 + zz p.2

/-- point equality, by integer comparisons -/
def Aff.beq (p q : Aff) : Bool := Bool.and (intEq p.1 q.1) (intEq p.2 q.2)

theorem Aff.beq_iff (p q : Aff) : Aff.beq p q = true ↔ p = q := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  simp [Aff.beq, intEq_iff]

/-- `q = 0` for a rational -/
def ratIsZero (q : ℚ) : Bool := intEq q.num 0

theorem ratIsZero_iff (q : ℚ) : ratIsZero q = true ↔ q = 0 := by
  simp [ratIsZero, intEq_iff, Rat.num_eq_zero]

/-! ## linear forms in the atoms `G (p a)` (with sort keys) -/

abbrev E := Nat × Aff × ℚ
abbrev LF := List E

noncomputable def LF.eval (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : LF → ℝ
  | [] => 0
  | (_, p, c) :: t => (c : ℝ) * G (p.eval C a) + LF.eval C a G t

section LFlemmas
variable (C : Ctx) (a : ℝ) (G : ℝ → ℝ)

@[simp] theorem LF.eval_nil : LF.eval C a G [] = 0 := rfl
@[simp] theorem LF.eval_cons (k : Nat) (p : Aff) (c : ℚ) (t : LF) :
    LF.eval C a G ((k, p, c) :: t) = (c : ℝ) * G (p.eval C a) + LF.eval C a G t := rfl

theorem LF.eval_append (l₁ l₂ : LF) :
    LF.eval C a G (l₁ ++ l₂) = LF.eval C a G l₁ + LF.eval C a G l₂ := by
  induction l₁ with
  | nil => simp
  | cons x t ih => obtain ⟨k, p, c⟩ := x; simp [ih]; ring

noncomputable def LF.evalAll : List LF → ℝ
  | [] => 0
  | l :: t => LF.eval C a G l + LF.evalAll t

theorem LF.eval_flatten :
    ∀ ls : List LF, LF.eval C a G ls.flatten = LF.evalAll C a G ls
  | [] => rfl
  | l :: t => by
    rw [List.flatten_cons, LF.eval_append, LF.eval_flatten t]; rfl

/-- merge of two key-sorted lists, adding coefficients of equal points (raw recursors) -/
noncomputable def LF.mergeR (l₁ : LF) : LF → LF :=
  @List.rec E (fun _ => LF → LF) (fun l₂ => l₂)
    (fun x t₁ rec l₂ =>
      @List.rec E (fun _ => LF) (x :: t₁)
        (fun y t₂ go =>
          Bool.rec (x :: rec (y :: t₂))
            (Bool.rec (y :: go)
              (Bool.rec (x :: rec (y :: t₂))
                (Bool.rec ((x.1, x.2.1, x.2.2 + y.2.2) :: rec t₂) (rec t₂)
                  (ratIsZero (x.2.2 + y.2.2)))
                (Aff.beq x.2.1 y.2.1))
              (Nat.ble x.1 y.1))
            (Nat.ble y.1 x.1)) l₂) l₁

theorem LF.mergeR_nil (l₂ : LF) : LF.mergeR [] l₂ = l₂ := rfl
theorem LF.mergeR_cons_nil (x : E) (t₁ : LF) : LF.mergeR (x :: t₁) [] = x :: t₁ := rfl
theorem LF.mergeR_cons_cons (x y : E) (t₁ t₂ : LF) : LF.mergeR (x :: t₁) (y :: t₂) =
    Bool.rec (x :: LF.mergeR t₁ (y :: t₂))
      (Bool.rec (y :: LF.mergeR (x :: t₁) t₂)
        (Bool.rec (x :: LF.mergeR t₁ (y :: t₂))
          (Bool.rec ((x.1, x.2.1, x.2.2 + y.2.2) :: LF.mergeR t₁ t₂) (LF.mergeR t₁ t₂)
            (ratIsZero (x.2.2 + y.2.2)))
          (Aff.beq x.2.1 y.2.1))
        (Nat.ble x.1 y.1))
      (Nat.ble y.1 x.1) := rfl

theorem LF.eval_mergeR : ∀ (l₁ l₂ : LF),
    LF.eval C a G (LF.mergeR l₁ l₂) = LF.eval C a G l₁ + LF.eval C a G l₂
  | [], l₂ => by rw [LF.mergeR_nil]; simp
  | x :: t₁, [] => by rw [LF.mergeR_cons_nil]; simp
  | x :: t₁, y :: t₂ => by
    obtain ⟨k, p, c⟩ := x
    obtain ⟨k', q, d⟩ := y
    have ih1 := LF.eval_mergeR t₁ ((k', q, d) :: t₂)
    have ih2 := LF.eval_mergeR ((k, p, c) :: t₁) t₂
    have ih3 := LF.eval_mergeR t₁ t₂
    rw [LF.mergeR_cons_cons]
    cases Nat.ble k' k
    · simp only [ih1, LF.eval_cons]; ring
    · cases Nat.ble k k'
      · simp only [ih2, LF.eval_cons]; ring
      · by_cases hpq : p = q
        · subst hpq
          have e1 : Aff.beq p p = true := (Aff.beq_iff p p).2 rfl
          by_cases hcd : c + d = 0
          · have e2 : ratIsZero (c + d) = true := (ratIsZero_iff _).2 hcd
            simp only [e1, e2]
            have hcd' : (c : ℝ) + d = 0 := by exact_mod_cast hcd
            simp only [ih3, LF.eval_cons]
            linear_combination (-(G (Aff.eval C a p))) * hcd'
          · have e2 : ratIsZero (c + d) = false :=
              Bool.eq_false_iff.mpr (fun h => hcd ((ratIsZero_iff _).1 h))
            simp only [e1, e2]
            simp only [ih3, LF.eval_cons]; push_cast; ring
        · have e1 : Aff.beq p q = false :=
            Bool.eq_false_iff.mpr (fun h => hpq ((Aff.beq_iff _ _).1 h))
          simp only [e1]
          simp only [ih1, LF.eval_cons]; ring

/-- pair up adjacent lists and merge them (raw recursor; `o` holds a pending list) -/
noncomputable def LF.pairsR (ls : List LF) (o : Option LF) : List LF :=
  @List.rec LF (fun _ => Option LF → List LF)
    (fun o => Option.rec [] (fun l => [l]) o)
    (fun l _ rec o => Option.rec (rec (some l)) (fun l' => LF.mergeR l' l :: rec none) o) ls o

noncomputable def LF.evalOpt : Option LF → ℝ
  | none => 0
  | some l => LF.eval C a G l

theorem LF.evalAll_pairsR : ∀ (ls : List LF) (o : Option LF),
    LF.evalAll C a G (LF.pairsR ls o) = LF.evalAll C a G ls + LF.evalOpt C a G o
  | [], none => by simp [LF.pairsR, LF.evalAll, LF.evalOpt]
  | [], some l => by simp [LF.pairsR, LF.evalAll, LF.evalOpt]
  | l :: t, none => by
    have := LF.evalAll_pairsR t (some l)
    show LF.evalAll C a G (LF.pairsR t (some l)) = _
    rw [this]; simp [LF.evalAll, LF.evalOpt]; ring
  | l :: t, some l' => by
    have := LF.evalAll_pairsR t none
    show LF.evalAll C a G (LF.mergeR l' l :: LF.pairsR t none) = _
    rw [LF.evalAll, this, LF.eval_mergeR]; simp [LF.evalAll, LF.evalOpt]; ring

/-- `lv` rounds of pairwise merging (bottom-up merge sort), then flatten -/
noncomputable def LF.allR (lv : Nat) : List LF → LF :=
  @Nat.rec (fun _ => List LF → LF) (fun ls => ls.flatten)
    (fun _ rec ls => rec (LF.pairsR ls none)) lv

theorem LF.eval_allR : ∀ (lv : Nat) (ls : List LF),
    LF.eval C a G (LF.allR lv ls) = LF.evalAll C a G ls
  | 0, ls => LF.eval_flatten C a G ls
  | lv + 1, ls => by
    show LF.eval C a G (LF.allR lv (LF.pairsR ls none)) = _
    rw [LF.eval_allR lv, LF.evalAll_pairsR]; simp [LF.evalOpt]

end LFlemmas

/-! ## rows: the `Profile` fields -/

/-- a row `Σ c * G p + const ≤ 0` with small integer coefficients -/
structure Row where
  terms : List (Aff × Int)
  const : Aff

noncomputable def termsEval (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : List (Aff × Int) → ℝ
  | [] => 0
  | (p, c) :: t => (c : ℝ) * G (p.eval C a) + termsEval C a G t

@[simp] theorem termsEval_nil (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : termsEval C a G [] = 0 := rfl
@[simp] theorem termsEval_cons (C : Ctx) (a : ℝ) (G : ℝ → ℝ) (p : Aff) (c : Int) (t) :
    termsEval C a G ((p, c) :: t) = (c : ℝ) * G (p.eval C a) + termsEval C a G t := rfl

def Row.holds (C : Ctx) (a : ℝ) (G : ℝ → ℝ) (r : Row) : Prop :=
  termsEval C a G r.terms + r.const.eval C a ≤ 0

/-! ## extra hypotheses `G x < G y` / `G x = G y` between constants -/

abbrev Hyp := Int × Int × Bool

/-- the points of a hypothesis (constants `k/M`) -/
def Hyp.x (h : Hyp) : Aff := (h.1, h.1)
def Hyp.y (h : Hyp) : Aff := (h.2.1, h.2.1)

def Hyp.holds (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : Hyp → Prop
  | (k₁, k₂, true) => G (Aff.eval C a (k₁, k₁)) < G (Aff.eval C a (k₂, k₂))
  | (k₁, k₂, false) => G (Aff.eval C a (k₁, k₁)) = G (Aff.eval C a (k₂, k₂))

def HypsHold (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : List Hyp → Prop
  | [] => True
  | h :: t => h.holds C a G ∧ HypsHold C a G t

theorem HypsHold.nil {C : Ctx} {a : ℝ} {G : ℝ → ℝ} : HypsHold C a G [] := trivial
theorem HypsHold.cons {C : Ctx} {a : ℝ} {G : ℝ → ℝ} {h : Hyp} {t : List Hyp}
    (h₁ : h.holds C a G) (h₂ : HypsHold C a G t) : HypsHold C a G (h :: t) := ⟨h₁, h₂⟩

/-- `hs[i]`, default `G 0 = G 0` -/
def hget (hs : List Hyp) (i : Nat) : Hyp :=
  @List.rec Hyp (fun _ => Nat → Hyp) (fun _ => (0, 0, false))
    (fun h _ rec n => @Nat.rec (fun _ => Hyp) h (fun k _ => rec k) n) hs i

theorem hget_holds {C : Ctx} {a : ℝ} {G : ℝ → ℝ} :
    ∀ (hs : List Hyp), HypsHold C a G hs → ∀ i, (hget hs i).holds C a G
  | [], _, _ => rfl
  | _ :: _, H, 0 => H.1
  | _ :: t, H, i + 1 => hget_holds t H.2 i

theorem Hyp.le_of_holds {C : Ctx} {a : ℝ} {G : ℝ → ℝ} {h : Hyp} (H : h.holds C a G) :
    G (h.x.eval C a) ≤ G (h.y.eval C a) := by
  obtain ⟨k₁, k₂, b⟩ := h
  cases b
  · exact le_of_eq H
  · exact le_of_lt H

theorem Hyp.eq_of_holds {C : Ctx} {a : ℝ} {G : ℝ → ℝ} {h : Hyp} (H : h.holds C a G)
    (hb : h.2.2 = false) : G (h.x.eval C a) = G (h.y.eval C a) := by
  obtain ⟨k₁, k₂, b⟩ := h
  subst hb; exact H

theorem Hyp.lt_of_holds {C : Ctx} {a : ℝ} {G : ℝ → ℝ} {h : Hyp} (H : h.holds C a G)
    (hb : h.2.2 = true) : G (h.x.eval C a) < G (h.y.eval C a) := by
  obtain ⟨k₁, k₂, b⟩ := h
  subst hb; exact H

/-- the `Profile` fields used by the certificates, instantiated at affine points / naturals -/
inductive Spec
  | nonneg (x : Aff)
  | upper (x : Aff)
  | apos
  | mono (x y : Aff)
  | lip (x y : Aff)
  | reflLe (t : Aff)
  | reflGe (t : Aff)
  | windowSum (n : ℕ) (x y : Aff)
  | windowMono (n : ℕ) (x y : Aff)
  | prefixSum (x y : Aff)
  | anchored (r s : ℕ) (x y : Aff)
  | dilate (n s : ℕ) (x y : Aff)
  | ahalf
  | prefixIter (n : ℕ) (x : Aff)
  | hypLe (i : ℕ)
  | hypGe (i : ℕ)
  | satellite (r n : ℕ) (x y z : Aff) (i : ℕ)

def Spec.row (C : Ctx) : Spec → Row
  | .nonneg x => ⟨[(x, -1)], Aff.zero⟩
  | .upper x => ⟨[(x, 1)], Aff.zero.sub (Aff.half C)⟩
  | .apos => ⟨[], Aff.zero.sub (Aff.a C)⟩
  | .mono x y => ⟨[(x, 1), (y, -1)], Aff.zero⟩
  | .lip x y => ⟨[(y, 1), (x, -1)], x.sub y⟩
  | .reflLe t => ⟨[((Aff.one C).sub t, 1), (t, -1)], t.sub (Aff.half C)⟩
  | .reflGe t => ⟨[((Aff.one C).sub t, -1), (t, 1)], (Aff.half C).sub t⟩
  | .windowSum n x y =>
    ⟨[(x, 1), (x.sub (Aff.na C n), -1), (y, 1), (y.sub (Aff.na C n), -1),
      (x.add y, -1), ((x.add y).sub (Aff.na C n), 1)], Aff.zero⟩
  | .windowMono n x y =>
    ⟨[(x, 1), (x.sub (Aff.na C n), -1), (y, -1), (y.sub (Aff.na C n), 1)], Aff.zero⟩
  | .prefixSum x y => ⟨[(x, 1), (y, 1), (x.add y, -1), (Aff.na C 2, 1)], Aff.zero⟩
  | .anchored r s x y =>
    ⟨[(x, 1), (y, 1), (Aff.na C r, -1), (Aff.na C s, -1), (x.add y, -1), (Aff.na C (r + s), 1)],
      Aff.zero⟩
  | .dilate n s x y =>
    ⟨[(y, (n : Int)), (x, -(n : Int)), ((y.smul n).add (Aff.na C s), -1),
      ((x.smul n).add (Aff.na C s), 1)], Aff.zero⟩
  | .ahalf => ⟨[], (Aff.a C).sub (Aff.half C)⟩
  | .prefixIter n x => ⟨[(x, (n : Int)), (x.smul n, -1), (Aff.na C n, 1)], Aff.zero⟩
  | .hypLe i => ⟨[((hget C.hyps i).x, 1), ((hget C.hyps i).y, -1)], Aff.zero⟩
  | .hypGe i => ⟨[((hget C.hyps i).x, -1), ((hget C.hyps i).y, 1)], Aff.zero⟩
  | .satellite r n x y z _ =>
    ⟨[(y, 1), (x, -1), (z, (n : Int)), (Aff.na C r, -(n : Int)), (y.add (z.smul n), -1),
      (x.add ((Aff.na C r).smul n), 1)], Aff.zero⟩

def Spec.side (C : Ctx) : Spec → Bool
  | .nonneg _ => true
  | .upper x => Aff.le x (Aff.one C)
  | .apos => true
  | .mono x y => Aff.le x y
  | .lip x y => Aff.le x y
  | .reflLe t => Aff.le Aff.zero t && Aff.le t (Aff.one C)
  | .reflGe t => Aff.le Aff.zero t && Aff.le t (Aff.one C)
  | .windowSum n x y => Nat.blt 0 n && Aff.le Aff.zero x && Aff.le Aff.zero y
      && Aff.le (x.add y) (Aff.one C)
  | .windowMono _ x y => Aff.le x y
  | .prefixSum x y => Aff.le (Aff.a C) x && Aff.le (Aff.a C) y
  | .anchored r s x y => Aff.le (Aff.na C r) x && Aff.le (Aff.na C s) y
  | .dilate _ _ x y => Aff.le x y
  | .ahalf => true
  | .prefixIter _ x => Aff.le (Aff.a C) x
  | .hypLe _ => true
  | .hypGe i => Bool.not (hget C.hyps i).2.2
  | .satellite r _ x y z i => Aff.le x y && Aff.le (Aff.na C r) z &&
      Aff.beq (hget C.hyps i).x x && Aff.beq (hget C.hyps i).y y && (hget C.hyps i).2.2

theorem Spec.sound {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ} (P : Profile a G)
    (hH : HypsHold C a G C.hyps)
    (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (s : Spec) (hs : s.side C = true) :
    (s.row C).holds C a G := by
  have L := fun {p q : Aff} (h : Aff.le p q = true) => Aff.le_sound hC h hlo hhi
  have e1 := Aff.eval_one a hC
  have eh := Aff.eval_half a hC
  have ea := Aff.eval_a a hC
  have en := Aff.eval_na a hC
  cases s with
  | nonneg x =>
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_zero]
    have := P.nonneg (x.eval C a); push_cast; linarith
  | upper x =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub, Aff.eval_zero, eh]
    have := P.upper (x.eval C a) (by simpa [e1] using L hs); push_cast; linarith
  | apos =>
    simp only [Spec.row, Row.holds, termsEval_nil, Aff.eval_sub, Aff.eval_zero, ea]
    have := P.a_pos; linarith
  | mono x y =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_zero]
    have := P.mono _ _ (L hs); push_cast; linarith
  | lip x y =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub]
    have := P.lip _ _ (L hs); push_cast; linarith
  | reflLe t =>
    simp only [Spec.side, Bool.and_eq_true] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub, e1, eh]
    have := P.reflection _ (by simpa using L hs.1) (by simpa [e1] using L hs.2)
    push_cast; linarith
  | reflGe t =>
    simp only [Spec.side, Bool.and_eq_true] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub, e1, eh]
    have := P.reflection _ (by simpa using L hs.1) (by simpa [e1] using L hs.2)
    push_cast; linarith
  | windowSum n x y =>
    simp only [Spec.side, Bool.and_eq_true, Nat.blt_eq] at hs
    obtain ⟨⟨⟨hn, hx⟩, hy⟩, hxy⟩ := hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub, Aff.eval_add,
      en, Aff.eval_zero]
    have := P.window_sum n hn _ _ (by simpa using L hx) (by simpa using L hy)
      (by simpa [e1] using L hxy)
    push_cast; linarith
  | windowMono n x y =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_sub, en,
      Aff.eval_zero]
    have := P.window_mono n _ _ (L hs); push_cast; linarith
  | prefixSum x y =>
    simp only [Spec.side, Bool.and_eq_true] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_add, en,
      Aff.eval_zero]
    have := P.prefix_sum _ _ (by simpa [ea] using L hs.1) (by simpa [ea] using L hs.2)
    push_cast at this ⊢; linarith
  | anchored r s x y =>
    simp only [Spec.side, Bool.and_eq_true] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_add, en,
      Aff.eval_zero]
    have := P.anchored_sum r s _ _ (by simpa [en] using L hs.1) (by simpa [en] using L hs.2)
    push_cast at this ⊢; linarith
  | dilate n s x y =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_add, en,
      Aff.eval_smul, Aff.eval_zero]
    have := P.dilate_slice n s _ _ (L hs)
    push_cast at this ⊢; linarith
  | ahalf =>
    simp only [Spec.row, Row.holds, termsEval_nil, Aff.eval_sub, ea, eh]
    have := P.a_half; linarith
  | prefixIter n x =>
    simp only [Spec.side] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_smul, en,
      Aff.eval_zero]
    have := P.prefix_iterated n _ (by simpa [ea] using L hs)
    push_cast at this ⊢; linarith
  | hypLe i =>
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_zero]
    have := Hyp.le_of_holds (hget_holds C.hyps hH i)
    push_cast; linarith
  | hypGe i =>
    simp only [Spec.side, Bool.not_eq_true'] at hs
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_zero]
    have := Hyp.eq_of_holds (hget_holds C.hyps hH i) hs
    push_cast; linarith
  | satellite r n x y z i =>
    simp only [Spec.side, Bool.and_eq_true, Aff.beq_iff] at hs
    obtain ⟨⟨⟨⟨hxy, hrz⟩, hx⟩, hy⟩, hstrict⟩ := hs
    have hlt := Hyp.lt_of_holds (hget_holds C.hyps hH i) hstrict
    rw [hx, hy] at hlt
    simp only [Spec.row, Row.holds, termsEval_cons, termsEval_nil, Aff.eval_add, Aff.eval_smul,
      en, Aff.eval_zero]
    have := P.satellite_sum r n _ _ _ (L hxy) hlt (by simpa [en] using L hrz)
    push_cast at this ⊢; linarith

/-! ## combination and the checker -/

/-- atoms that vanish: `G a = 0` and `G t = 0` for `t ≤ 0` on `[lo,hi]` -/
def Aff.isZero (C : Ctx) (p : Aff) : Bool :=
  Bool.or (Bool.and (intEq p.1 C.aU) (intEq p.2 C.aV)) (Aff.le p Aff.zero)

/-- scaled singleton lists of the non-vanishing atoms of one row -/
def rowLists (C : Ctx) (l : ℚ) (ts : List (Aff × Int)) (acc : List LF) : List LF :=
  @List.rec (Aff × Int) (fun _ => List LF) acc
    (fun pc _ rec => Bool.rec ([(pc.1.key, pc.1, l * pc.2)] :: rec) rec (Aff.isZero C pc.1)) ts

theorem rowLists_nil (C : Ctx) (l : ℚ) (acc : List LF) : rowLists C l [] acc = acc := rfl
theorem rowLists_cons (C : Ctx) (l : ℚ) (p : Aff) (c : Int) (t : List (Aff × Int))
    (acc : List LF) : rowLists C l ((p, c) :: t) acc =
      if Aff.isZero C p = true then rowLists C l t acc
      else [(p.key, p, l * c)] :: rowLists C l t acc := by
  show @Bool.rec (fun _ => List LF) _ _ (Aff.isZero C p) = _
  cases Aff.isZero C p <;> rfl

/-- `0 ≤ q` for a rational -/
def ratNonneg (q : ℚ) : Bool := intLe 0 q.num

theorem ratNonneg_iff (q : ℚ) : ratNonneg q = true ↔ 0 ≤ q := by
  simp [ratNonneg, intLe_iff, Rat.num_nonneg]

def rowsOK (C : Ctx) (cert : List (ℚ × Spec)) : Bool :=
  @List.rec (ℚ × Spec) (fun _ => Bool) true
    (fun ls _ rec => Bool.and (Bool.and (ratNonneg ls.1) (ls.2.side C)) rec) cert

theorem rowsOK_cons (C : Ctx) (l : ℚ) (s : Spec) (t : List (ℚ × Spec)) :
    rowsOK C ((l, s) :: t) = (ratNonneg l && s.side C && rowsOK C t) := rfl

def termLists (C : Ctx) (cert : List (ℚ × Spec)) : List LF :=
  @List.rec (ℚ × Spec) (fun _ => List LF) []
    (fun ls _ rec => rowLists C ls.1 (ls.2.row C).terms rec) cert

theorem termLists_nil (C : Ctx) : termLists C [] = [] := rfl
theorem termLists_cons (C : Ctx) (l : ℚ) (s : Spec) (t : List (ℚ × Spec)) :
    termLists C ((l, s) :: t) = rowLists C l (s.row C).terms (termLists C t) := rfl

/-- `l * u + r`, skipping the rational arithmetic when `u = 0` -/
def addScaled (l : ℚ) (u : Int) (r : ℚ) : ℚ := Bool.rec (l * u + r) r (intEq u 0)

theorem addScaled_eq (l : ℚ) (u : Int) (r : ℚ) : addScaled l u r = l * u + r := by
  unfold addScaled
  cases h : intEq u 0
  · rfl
  · rw [intEq_iff] at h; subst h; simp

/-- `Σ λ * const` as a rational point -/
def constSum (C : Ctx) (cert : List (ℚ × Spec)) : ℚ × ℚ :=
  @List.rec (ℚ × Spec) (fun _ => ℚ × ℚ) (0, 0)
    (fun ls _ r => (addScaled ls.1 (ls.2.row C).const.1 r.1,
      addScaled ls.1 (ls.2.row C).const.2 r.2)) cert

theorem constSum_nil (C : Ctx) : constSum C [] = (0, 0) := rfl
theorem constSum_cons (C : Ctx) (l : ℚ) (s : Spec) (t : List (ℚ × Spec)) :
    constSum C ((l, s) :: t) =
      (l * (s.row C).const.1 + (constSum C t).1, l * (s.row C).const.2 + (constSum C t).2) := by
  show (addScaled _ _ _, addScaled _ _ _) = _
  rw [addScaled_eq, addScaled_eq]
  rfl

noncomputable def certEval (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : List (ℚ × Spec) → ℝ
  | [] => 0
  | (l, s) :: t => (l : ℝ) * (termsEval C a G (s.row C).terms + (s.row C).const.eval C a)
      + certEval C a G t

theorem rowLists_eval {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ} (P : Profile a G)
    (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (l : ℚ) (ts : List (Aff × Int)) (acc : List LF) :
    LF.evalAll C a G (rowLists C l ts acc) = (l : ℝ) * termsEval C a G ts
      + LF.evalAll C a G acc := by
  induction ts with
  | nil => simp [rowLists_nil]
  | cons x t ih =>
    obtain ⟨p, c⟩ := x
    rw [rowLists_cons]
    split
    · rename_i h
      have hz : G (p.eval C a) = 0 := by
        simp only [Aff.isZero, Bool.or_eq_true, Bool.and_eq_true, intEq_iff] at h
        rcases h with h | h
        · have : p = Aff.a C := Prod.ext h.1 h.2
          subst this; rw [Aff.eval_a a hC]; exact P.minimum
        · exact P.nonpos _ (by simpa using Aff.le_sound hC h hlo hhi)
      rw [ih]; simp [hz]
    · simp only [LF.evalAll, LF.eval_cons, LF.eval_nil, ih, termsEval_cons]; push_cast; ring

/-- the rational point `(U, V)` (scaled endpoint values) as a function of `a` -/
noncomputable def qEval (C : Ctx) (a : ℝ) (p : ℚ × ℚ) : ℝ :=
  ((p.1 : ℝ) * (C.hi - a) + (p.2 : ℝ) * (a - C.lo)) / ((C.M : ℝ) * (C.hi - C.lo))

theorem certEval_eq {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ} (P : Profile a G)
    (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (cert : List (ℚ × Spec)) :
    certEval C a G cert = LF.evalAll C a G (termLists C cert) + qEval C a (constSum C cert) := by
  induction cert with
  | nil => simp [certEval, termLists_nil, constSum_nil, LF.evalAll, qEval]
  | cons x t ih =>
    obtain ⟨l, s⟩ := x
    simp only [certEval, termLists_cons, constSum_cons, rowLists_eval hC P hlo hhi, ih, Aff.eval,
      qEval]
    push_cast; ring

theorem certEval_nonpos {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ}
    (P : Profile a G) (hH : HypsHold C a G C.hyps) (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (cert : List (ℚ × Spec))
    (h : rowsOK C cert = true) : certEval C a G cert ≤ 0 := by
  induction cert with
  | nil => simp [certEval]
  | cons x t ih =>
    obtain ⟨l, s⟩ := x
    simp only [rowsOK_cons, Bool.and_eq_true, ratNonneg_iff] at h
    obtain ⟨⟨hl, hs⟩, ht⟩ := h
    have h1 := Spec.sound hC P hH hlo hhi s hs
    have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
    simp only [certEval]
    have := ih ht
    unfold Row.holds at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl' h1]

/-- The checker: context ok, all side conditions hold, `Σ λ_i row_i` has exactly the atom
`G x0` with coefficient 1, and `y0 + Σ λ_i const_i ≥ 0` at both endpoints. -/
noncomputable def check (C : Ctx) (x0 : Aff) (y0 : ℚ) (cert : List (ℚ × Spec)) : Bool :=
  C.ok && rowsOK C cert &&
  (let ls := termLists C cert
   decide (LF.allR (Nat.log2 ls.length + 2) ls = [(x0.key, x0, 1)]) &&
   (let c := constSum C cert
    decide (0 ≤ c.1 + y0 * C.M) && decide (0 ≤ c.2 + y0 * C.M)))

theorem check_sound {C : Ctx} {x0 : Aff} {y0 : ℚ} {cert : List (ℚ × Spec)}
    (hc : check C x0 y0 cert = true) {a : ℝ} {G : ℝ → ℝ} (P : Profile a G)
    (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (hH : HypsHold C a G C.hyps) :
    G (x0.eval C a) ≤ y0 := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hok, hrows⟩, hmerge, hc1, hc2⟩ := hc
  have hC := Ctx.ok_sound hok
  have h1 := certEval_nonpos hC P hH hlo hhi cert hrows
  rw [certEval_eq hC P hlo hhi] at h1
  have h2 := LF.eval_allR C a G (Nat.log2 (termLists C cert).length + 2) (termLists C cert)
  rw [hmerge] at h2
  simp only [LF.eval_cons, LF.eval_nil, Rat.cast_one] at h2
  set u := (constSum C cert).1
  set v := (constSum C cert).2
  have c1 : (0 : ℝ) ≤ u + y0 * C.M := by exact_mod_cast hc1
  have c2 : (0 : ℝ) ≤ v + y0 * C.M := by exact_mod_cast hc2
  have hM : (0 : ℝ) < C.M := by exact_mod_cast hC.M_pos
  have hlt : (C.lo : ℝ) < C.hi := by exact_mod_cast hC.lt
  have hden : (0 : ℝ) < C.M * (C.hi - C.lo) := mul_pos hM (by linarith)
  have c4 : (0 : ℝ) ≤ qEval C a (u, v) + y0 := by
    have : qEval C a (u, v) + y0 =
        ((u + y0 * C.M) * (C.hi - a) + (v + y0 * C.M) * (a - C.lo)) / (C.M * (C.hi - C.lo)) := by
      have hne : (C.hi : ℝ) - C.lo ≠ 0 := (sub_pos.mpr hlt).ne'
      have hMne : (C.M : ℝ) ≠ 0 := hM.ne'
      simp only [qEval]; field_simp; ring
    rw [this]
    apply div_nonneg _ hden.le
    nlinarith [mul_nonneg c1 (show (0 : ℝ) ≤ C.hi - a by linarith),
      mul_nonneg c2 (show (0 : ℝ) ≤ a - C.lo by linarith)]
  have : qEval C a (constSum C cert) = qEval C a (u, v) := rfl
  linarith

/-- constant goal point: `G (k / M) ≤ y0` -/
theorem check_sound_const {C : Ctx} {k : Int} {y0 : ℚ} {cert : List (ℚ × Spec)}
    (hc : check C (k, k) y0 cert = true) {a : ℝ} {G : ℝ → ℝ} (P : Profile a G)
    (hlo : (C.lo : ℝ) ≤ a) (hhi : a ≤ C.hi) (hH : HypsHold C a G C.hyps) :
    G ((k : ℝ) / C.M) ≤ y0 := by
  have h := check_sound hc P hlo hhi hH
  have hok : C.ok = true := by
    unfold check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
  rwa [Aff.eval_const a (Ctx.ok_sound hok)] at h

theorem check_ok {C : Ctx} {x0 : Aff} {y0 : ℚ} {cert : List (ℚ × Spec)}
    (hc : check C x0 y0 cert = true) : C.OK := by
  unfold check at hc; simp only [Bool.and_eq_true] at hc; exact Ctx.ok_sound hc.1.1

theorem Hyp.of_lt {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ} {k₁ k₂ : Int} {x y : ℝ}
    (h₁ : (k₁ : ℝ) / C.M = x) (h₂ : (k₂ : ℝ) / C.M = y) (h : G x < G y) :
    Hyp.holds C a G (k₁, k₂, true) := by
  show G (Aff.eval C a (k₁, k₁)) < G (Aff.eval C a (k₂, k₂))
  rw [Aff.eval_const a hC, Aff.eval_const a hC, h₁, h₂]; exact h

theorem Hyp.of_eq {C : Ctx} (hC : C.OK) {a : ℝ} {G : ℝ → ℝ} {k₁ k₂ : Int} {x y : ℝ}
    (h₁ : (k₁ : ℝ) / C.M = x) (h₂ : (k₂ : ℝ) / C.M = y) (h : G x = G y) :
    Hyp.holds C a G (k₁, k₂, false) := by
  show G (Aff.eval C a (k₁, k₁)) = G (Aff.eval C a (k₂, k₂))
  rw [Aff.eval_const a hC, Aff.eval_const a hC, h₁, h₂]; exact h





/-- data encodings that are cheap to elaborate -/
def rq (n : Int) (d : Nat) : ℚ := Rat.divInt n d

end Erdos361.W0Reflect

end
