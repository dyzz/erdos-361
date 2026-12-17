module
public import Leanify.ScalarR4.PhysCheck

@[expose] public section


/-! Compute the residual on each interval by summing jumps. The two inequalities
    at each interval test the extreme rays of 0 ≤ J ≤ M. -/

set_option autoImplicit false

namespace CJfamg.ScalarFast
open Leanify.ScalarR4

/-- `(coef, lo, hi)`: the function `x ↦ coef * [lo ≤ x < hi]`. -/
abbrev Tm := ℚ × ℕ × ℕ

def evT : List Tm → ℕ → ℚ
  | [], _ => 0
  | t :: ts, x => if t.2.1 ≤ x ∧ x < t.2.2 then t.1 + evT ts x else evT ts x

def sm (k : ℚ) (ts : List Tm) : List Tm := ts.map (fun t => (k * t.1, t.2))

theorem evT_append (a b : List Tm) (x : ℕ) : evT (a ++ b) x = evT a x + evT b x := by
  induction a with
  | nil => simp [evT]
  | cons t ts ih =>
    simp only [List.cons_append, evT, ih]
    split <;> ring

theorem evT_sm (k : ℚ) (ts : List Tm) (x : ℕ) : evT (sm k ts) x = k * evT ts x := by
  induction ts with
  | nil => simp [sm, evT]
  | cons t ts ih =>
    simp only [sm, List.map_cons, evT] at ih ⊢
    split <;> simp [ih]; ring

def off (K : ℕ) (kind : Bool) : ℕ := if kind then K else 0

def iv (K : ℕ) (kind : Bool) (i j : ℕ) : List Tm := [(1, off K kind + i, off K kind + j)]

theorem evT_iv (c : PCert) (kind : Bool) (i j x : ℕ) :
    evT (iv c.K kind i j) x = c.ivec kind i j x := by
  simp only [iv, evT, PCert.ivec, PCert.kindOff, off]
  split <;> simp

def pv (K : ℕ) (p : Prof) : List Tm := iv K p.kind p.start p.i

theorem evT_pv (c : PCert) (p : Prof) (x : ℕ) : evT (pv c.K p) x = c.profVec p x := by
  simp [pv, PCert.profVec, evT_iv]

def wordT (K : ℕ) (safe : Option Prof) : List (ℕ × Prof) → List Tm
  | [] => match safe with | none => [] | some p => pv K p
  | (k, p) :: rest => sm (k : ℚ) (pv K p) ++ wordT K safe rest

theorem evT_wordT (c : PCert) (safe : Option Prof) (ps : List (ℕ × Prof)) (x : ℕ) :
    evT (wordT c.K safe ps) x = c.wordVec safe ps x := by
  induction ps with
  | nil => cases safe <;> simp [wordT, PCert.wordVec, evT, evT_pv, PCert.vzero]
  | cons q rest ih =>
    simp [wordT, PCert.wordVec, evT_append, evT_sm, evT_pv, ih, PCert.vadd, PCert.vsmul]

def rowT (c : PCert) (K : ℕ) : PRow → List Tm
  | .amin => iv K false 0 c.iA
  | .alast kind => iv K kind c.iY c.iSL
  | .dens => sm (if c.density = 1 then 2 else -2) (iv K false 0 c.iY)
  | .box kind i => iv K kind i (i + 1)
  | .nonneg kind i => sm (-1) (iv K kind i (i + 1))
  | .incl i => iv K true i (i + 1) ++ sm (-1) (iv K false i (i + 1))
  | .birth i _ => iv K true i (i + 1)
  | .cond i _ => iv K false i (i + 1)
  | .stail i _ => iv K true i (i + 1)
  | .shift _ u v i j r s => iv K u i j ++ sm (-1) (iv K v r s)
  | .refl cid i j r s _ => iv K cid i j ++ iv K false r s
  | .sym i j r s _ => (iv K false i j ++ sm (-1) (iv K true i j)) ++
      (iv K true r s ++ sm (-1) (iv K false r s))
  | .dil ell kind i j r s => sm (ell : ℚ) (iv K kind i j) ++ sm (-1) (iv K kind r s)
  | .pmono p q _ => pv K p ++ sm (-1) (pv K q)
  | .plip p q _ => pv K q ++ sm (-1) (pv K p)
  | .circle p q z _ _ _ => (pv K p ++ pv K q) ++ sm (-1) (pv K z)
  | .asum u i j v r s L R _ _ => (iv K u i j ++ iv K v r s) ++ sm (-1) (iv K (u || v) L R)
  | .orefl _ ell _ _ u v i j L R _ _ => sm (ell : ℚ) (iv K u i j) ++ iv K v L R
  | .dimage r _ _ _ kind L R _ _ =>
      sm (c.gmul r) (iv K false 0 c.iY) ++ sm (-1) (iv K kind L R)
  | .drefl r _ _ _ _ kind L R _ _ => sm (c.gmul r) (iv K false 0 c.iY) ++ iv K kind L R
  | .dhull r cid start j _ _ _ _ _ _ => sm (c.gmul r) (iv K false 0 c.iY) ++ iv K cid start j
  | .word _ safe ps _ _ _ _ _ => wordT K safe ps
  | .dom _ => []
  | .bsum _ _ u i j v r s L R _ _ => (iv K u i j ++ iv K v r s) ++ sm (-1) (iv K (u || v) L R)
  | .zpre i _ => iv K false 0 i
  | .zint i j _ _ _ => iv K false i j
  | .pres u v i j L R _ _ => iv K u L R ++ iv K v i j
  | .apush _ ell kind i j L R _ _ => sm (ell : ℚ) (iv K kind i j) ++ sm (-1) (iv K kind L R)
  | .gsum u _ _ _ i j v _ _ _ r s L R _ _ =>
      (iv K u i j ++ iv K v r s) ++ sm (-1) (iv K (u || v) L R)
  | .dfill _ mode i j _ _ _ _ _ _ =>
      if mode = 0 then sm (-1) (iv K false i j) else iv K (decide (mode = 2)) i j
  | .dcond _ _ _ _ => iv K false 0 c.iY
  | .awin i j _ _ => iv K false i j
  | .third => sm 3 (iv K false 0 c.iY)

theorem evT_rowT (c : PCert) (r : PRow) (x : ℕ) : evT (rowT c c.K r) x = c.rowVec r x := by
  cases r <;>
    simp only [rowT, PCert.rowVec, evT_append, evT_sm, evT_iv, evT_pv, evT_wordT,
      PCert.vadd, PCert.vsub, PCert.vsmul, PCert.vzero, evT] <;>
    (try split) <;> (try simp only [evT_sm, evT_iv, PCert.vsmul]) <;> ring

def allT (c : PCert) (K : ℕ) : List (ℚ × PRow) → List Tm
  | [] => []
  | (w, r) :: rest => sm w (rowT c K r) ++ allT c K rest

theorem evT_allT (c : PCert) (rows : List (ℚ × PRow)) (x : ℕ) :
    evT (allT c c.K rows) x = c.vecSum rows x := by
  induction rows with
  | nil => simp [allT, evT, PCert.vecSum]
  | cons p rest ih =>
    obtain ⟨w, r⟩ := p
    simp [allT, PCert.vecSum, evT_append, evT_sm, evT_rowT, ih]

def tgtT (K iD : ℕ) : List Tm := iv K false 0 iD ++ iv K true 0 iD

theorem evT_tgtT (c : PCert) (x : ℕ) : evT (tgtT c.K c.iD) x = c.target x := by
  simp [tgtT, evT_append, evT_iv, PCert.target, PCert.vadd]

/-- Nonnegative residual on M and on M together with its subset J. -/
def vecF (c : PCert) : Bool :=
  (List.range c.K).all (fun i =>
    decide (0 ≤ c.vecSum c.rows i - c.target i) &&
    decide (0 ≤ c.vecSum c.rows i - c.target i + (c.vecSum c.rows (c.K+i) - c.target (c.K+i))))

/-! ### Difference form: one trie pass instead of `2K` scans -/


inductive Tr where
  | lf (v : ℚ)
  | nd (l r : Tr)

def Tr.left : Tr → Tr
  | .nd l _ => l
  | .lf _ => .lf 0
def Tr.right : Tr → Tr
  | .nd _ r => r
  | .lf _ => .lf 0

/-- add `c` at key `k` (keys `≥ 2^d` are dropped). -/
def Tr.add : Nat → Tr → Nat → ℚ → Tr
  | 0, .lf v, k, c => if k = 0 then .lf (v + c) else .lf v
  | 0, .nd _ _, k, c => if k = 0 then .lf c else .lf 0
  | d+1, t, k, c => if k % 2 = 0 then .nd (Tr.add d t.left (k/2) c) t.right
      else .nd t.left (Tr.add d t.right (k/2) c)

def Tr.get : Nat → Tr → Nat → ℚ
  | 0, .lf v, _ => v
  | 0, .nd _ _, _ => 0
  | _+1, .lf _, _ => 0
  | d+1, .nd l r, k => if k % 2 = 0 then Tr.get d l (k/2) else Tr.get d r (k/2)

theorem get_zero : ∀ (d j : Nat), Tr.get d (.lf 0) j = 0
  | 0, _ => rfl
  | _+1, _ => rfl

theorem get_succ (d : Nat) (t : Tr) (j : Nat) :
    Tr.get (d+1) t j = if j % 2 = 0 then Tr.get d t.left (j/2) else Tr.get d t.right (j/2) := by
  cases t with
  | lf v => simp [Tr.get, Tr.left, Tr.right, get_zero]
  | nd l r => rfl

theorem get_add : ∀ (d : Nat) (t : Tr) (k : Nat) (c : ℚ) (j : Nat), j < 2^d →
    Tr.get d (Tr.add d t k c) j = Tr.get d t j + if k = j then c else 0
  | 0, .lf v, k, c, j, h => by
    have hj : j = 0 := by simpa using h
    subst hj; by_cases hk : k = 0 <;> simp [Tr.add, Tr.get, hk]
  | 0, .nd _ _, k, c, j, h => by
    have hj : j = 0 := by simpa using h
    subst hj; by_cases hk : k = 0 <;> simp [Tr.add, Tr.get, hk]
  | d+1, t, k, c, j, h => by
    have h2 : j / 2 < 2^d := by rw [pow_succ] at h; omega
    rw [get_succ d t j]
    by_cases hk : k % 2 = 0 <;> by_cases hj : j % 2 = 0
    · simp only [Tr.add, hk, hj, ite_true, Tr.get]
      rw [get_add d _ _ _ _ h2]
      have : (k / 2 = j / 2) ↔ k = j := by omega
      simp only [this]
    · simp only [Tr.add, hk, hj, ite_true, ite_false, Tr.get]
      have : k ≠ j := by omega
      simp [this]
    · simp only [Tr.add, hk, hj, ite_true, ite_false, Tr.get]
      have : k ≠ j := by omega
      simp [this]
    · simp only [Tr.add, hk, hj, ite_false, Tr.get]
      rw [get_add d _ _ _ _ h2]
      have : (k / 2 = j / 2) ↔ k = j := by omega
      simp only [this]

/-- Jump of a term at `y`: `+c` at `lo`, `-c` at `hi` (empty terms contribute nothing). -/
def g1 (t : Tm) (y : ℕ) : ℚ :=
  if t.2.1 < t.2.2 then (if t.2.1 = y then t.1 else 0) - (if t.2.2 = y then t.1 else 0) else 0

def gT (ts : List Tm) (y : ℕ) : ℚ := (ts.map (fun t => g1 t y)).sum

theorem ev1_sum (t : Tm) (x : ℕ) :
    (if t.2.1 ≤ x ∧ x < t.2.2 then t.1 else 0) = ∑ y ∈ Finset.range (x + 1), g1 t y := by
  obtain ⟨c, lo, hi⟩ := t
  by_cases h : lo < hi
  · simp only [g1, h, ite_true, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · simp only [g1, h, ite_false, Finset.sum_const_zero]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem evT_sum (ts : List Tm) (x : ℕ) : evT ts x = ∑ y ∈ Finset.range (x + 1), gT ts y := by
  induction ts with
  | nil => simp [evT, gT]
  | cons t ts ih =>
    have h1 : evT (t :: ts) x = (if t.2.1 ≤ x ∧ x < t.2.2 then t.1 else 0) + evT ts x := by
      simp only [evT]; split <;> simp
    have h2 : ∀ y, gT (t :: ts) y = g1 t y + gT ts y := by intro y; simp [gT]
    rw [h1, ih, ev1_sum, Finset.sum_congr rfl (fun y _ => h2 y), Finset.sum_add_distrib]

def D : ℕ := 9

def addT (t : Tr) (m : Tm) : Tr :=
  if m.2.1 < m.2.2 then Tr.add D (Tr.add D t m.2.1 m.1) m.2.2 (-m.1) else t

theorem get_foldl (ts : List Tm) (y : ℕ) (hy : y < 2 ^ D) :
    ∀ t0 : Tr, Tr.get D (ts.foldl addT t0) y = Tr.get D t0 y + gT ts y := by
  induction ts with
  | nil => intro t0; simp [gT]
  | cons m ts ih =>
    intro t0
    rw [List.foldl_cons, ih]
    have : Tr.get D (addT t0 m) y = Tr.get D t0 y + g1 m y := by
      unfold addT g1
      split
      · rw [get_add _ _ _ _ _ hy, get_add _ _ _ _ _ hy]; split_ifs <;> ring
      · simp
    rw [this]; simp [gT]; ring

/-- Sum of jumps up to an endpoint. -/
def running (t : Tr) : ℕ → ℚ
  | 0 => Tr.get D t 0
  | i+1 => running t i + Tr.get D t (i+1)

theorem running_eq (ts : List Tm) (i : ℕ) (hi : i < 2^D) :
    running (ts.foldl addT (.lf 0)) i = evT ts i := by
  rw [evT_sum]
  induction i with
  | zero => rw [running,get_foldl _ _ hi,get_zero,zero_add,Finset.sum_range_one]
  | succ i ih =>
    rw [running, ih (by omega), get_foldl _ _ hi, get_zero, zero_add, Finset.sum_range_succ _ (i+1)]

def residual (c : PCert) := allT c c.K c.rows ++ sm (-1) (tgtT c.K c.iD)

theorem residual_eq (c : PCert) (i : ℕ) :
    evT (residual c) i = c.vecSum c.rows i - c.target i := by
  rw [residual,evT_append,evT_sm,evT_tgtT,evT_allT]
  ring

def vecG (c : PCert) : Bool :=
  let v := running ((residual c).foldl addT (.lf 0))
  decide (2*c.K ≤ 2^D) && (List.range c.K).all (fun i =>
    decide (0 ≤ v i) && decide (0 ≤ v i + v (c.K + i)))

theorem vecF_of_vecG (c : PCert) (h : vecG c = true) : vecF c = true := by
  simp only [vecG,vecF,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h ⊢
  obtain ⟨hK,hs⟩ := h
  intro i hi
  have hc := hs i hi
  rw [running_eq _ i (by omega), running_eq _ (c.K+i) (by omega),
    residual_eq, residual_eq] at hc
  exact hc

/-- `PCert.ok` with the vector identity evaluated through `vecF`. -/
def okP (c : PCert) (v : Bool) : Bool :=
  decide (2 ≤ c.pts.length) && decide (c.pt 0 = Aff.zero) &&
  decide (c.ord.length = c.K) &&
  (List.range c.K).all (fun i => leOK c.dom (c.pt i) (c.pt (i + 1)) (c.ord.getD i [])) &&
  decide (c.iT ≤ c.K) && decide (c.pt c.iT = Aff.T) &&
  decide (c.iD ≤ c.K) && decide (c.pt c.iD = Aff.const c.d) &&
  decide (0 < c.d) && decide (c.d ≤ 1 / 2) &&
  (!c.last || (decide (2 ≤ c.n) && decide (c.iY ≤ c.K) && decide (c.pt c.iY = Aff.Y) &&
     decide (c.iSL ≤ c.K) && decide (c.pt c.iSL = Aff.const c.d - ((c.n : ℚ) - 1) • Aff.A))) &&
  c.rows.all (fun p => (PCert.isEq p.2 || decide (0 < p.1)) && c.rowOK p.2) &&
  v &&
  decide (c.rhsSum c.rows = Aff.const c.bound)

def okF (c : PCert) : Bool := okP c (vecG c)

theorem okP_mono (c : PCert) (v w : Bool) (h : okP c v = true) (hw : v = true → w = true) :
    okP c w = true := by
  cases v <;> cases w
  · exact h
  · simp [okP] at h
  · exact absurd (hw rfl) (by decide)
  · exact h

theorem ok_eq (c : PCert) : c.ok = okP c (vecF c) := by
  rfl

theorem ok_of (c : PCert) (h : okF c = true) : c.ok = true := by
  rw [ok_eq]; exact okP_mono c _ _ h (vecF_of_vecG c)

end CJfamg.ScalarFast
