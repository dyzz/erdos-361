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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-! merged module `Leanify.UpperStab.Systems` (cj_cluster): `Leanify.UpperStab.Checker`, `Leanify.UpperStab.Sound`, `Leanify.UpperStab.Systems` -/

section
-- from `Leanify.UpperStab.Checker`
set_option autoImplicit false

namespace Leanify.UpperStab

/-- The constants that distinguish the dense (`b > d/2`) and the sparse (`b ≤ d/2`) system.
* `sg * (2 L 0 - d) ≤ 0`;
* PAIR: `pc (V r + L s) + p0 L 0 ≤ pa d - pb`;
* WORD with `k` letters: `wc (V r + ∑ L) + w0 L 0 ≤ (wc k + wa) d - wc`. -/
structure Mode where
  sg : ℤ
  pc : ℤ
  p0 : ℤ
  pa : ℤ
  pb : ℤ
  wc : ℤ
  w0 : ℤ
  wa : ℤ

def denseMode : Mode := ⟨-1, 2, 2, 4, 1, 1, 1, 2⟩
def sparseMode : Mode := ⟨1, 6, 16, 17, 3, 3, 13, 11⟩

/-- An explicit row `∑ lt + ∑ vt ≤ a d + b`. -/
structure ERow where
  lt : List (ℕ × ℤ)
  vt : List (ℕ × ℤ)
  a : ℤ
  b : ℤ

inductive Row where
  /-- `L i ≤ d` -/
  | boxL (i : ℕ)
  /-- `L (i+1) - L i ≤ 0` -/
  | lmon (i : ℕ)
  /-- `V (i+1) - V i ≤ 0` -/
  | vmon (i : ℕ)
  /-- `V i - L i ≤ 0` -/
  | contain (i : ℕ)
  /-- `sg (2 L 0 - d) ≤ 0` -/
  | mode
  /-- `L i + L j - L (min (i+j) m) ≤ d` -/
  | bm (i j : ℕ)
  /-- `V r + L s - V (min (r+s) m) ≤ d` -/
  | sbm (r s : ℕ)
  /-- PAIR (`r + s ≥ m`) -/
  | pair (r s : ℕ)
  /-- WORD with two letters (`r + i + j ≥ m`) -/
  | word2 (r i j : ℕ)
  /-- WORD with `k` equal letters (`r + k s ≥ m`, `3 ≤ k ≤ 7`) -/
  | wordk (r k s : ℕ)
  /-- HALF: `60 L s ≤ hα d + hβ` (`r + 2 s ≥ m`) -/
  | half (r s : ℕ)
  /-- weak CUT: `k L s ≤ (k+1) d - 1` (`r + k s ≥ m`, `3 ≤ k ≤ 5`) -/
  | cutw (r k s : ℕ)
  /-- strong CUT: `k L s + V r ≤ (k+1) d - 1` (also `R < 2r`, `(k - 1/2) d ≥ 1`) -/
  | cuts (r k s : ℕ)
  /-- the `k`-th external row -/
  | ext (k : ℕ)
  deriving Repr

def trivialRow : ERow := ⟨[], [], 0, 0⟩

def getRow : List ERow → ℕ → ERow
  | [], _ => trivialRow
  | e :: _, 0 => e
  | _ :: es, k + 1 => getRow es k

def lterms (md : Mode) (m : ℕ) (ext : List ERow) : Row → List (ℕ × ℤ)
  | .boxL i => [(i, 1)]
  | .lmon i => [(i + 1, 1), (i, -1)]
  | .vmon _ => []
  | .contain i => [(i, -1)]
  | .mode => [(0, 2 * md.sg)]
  | .bm i j => [(i, 1), (j, 1), (min (i + j) m, -1)]
  | .sbm _ s => [(s, 1)]
  | .pair _ s => [(s, md.pc), (0, md.p0)]
  | .word2 _ i j => [(i, md.wc), (j, md.wc), (0, md.w0)]
  | .wordk _ k s => [(s, md.wc * k), (0, md.w0)]
  | .half _ s => [(s, 60)]
  | .cutw _ k s => [(s, k)]
  | .cuts _ k s => [(s, k)]
  | .ext k => (getRow ext k).lt

def vterms (md : Mode) (m : ℕ) (ext : List ERow) : Row → List (ℕ × ℤ)
  | .boxL _ => []
  | .lmon _ => []
  | .vmon i => [(i + 1, 1), (i, -1)]
  | .contain i => [(i, 1)]
  | .mode => []
  | .bm _ _ => []
  | .sbm r s => [(r, 1), (min (r + s) m, -1)]
  | .pair r _ => [(r, md.pc)]
  | .word2 r _ _ => [(r, md.wc)]
  | .wordk r _ _ => [(r, md.wc)]
  | .half _ _ => []
  | .cutw _ _ _ => []
  | .cuts r _ _ => [(r, 1)]
  | .ext k => (getRow ext k).vt

def alpha (md : Mode) (hα : ℤ) (ext : List ERow) : Row → ℤ
  | .boxL _ => 1
  | .lmon _ => 0
  | .vmon _ => 0
  | .contain _ => 0
  | .mode => md.sg
  | .bm _ _ => 1
  | .sbm _ _ => 1
  | .pair _ _ => md.pa
  | .word2 _ _ _ => md.wc * 2 + md.wa
  | .wordk _ k _ => md.wc * k + md.wa
  | .half _ _ => hα
  | .cutw _ k _ => (k : ℤ) + 1
  | .cuts _ k _ => (k : ℤ) + 1
  | .ext k => (getRow ext k).a

def beta (md : Mode) (hβ : ℤ) (ext : List ERow) : Row → ℤ
  | .boxL _ => 0
  | .lmon _ => 0
  | .vmon _ => 0
  | .contain _ => 0
  | .mode => 0
  | .bm _ _ => 0
  | .sbm _ _ => 0
  | .pair _ _ => -md.pb
  | .word2 _ _ _ => -md.wc
  | .wordk _ _ _ => -md.wc
  | .half _ _ => hβ
  | .cutw _ _ _ => -1
  | .cuts _ _ _ => -1
  | .ext k => (getRow ext k).b

/-- all indices of a term list are `≤ m` -/
def idxOK (m : ℕ) : List (ℕ × ℤ) → Bool
  | [] => true
  | p :: ts => decide (p.1 ≤ m) && idxOK m ts

structure Rect where
  I1 : ℕ
  I2 : ℕ
  R1 : ℕ
  R2 : ℕ

/-- Guard of a row on a rectangle of supports; `lo = (n, dd)` is the left end of the segment. -/
def rowOK (m : ℕ) (lo : ℕ × ℕ) (ext : List ERow) (q : Rect) : Row → Bool
  | .boxL i => decide (i ≤ m)
  | .lmon i => decide (i + 1 ≤ m)
  | .vmon i => decide (i + 1 ≤ m)
  | .contain i => decide (i ≤ m)
  | .mode => true
  | .bm i j => decide (i ≤ m) && decide (j ≤ m)
  | .sbm r s => decide (r ≤ m) && decide (s ≤ m)
  | .pair r s => decide (r ≤ q.R1) && decide (s ≤ q.I1) && decide (m ≤ r + s) &&
      decide (r ≤ m) && decide (s ≤ m)
  | .word2 r i j => decide (r ≤ q.R1) && decide (i ≤ q.I1) && decide (j ≤ q.I1) &&
      decide (m ≤ r + i + j) && decide (r ≤ m) && decide (i ≤ m) && decide (j ≤ m)
  | .wordk r k s => decide (r ≤ q.R1) && decide (s ≤ q.I1) && decide (3 ≤ k) && decide (k ≤ 7) &&
      decide (m ≤ r + k * s) && decide (r ≤ m) && decide (s ≤ m)
  | .half r s => decide (r ≤ q.R1) && decide (m ≤ r + 2 * s) && decide (s ≤ m)
  | .cutw r k s => decide (r ≤ q.R1) && decide (3 ≤ k) && decide (k ≤ 5) &&
      decide (m ≤ r + k * s) && decide (s ≤ m)
  | .cuts r k s => decide (r ≤ q.R1) && decide (q.R2 < 2 * r) && decide (3 ≤ k) && decide (k ≤ 5) &&
      decide (m ≤ r + k * s) && decide (2 * lo.2 ≤ (2 * k - 1) * lo.1) && decide (s ≤ m) &&
      decide (r ≤ m)
  | .ext k => idxOK m (getRow ext k).lt && idxOK m (getRow ext k).vt

def tcoef : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | p :: ts, i => (if p.1 = i then p.2 else 0) + tcoef ts i

def covL (md : Mode) (m : ℕ) (ext : List ERow) (i : ℕ) : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * tcoef (lterms md m ext rw.1) i + covL md m ext i rs

def covV (md : Mode) (m : ℕ) (ext : List ERow) (i : ℕ) : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * tcoef (vterms md m ext rw.1) i + covV md m ext i rs

def alphaSum (md : Mode) (hα : ℤ) (ext : List ERow) : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * alpha md hα ext rw.1 + alphaSum md hα ext rs

def betaSum (md : Mode) (hβ : ℤ) (ext : List ERow) : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * beta md hβ ext rw.1 + betaSum md hβ ext rs

def allRowsOK (m : ℕ) (lo : ℕ × ℕ) (ext : List ERow) (q : Rect) : List (Row × ℕ) → Bool
  | [] => true
  | rw :: rs => rowOK m lo ext q rw.1 && allRowsOK m lo ext q rs

/-- `den * obj_i ≤ cov_i` for all `i ≤ K` -/
def coverLOK (md : Mode) (m : ℕ) (ext : List ERow) (den : ℤ) (obj : List (ℕ × ℤ))
    (rs : List (Row × ℕ)) : ℕ → Bool
  | 0 => decide (den * tcoef obj 0 ≤ covL md m ext 0 rs)
  | i + 1 => decide (den * tcoef obj (i + 1) ≤ covL md m ext (i + 1) rs) &&
      coverLOK md m ext den obj rs i

def coverVOK (md : Mode) (m : ℕ) (ext : List ERow) (den : ℤ) (obj : List (ℕ × ℤ))
    (rs : List (Row × ℕ)) : ℕ → Bool
  | 0 => decide (den * tcoef obj 0 ≤ covV md m ext 0 rs)
  | i + 1 => decide (den * tcoef obj (i + 1) ≤ covV md m ext (i + 1) rs) &&
      coverVOK md m ext den obj rs i

/-- `(a - den A) x + (b - den B) ≤ 0` at the rational point `x = n / dd`. -/
def endOK (a b den A B : ℤ) (x : ℕ × ℕ) : Bool :=
  decide ((a - den * A) * x.1 + (b - den * B) * x.2 ≤ 0)

/-- The data of one segment problem. -/
structure Problem where
  md : Mode
  m : ℕ
  lo : ℕ × ℕ
  hi : ℕ × ℕ
  hα : ℤ
  hβ : ℤ
  /-- external rows that hold unconditionally in the system -/
  base : List ERow
  /-- external rows of which at least one holds (WHOLE) -/
  alts : List ERow
  /-- the objective -/
  obj : ERow

structure Leaf where
  den : ℕ
  rows : List (Row × ℕ)

/-- Transfer uncovered V mass against L at the same index. -/
def liftV (a b : ℤ) : ℤ × ℤ := (a + min b 0, b - min b 0)

def carry (a b : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => liftV (a 0) (b 0)
  | k+1 => let z := carry a b k
           liftV (z.1 + a (k+1)) (z.2 + b (k+1))

def floorL (a b : ℕ → ℤ) : ℕ → ℤ
  | 0 => (carry a b 0).1
  | k+1 => min (floorL a b k) (carry a b (k+1)).1

def charge (sg g : ℤ) : ℤ :=
  g * (if 0 ≤ g then if sg = -1 then 1 else 0 else if sg = 1 then 1 else 2)

def excess (f o : ℕ → ℤ) (D : ℤ) (K : ℕ) (i : ℕ) : ℤ :=
  if i ≤ K then f i - D * o i else 0

def jointCost (P : Problem) (ext : List ERow) (q : Rect) (lf : Leaf) : ℤ :=
  charge P.md.sg (floorL
    (excess (fun i => covL P.md P.m ext i lf.rows) (tcoef P.obj.lt) lf.den q.I2)
    (excess (fun i => covV P.md P.m ext i lf.rows) (tcoef P.obj.vt) lf.den (min q.R2 q.I2)) P.m)

def checkLeaf (P : Problem) (ext : List ERow) (q : Rect) (lf : Leaf) : Bool :=
  let a := 2 * alphaSum P.md P.hα ext lf.rows - jointCost P ext q lf
  let b := 2 * betaSum P.md P.hβ ext lf.rows
  decide (0 < lf.den) && allRowsOK P.m P.lo ext q lf.rows &&
    endOK a b (2 * (lf.den : ℤ)) P.obj.a P.obj.b P.lo &&
    endOK a b (2 * (lf.den : ℤ)) P.obj.a P.obj.b P.hi

/-- one leaf for each alternative row: leaf `k` may use `base ++ [alts k]` -/
def checkAlts (P : Problem) (q : Rect) : List ERow → List Leaf → Bool
  | [], [] => true
  | e :: es, lf :: lfs => checkLeaf P (P.base ++ [e]) q lf && checkAlts P q es lfs
  | _, _ => false

/-- A cell: a rectangle paid by one leaf (base rows only) or by one leaf per alternative. -/
structure Cell where
  q : Rect
  leaves : List Leaf

def checkCell (P : Problem) (c : Cell) : Bool :=
  decide (c.q.I2 ≤ P.m) && decide (c.q.R2 ≤ P.m) &&
    match c.leaves with
    | [lf] => checkLeaf P P.base c.q lf
    | lfs => checkAlts P c.q P.alts lfs

def checkCells (P : Problem) : List Cell → Bool
  | [] => true
  | c :: cs => checkCell P c && checkCells P cs

def inRect (I R : ℕ) (q : Rect) : Bool :=
  decide (q.I1 ≤ I) && decide (I ≤ q.I2) && decide (q.R1 ≤ R) && decide (R ≤ q.R2)

def anyRect (I R : ℕ) : List Cell → Bool
  | [] => false
  | c :: cs => inRect I R c.q || anyRect I R cs

/-- every `R ≤ Rmax` at this `I` is in some cell -/
def coverR (I : ℕ) (cells : List Cell) : ℕ → Bool
  | 0 => anyRect I 0 cells
  | R + 1 => anyRect I (R + 1) cells && coverR I cells R

/-- every support `R ≤ min I (m-1)`, `I ≤ Imax` is in some cell -/
def coverI (m : ℕ) (cells : List Cell) : ℕ → Bool
  | 0 => coverR 0 cells 0
  | I + 1 => coverR (I + 1) cells (min (I + 1) (m - 1)) && coverI m cells I

def checkProblem (P : Problem) (cells : List Cell) : Bool :=
  idxOK P.m P.obj.lt && idxOK P.m P.obj.vt && checkCells P cells && coverI P.m cells P.m

end Leanify.UpperStab
end

section
-- from `Leanify.UpperStab.Sound`
set_option autoImplicit false
noncomputable section

namespace Leanify.UpperStab

/-- `H(d) = max(d/3, 3d/4 - 3/20, 11d/10 - 3/10)`. -/
def Hfun (d : ℝ) : ℝ := max (d / 3) (max (3 * d / 4 - 3 / 20) (11 * d / 10 - 3 / 10))

structure Sys (md : Mode) (m : ℕ) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop where
  L_nonneg : ∀ i, 0 ≤ L i
  V_nonneg : ∀ i, 0 ≤ V i
  L_zero : ∀ i, I < i → L i = 0
  V_zero : ∀ r, R < r → V r = 0
  Lmon : ∀ i, L (i + 1) ≤ L i
  Vmon : ∀ i, V (i + 1) ≤ V i
  contain : ∀ i, V i ≤ L i
  boxL : ∀ i, L i ≤ d
  mode : (md.sg : ℝ) * (2 * L 0 - d) ≤ 0
  bm : ∀ i j, L i + L j ≤ d + L (min (i + j) m)
  safeBM : ∀ r s, V r + L s ≤ d + V (min (r + s) m)
  pair : ∀ r s, r ≤ R → s ≤ I → m ≤ r + s →
    (md.pc : ℝ) * (V r + L s) + md.p0 * L 0 ≤ md.pa * d - md.pb
  word2 : ∀ r i j, r ≤ R → i ≤ I → j ≤ I → m ≤ r + i + j →
    (md.wc : ℝ) * (V r + L i + L j) + md.w0 * L 0 ≤ (md.wc * 2 + md.wa) * d - md.wc
  wordk : ∀ r k s, r ≤ R → s ≤ I → 3 ≤ k → k ≤ 7 → m ≤ r + k * s →
    (md.wc : ℝ) * (V r + k * L s) + md.w0 * L 0 ≤ (md.wc * k + md.wa) * d - md.wc
  half : ∀ r s, r ≤ R → m ≤ r + 2 * s → L s ≤ Hfun d
  cutw : ∀ r k s, r ≤ R → 3 ≤ k → k ≤ 5 → m ≤ r + k * s → (k : ℝ) * L s ≤ (k + 1) * d - 1
  cuts : ∀ r k s, r ≤ R → R < 2 * r → 3 ≤ k → k ≤ 5 → m ≤ r + k * s →
    1 ≤ ((k : ℝ) - 1 / 2) * d → (k : ℝ) * L s + V r ≤ (k + 1) * d - 1

/-- value of a term list -/
def lsum (ts : List (ℕ × ℤ)) (X : ℕ → ℝ) : ℝ := (ts.map fun p => (p.2 : ℝ) * X p.1).sum

@[simp] theorem lsum_nil (X : ℕ → ℝ) : lsum [] X = 0 := rfl
@[simp] theorem lsum_cons (p : ℕ × ℤ) (ts : List (ℕ × ℤ)) (X : ℕ → ℝ) :
    lsum (p :: ts) X = (p.2 : ℝ) * X p.1 + lsum ts X := rfl

/-- An explicit row holds for the real vector. -/
def ERow.holds (e : ERow) (d : ℝ) (L V : ℕ → ℝ) : Prop :=
  lsum e.lt L + lsum e.vt V ≤ (e.a : ℝ) * d + e.b

theorem trivialRow_holds (d : ℝ) (L V : ℕ → ℝ) : trivialRow.holds d L V := by
  simp [ERow.holds, trivialRow]

theorem getRow_holds {ext : List ERow} {d : ℝ} {L V : ℕ → ℝ}
    (h : ∀ e ∈ ext, e.holds d L V) : ∀ k, (getRow ext k).holds d L V := by
  induction ext with
  | nil => intro k; exact trivialRow_holds d L V
  | cons e es ih =>
    intro k
    cases k with
    | zero => exact h e (by simp)
    | succ k => exact ih (fun e' he' => h e' (by simp [he'])) k

theorem idxOK_spec {m : ℕ} {ts : List (ℕ × ℤ)} (h : idxOK m ts = true) : ∀ p ∈ ts, p.1 ≤ m := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [idxOK, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem sum_tcoef (X : ℕ → ℝ) (K : ℕ) :
    ∀ ts : List (ℕ × ℤ), (∀ p ∈ ts, p.1 ≤ K) →
      ∑ i ∈ Finset.range (K + 1), ((tcoef ts i : ℤ) : ℝ) * X i = lsum ts X := by
  intro ts
  induction ts with
  | nil => intro _; simp [tcoef]
  | cons p ts ih =>
    intro h
    have hp := h p (by simp)
    simp only [tcoef, Int.cast_add, add_mul, Finset.sum_add_distrib, lsum_cons]
    rw [ih (fun q hq => h q (by simp [hq]))]
    congr 1
    have : ∀ i ∈ Finset.range (K + 1),
        (((if p.1 = i then p.2 else 0 : ℤ)) : ℝ) * X i =
          if p.1 = i then (p.2 : ℝ) * X p.1 else 0 := by
      intro i _
      split_ifs with hpi
      · subst hpi; rfl
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    simp only [Finset.mem_range, ite_eq_left_iff, not_lt]
    intro hc; omega

section Rows
variable {md : Mode} {m : ℕ} {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}

/-- Every admitted row is a true inequality, and its indices are `≤ m`. -/
theorem row_valid (hS : Sys md m d L V I R) {lo : ℕ × ℕ} {hα hβ : ℤ} {ext : List ERow}
    {q : Rect} (hlod : 0 < lo.2) (hlo : (lo.1 : ℝ) ≤ d * lo.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ)
    (hext : ∀ e ∈ ext, e.holds d L V)
    (hI1 : q.I1 ≤ I) (hR1 : q.R1 ≤ R) (hR2 : R ≤ q.R2)
    (r : Row) (hok : rowOK m lo ext q r = true) :
    (lsum (lterms md m ext r) L + lsum (vterms md m ext r) V ≤
      ((alpha md hα ext r : ℤ) : ℝ) * d + ((beta md hβ ext r : ℤ) : ℝ)) ∧
    (∀ p ∈ lterms md m ext r, p.1 ≤ m) ∧ (∀ p ∈ vterms md m ext r, p.1 ≤ m) := by
  cases r with
  | boxL i =>
    simp only [rowOK, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; exact hS.boxL i
    · intro p hp; simp [lterms] at hp; subst hp; exact hok
    · intro p hp; simp [vterms] at hp
  | lmon i =>
    simp only [rowOK, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.Lmon i]
    · intro p hp; simp [lterms] at hp; rcases hp with rfl | rfl <;> simp <;> omega
    · intro p hp; simp [vterms] at hp
  | vmon i =>
    simp only [rowOK, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.Vmon i]
    · intro p hp; simp [lterms] at hp
    · intro p hp; simp [vterms] at hp; rcases hp with rfl | rfl <;> simp <;> omega
  | contain i =>
    simp only [rowOK, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.contain i]
    · intro p hp; simp [lterms] at hp; subst hp; exact hok
    · intro p hp; simp [vterms] at hp; subst hp; exact hok
  | mode =>
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.mode]
    · intro p hp; simp [lterms] at hp; subst hp; simp
    · intro p hp; simp [vterms] at hp
  | bm i j =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.bm i j]
    · intro p hp; simp [lterms] at hp
      rcases hp with rfl | rfl | rfl <;> simp <;> omega
    · intro p hp; simp [vterms] at hp
  | sbm r s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]; linarith [hS.safeBM r s]
    · intro p hp; simp [lterms] at hp; subst hp; exact hok.2
    · intro p hp; simp [vterms] at hp
      rcases hp with rfl | rfl <;> simp; omega
  | pair r s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hr, hs⟩, htop⟩, hrm⟩, hsm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have := hS.pair r s (by omega) (by omega) htop
      linarith
    · intro p hp; simp [lterms] at hp; rcases hp with rfl | rfl <;> simp; omega
    · intro p hp; simp [vterms] at hp; subst hp; exact hrm
  | word2 r i j =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hr, hi⟩, hj⟩, htop⟩, hrm⟩, him⟩, hjm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have := hS.word2 r i j (by omega) (by omega) (by omega) htop
      linarith
    · intro p hp; simp [lterms] at hp; rcases hp with rfl | rfl | rfl <;> simp <;> omega
    · intro p hp; simp [vterms] at hp; subst hp; exact hrm
  | wordk r k s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hr, hs⟩, hk3⟩, hk7⟩, htop⟩, hrm⟩, hsm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have := hS.wordk r k s (by omega) (by omega) hk3 hk7 htop
      linarith
    · intro p hp; simp [lterms] at hp; rcases hp with rfl | rfl <;> simp; omega
    · intro p hp; simp [vterms] at hp; subst hp; exact hrm
  | half r s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hr, htop⟩, hsm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have := hS.half r s (by omega) htop
      linarith
    · intro p hp; simp [lterms] at hp; subst hp; exact hsm
    · intro p hp; simp [vterms] at hp
  | cutw r k s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hr, hk3⟩, hk5⟩, htop⟩, hsm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have := hS.cutw r k s (by omega) hk3 hk5 htop
      linarith
    · intro p hp; simp [lterms] at hp; subst hp; exact hsm
    · intro p hp; simp [vterms] at hp
  | cuts r k s =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hr, h2r⟩, hk3⟩, hk5⟩, htop⟩, hg⟩, hsm⟩, hrm⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · simp [lterms, vterms, alpha, beta]
      have hg' : (2 : ℝ) * lo.2 ≤ (2 * (k : ℝ) - 1) * lo.1 := by
        have h1 : ((2 * lo.2 : ℕ) : ℝ) ≤ (((2 * k - 1) * lo.1 : ℕ) : ℝ) := by exact_mod_cast hg
        have hk1 : 1 ≤ 2 * k := by omega
        push_cast [Nat.cast_sub hk1] at h1
        linarith
      have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hguard : 1 ≤ ((k : ℝ) - 1 / 2) * d := by
        have hpos : (0 : ℝ) < lo.2 := by exact_mod_cast hlod
        have h2 : (2 * (k : ℝ) - 1) * lo.1 ≤ (2 * (k : ℝ) - 1) * (d * lo.2) :=
          mul_le_mul_of_nonneg_left hlo (by linarith)
        have h3 : (2 : ℝ) * lo.2 ≤ (2 * (k : ℝ) - 1) * d * lo.2 := by nlinarith
        have h4 : (2 : ℝ) ≤ (2 * (k : ℝ) - 1) * d := by
          by_contra hn
          push Not at hn
          nlinarith
        linarith
      have := hS.cuts r k s (by omega) (by omega) hk3 hk5 htop hguard
      linarith
    · intro p hp; simp [lterms] at hp; subst hp; exact hsm
    · intro p hp; simp [vterms] at hp; subst hp; exact hrm
  | ext k =>
    simp only [rowOK, Bool.and_eq_true] at hok
    exact ⟨getRow_holds hext k, idxOK_spec hok.1, idxOK_spec hok.2⟩

end Rows

/-! ## Combinations -/

theorem covL_sum (md : Mode) (m : ℕ) (ext : List ERow) (X : ℕ → ℝ) (rs : List (Row × ℕ))
    (h : ∀ rw ∈ rs, ∀ p ∈ lterms md m ext rw.1, p.1 ≤ m) :
    ∑ i ∈ Finset.range (m + 1), ((covL md m ext i rs : ℤ) : ℝ) * X i =
      (rs.map fun rw => (rw.2 : ℝ) * lsum (lterms md m ext rw.1) X).sum := by
  induction rs with
  | nil => simp [covL]
  | cons rw rs ih =>
    simp only [covL, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul,
      Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih (fun rw' h' => h rw' (by simp [h'])),
      ← sum_tcoef X m _ (h rw (by simp)), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem covV_sum (md : Mode) (m : ℕ) (ext : List ERow) (X : ℕ → ℝ) (rs : List (Row × ℕ))
    (h : ∀ rw ∈ rs, ∀ p ∈ vterms md m ext rw.1, p.1 ≤ m) :
    ∑ i ∈ Finset.range (m + 1), ((covV md m ext i rs : ℤ) : ℝ) * X i =
      (rs.map fun rw => (rw.2 : ℝ) * lsum (vterms md m ext rw.1) X).sum := by
  induction rs with
  | nil => simp [covV]
  | cons rw rs ih =>
    simp only [covV, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul,
      Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih (fun rw' h' => h rw' (by simp [h'])),
      ← sum_tcoef X m _ (h rw (by simp)), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem allRowsOK_spec {m : ℕ} {lo : ℕ × ℕ} {ext : List ERow} {q : Rect}
    {rs : List (Row × ℕ)} (h : allRowsOK m lo ext q rs = true) :
    ∀ rw ∈ rs, rowOK m lo ext q rw.1 = true := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [allRowsOK, Bool.and_eq_true] at h
    intro rw hrw
    simp only [List.mem_cons] at hrw
    rcases hrw with rfl | hrw
    · exact h.1
    · exact ih h.2 rw hrw

section Comb
variable {md : Mode} {m : ℕ} {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}

theorem comb_valid (hS : Sys md m d L V I R) {lo : ℕ × ℕ} {hα hβ : ℤ} {ext : List ERow}
    {q : Rect} (hlod : 0 < lo.2) (hlo : (lo.1 : ℝ) ≤ d * lo.2)
    (hH : 60 * Hfun d ≤ (hα : ℝ) * d + hβ) (hext : ∀ e ∈ ext, e.holds d L V)
    (hI1 : q.I1 ≤ I) (hR1 : q.R1 ≤ R) (hR2 : R ≤ q.R2)
    (rs : List (Row × ℕ)) (hok : allRowsOK m lo ext q rs = true) :
    ∑ i ∈ Finset.range (m + 1), ((covL md m ext i rs : ℤ) : ℝ) * L i +
      ∑ i ∈ Finset.range (m + 1), ((covV md m ext i rs : ℤ) : ℝ) * V i ≤
      ((alphaSum md hα ext rs : ℤ) : ℝ) * d + ((betaSum md hβ ext rs : ℤ) : ℝ) := by
  have hall := allRowsOK_spec hok
  have hv := fun rw hrw => row_valid hS (hα := hα) (hβ := hβ) hlod hlo hH hext hI1 hR1 hR2 rw.1
    (hall rw hrw)
  rw [covL_sum md m ext L rs (fun rw hrw => (hv rw hrw).2.1),
    covV_sum md m ext V rs (fun rw hrw => (hv rw hrw).2.2)]
  clear hok hall
  induction rs with
  | nil => simp [alphaSum, betaSum]
  | cons rw rs ih =>
    have h1 := (hv rw (by simp)).1
    have h2 := ih (fun rw' h' => hv rw' (by simp [h']))
    have hw : (0 : ℝ) ≤ (rw.2 : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h1 hw
    simp only [List.map_cons, List.sum_cons, alphaSum, betaSum, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith

theorem coverLOK_spec {md : Mode} {m : ℕ} {ext : List ERow} {den : ℤ} {obj : List (ℕ × ℤ)}
    {rs : List (Row × ℕ)} : ∀ K, coverLOK md m ext den obj rs K = true →
      ∀ i, i ≤ K → den * tcoef obj i ≤ covL md m ext i rs := by
  intro K
  induction K with
  | zero =>
    intro h i hi
    simp only [coverLOK, decide_eq_true_eq] at h
    have : i = 0 := by omega
    subst this; exact h
  | succ K ih =>
    intro h i hi
    simp only [coverLOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge i (K + 1) with hlt | hge
    · exact ih h.2 i (by omega)
    · have : i = K + 1 := by omega
      subst this; exact h.1

theorem coverVOK_spec {md : Mode} {m : ℕ} {ext : List ERow} {den : ℤ} {obj : List (ℕ × ℤ)}
    {rs : List (Row × ℕ)} : ∀ K, coverVOK md m ext den obj rs K = true →
      ∀ i, i ≤ K → den * tcoef obj i ≤ covV md m ext i rs := by
  intro K
  induction K with
  | zero =>
    intro h i hi
    simp only [coverVOK, decide_eq_true_eq] at h
    have : i = 0 := by omega
    subst this; exact h
  | succ K ih =>
    intro h i hi
    simp only [coverVOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge i (K + 1) with hlt | hge
    · exact ih h.2 i (by omega)
    · have : i = K + 1 := by omega
      subst this; exact h.1

/-- coefficientwise domination on the support -/
theorem sum_dominate {X : ℕ → ℝ} {K m : ℕ} {c c' : ℕ → ℤ} (hX : ∀ i, 0 ≤ X i)
    (hz : ∀ i, K < i → X i = 0) (hc : ∀ i, i ≤ K → c i ≤ c' i) :
    ∑ i ∈ Finset.range (m + 1), ((c i : ℤ) : ℝ) * X i ≤
      ∑ i ∈ Finset.range (m + 1), ((c' i : ℤ) : ℝ) * X i := by
  apply Finset.sum_le_sum
  intro i _
  rcases Nat.lt_or_ge K i with h | h
  · rw [hz i h]; simp
  · have : ((c i : ℤ) : ℝ) ≤ ((c' i : ℤ) : ℝ) := by exact_mod_cast hc i h
    exact mul_le_mul_of_nonneg_right this (hX i)

theorem affine_end {a b lo hi d : ℝ} (h1 : a * lo + b ≤ 0) (h2 : a * hi + b ≤ 0) (hl : lo ≤ d)
    (hh : d ≤ hi) : a * d + b ≤ 0 := by
  rcases le_total 0 a with ha | ha
  · nlinarith
  · nlinarith

theorem endOK_spec {a b den A B : ℤ} {x : ℕ × ℕ} (h : endOK a b den A B x = true) (hx : 0 < x.2) :
    ((a : ℝ) - den * A) * ((x.1 : ℝ) / x.2) + ((b : ℝ) - den * B) ≤ 0 := by
  simp only [endOK, decide_eq_true_eq] at h
  have hpos : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have h' : ((a : ℝ) - den * A) * x.1 + ((b : ℝ) - den * B) * x.2 ≤ 0 := by exact_mod_cast h
  have e : ((a : ℝ) - den * A) * ((x.1 : ℝ) / x.2) + ((b : ℝ) - den * B) =
      (((a : ℝ) - den * A) * x.1 + ((b : ℝ) - den * B) * x.2) / x.2 := by
    field_simp
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg h' hpos.le

/-- The segment as real numbers. -/
def Problem.inSeg (P : Problem) (d : ℝ) : Prop :=
  (P.lo.1 : ℝ) / P.lo.2 ≤ d ∧ d ≤ (P.hi.1 : ℝ) / P.hi.2

theorem transfer_cost (a b : ℤ) (x y : ℝ) (hy : y ≤ x) :
    ((liftV a b).1 : ℝ) * x + ((liftV a b).2 : ℝ) * y ≤ (a : ℝ)*x + (b : ℝ)*y := by
  have hm : ((min b 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right b 0
  simp only [liftV, Int.cast_add, Int.cast_sub]
  linarith [mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr hy)]

theorem floor_le (a b : ℕ → ℤ) (k : ℕ) : floorL a b k ≤ (carry a b k).1 := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact min_le_right _ _

theorem carry_pos (a b : ℕ → ℤ) (k : ℕ) : 0 ≤ (carry a b k).2 := by
  cases k <;> simp only [carry,liftV] <;> exact sub_nonneg.mpr (min_le_left _ _)

theorem joint_bound {md : Mode} {m : ℕ} (S : Sys md m d L V I R) (a b : ℕ → ℤ)
    (k : ℕ) (g : ℤ) (hg : g ≤ floorL a b k) :
    (g : ℝ)*L 0 + (((carry a b k).1 : ℝ)-g)*L k + ((carry a b k).2 : ℝ)*V k ≤
    (∑ i ∈ Finset.range (k+1), (a i : ℝ)*L i) +
    (∑ i ∈ Finset.range (k+1), (b i : ℝ)*V i) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,carry]
    linarith [transfer_cost (a 0) (b 0) (L 0) (V 0) (S.contain 0)]
  | succ k ih =>
    have hp := hg.trans (min_le_left (floorL a b k) (carry a b (k+1)).1)
    have hl : 0 ≤ ((carry a b k).1 : ℝ) - g := sub_nonneg.mpr (by exact_mod_cast hp.trans (floor_le a b k))
    have hv : 0 ≤ ((carry a b k).2 : ℝ) := by exact_mod_cast carry_pos a b k
    have ht := transfer_cost ((carry a b k).1+a (k+1)) ((carry a b k).2+b (k+1))
      _ _ (S.contain (k+1))
    simp only [Int.cast_add] at ht
    rw [carry, Finset.sum_range_succ, Finset.sum_range_succ (fun i => (b i : ℝ)*V i)]
    linarith only [ht, ih hp, mul_le_mul_of_nonneg_left (S.Lmon k) hl, mul_le_mul_of_nonneg_left (S.Vmon k) hv]

theorem charge_bound {md : Mode} {m : ℕ} (S : Sys md m d L V I R) (g : ℤ) :
    (charge md.sg g : ℝ) * d ≤ 2 * g * L 0 := by
  have hm := S.mode
  have hx := S.L_nonneg 0
  have hd := S.boxL 0
  unfold charge
  split_ifs with hg hsg hsg
  · rw [hsg] at hm
    push_cast at hm ⊢
    have h : 0 ≤ (g : ℝ) := by exact_mod_cast hg
    nlinarith [mul_nonneg h (show 0 ≤ 2*L 0-d by linarith)]
  · push_cast
    have h : 0 ≤ (g : ℝ) := by exact_mod_cast hg
    nlinarith
  · rw [hsg] at hm
    push_cast at hm ⊢
    have h : (g : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hg)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ d-2*L 0 by linarith)]
  · push_cast
    have h : (g : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hg)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hd)]

theorem excess_sum (f o : ℕ → ℤ) (D : ℤ) (K m : ℕ) (X : ℕ → ℝ) (hz : ∀ i, K < i → X i = 0) :
    (∑ i ∈ Finset.range (m+1), (excess f o D K i : ℝ)*X i) =
    (∑ i ∈ Finset.range (m+1), (f i : ℝ)*X i) -
      ∑ i ∈ Finset.range (m+1), ((D * o i : ℤ) : ℝ) * X i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ K
  · simp [excess,hi,sub_mul]
  · simp [hz i (by omega)]

theorem joint_ineq {md : Mode} {m : ℕ} (S : Sys md m d L V I R) (a b : ℕ → ℤ) :
    (charge md.sg (floorL a b m) : ℝ)*d ≤
    2*((∑ i ∈ Finset.range (m+1), (a i : ℝ)*L i) + (∑ i ∈ Finset.range (m+1), (b i : ℝ)*V i)) := by
  have hp : 0 ≤ ((carry a b m).1 : ℝ) - (floorL a b m : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast floor_le a b m)
  have hv : 0 ≤ ((carry a b m).2 : ℝ) := by exact_mod_cast carry_pos a b m
  linarith only [charge_bound S (floorL a b m),joint_bound S a b m (floorL a b m) le_rfl,
    mul_nonneg hp (S.L_nonneg m),mul_nonneg hv (S.V_nonneg m)]

theorem checkLeaf_sound {P : Problem} (hS : Sys P.md P.m d L V I R) (hlod : 0 < P.lo.2)
    (hhid : 0 < P.hi.2) (hseg : P.inSeg d)
    (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ) {ext : List ERow}
    (hext : ∀ e ∈ ext, e.holds d L V) {q : Rect}
    (hI1 : q.I1 ≤ I) (hI2 : I ≤ q.I2) (hR1 : q.R1 ≤ R) (hR2 : R ≤ q.R2)
    (hobjL : ∀ p ∈ P.obj.lt, p.1 ≤ P.m) (hobjV : ∀ p ∈ P.obj.vt, p.1 ≤ P.m)
    {lf : Leaf} (hok : checkLeaf P ext q lf = true) : P.obj.holds d L V := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hden, hrows⟩, he1⟩, he2⟩ := hok
  have hlo' : (P.lo.1 : ℝ) ≤ d * P.lo.2 := by
    have hpos : (0 : ℝ) < P.lo.2 := by exact_mod_cast hlod
    have := hseg.1
    rwa [div_le_iff₀ hpos] at this
  have hcomb := comb_valid hS (hα := P.hα) (hβ := P.hβ) hlod hlo' hH hext hI1 hR1 hR2 lf.rows hrows
  have hJ := joint_ineq hS
    (excess (fun i => covL P.md P.m ext i lf.rows) (tcoef P.obj.lt) lf.den q.I2)
    (excess (fun i => covV P.md P.m ext i lf.rows) (tcoef P.obj.vt) lf.den (min q.R2 q.I2))
  have hzV : ∀ i, min q.R2 q.I2 < i → V i = 0 := by
    intro i hi
    by_cases h : q.R2 < i
    · exact hS.V_zero i (by omega)
    · exact le_antisymm ((hS.contain i).trans (hS.L_zero i (by omega)).le) (hS.V_nonneg i)
  rw [excess_sum _ _ _ _ _ _ (fun i hi => hS.L_zero i (by omega)),
    excess_sum _ _ _ _ _ _ hzV] at hJ
  have hdenpos : (0 : ℝ) < (lf.den : ℝ) := by exact_mod_cast hden
  have eL : ∑ i ∈ Finset.range (P.m + 1), (((lf.den : ℤ) * tcoef P.obj.lt i : ℤ) : ℝ) * L i =
      (lf.den : ℝ) * lsum P.obj.lt L := by
    rw [← sum_tcoef L P.m _ hobjL, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
  have eV : ∑ i ∈ Finset.range (P.m + 1), (((lf.den : ℤ) * tcoef P.obj.vt i : ℤ) : ℝ) * V i =
      (lf.den : ℝ) * lsum P.obj.vt V := by
    rw [← sum_tcoef V P.m _ hobjV, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
  rw [eL,eV] at hJ
  have hend := affine_end (endOK_spec he1 hlod) (endOK_spec he2 hhid) hseg.1 hseg.2
  have hfin : (lf.den : ℝ) * (lsum P.obj.lt L + lsum P.obj.vt V) ≤
      (lf.den : ℝ) * ((P.obj.a : ℝ) * d + P.obj.b) := by
    unfold jointCost at hend
    push_cast at hend
    linarith only [hend,hJ,hcomb]
  exact le_of_mul_le_mul_left hfin hdenpos

theorem checkAlts_sound {P : Problem} (hS : Sys P.md P.m d L V I R) (hlod : 0 < P.lo.2)
    (hhid : 0 < P.hi.2) (hseg : P.inSeg d)
    (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ)
    (hbase : ∀ e ∈ P.base, e.holds d L V) {q : Rect}
    (hI1 : q.I1 ≤ I) (hI2 : I ≤ q.I2) (hR1 : q.R1 ≤ R) (hR2 : R ≤ q.R2)
    (hobjL : ∀ p ∈ P.obj.lt, p.1 ≤ P.m) (hobjV : ∀ p ∈ P.obj.vt, p.1 ≤ P.m) :
    ∀ (alts : List ERow) (lfs : List Leaf), checkAlts P q alts lfs = true →
      (∃ e ∈ alts, e.holds d L V) → P.obj.holds d L V := by
  intro alts
  induction alts with
  | nil => rintro lfs _ ⟨e, he, _⟩; simp at he
  | cons e es ih =>
    intro lfs hok hex
    cases lfs with
    | nil => simp [checkAlts] at hok
    | cons lf lfs =>
      simp only [checkAlts, Bool.and_eq_true] at hok
      obtain ⟨e', he', hh⟩ := hex
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · refine checkLeaf_sound hS hlod hhid hseg hH (ext := P.base ++ [e']) ?_ hI1 hI2 hR1 hR2
          hobjL hobjV hok.1
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hbase x hx
        · exact hh
      · exact ih lfs hok.2 ⟨e', he', hh⟩

theorem checkCell_sound {P : Problem} (hS : Sys P.md P.m d L V I R) (hlod : 0 < P.lo.2)
    (hhid : 0 < P.hi.2) (hseg : P.inSeg d)
    (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ)
    (hbase : ∀ e ∈ P.base, e.holds d L V) (halt : ∃ e ∈ P.alts, e.holds d L V)
    (hobjL : ∀ p ∈ P.obj.lt, p.1 ≤ P.m) (hobjV : ∀ p ∈ P.obj.vt, p.1 ≤ P.m)
    {c : Cell} (hok : checkCell P c = true) (hin : inRect I R c.q = true) :
    P.obj.holds d L V := by
  simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨⟨hI1, hI2⟩, hR1⟩, hR2⟩ := hin
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨_, hok⟩ := hok
  split at hok
  · exact checkLeaf_sound hS hlod hhid hseg hH hbase hI1 hI2 hR1 hR2 hobjL hobjV hok
  · exact checkAlts_sound hS hlod hhid hseg hH hbase hI1 hI2 hR1 hR2 hobjL hobjV _ _ hok halt

theorem anyRect_spec {I R : ℕ} {cells : List Cell} (h : anyRect I R cells = true) :
    ∃ c ∈ cells, inRect I R c.q = true := by
  induction cells with
  | nil => simp [anyRect] at h
  | cons c cs ih =>
    simp only [anyRect, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, by simp, h⟩
    · obtain ⟨c', hc', h'⟩ := ih h
      exact ⟨c', by simp [hc'], h'⟩

theorem coverR_spec {I : ℕ} {cells : List Cell} : ∀ K, coverR I cells K = true →
    ∀ R, R ≤ K → anyRect I R cells = true := by
  intro K
  induction K with
  | zero =>
    intro h R hR
    have : R = 0 := by omega
    subst this; exact h
  | succ K ih =>
    intro h R hR
    simp only [coverR, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge R (K + 1) with hlt | hge
    · exact ih h.2 R (by omega)
    · have : R = K + 1 := by omega
      subst this; exact h.1

theorem coverI_spec {m : ℕ} {cells : List Cell} : ∀ K, coverI m cells K = true →
    ∀ I R, I ≤ K → R ≤ I → R ≤ m - 1 → anyRect I R cells = true := by
  intro K
  induction K with
  | zero =>
    intro h I R hI hR _
    have h1 : I = 0 := by omega
    have h2 : R = 0 := by omega
    subst h1; subst h2
    exact h
  | succ K ih =>
    intro h I R hI hRI hRm
    simp only [coverI, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge I (K + 1) with hlt | hge
    · exact ih h.2 I R (by omega) hRI hRm
    · have : I = K + 1 := by omega
      subst this
      exact coverR_spec _ h.1 R (by omega)

theorem checkCells_spec {P : Problem} {cells : List Cell} (h : checkCells P cells = true) :
    ∀ c ∈ cells, checkCell P c = true := by
  induction cells with
  | nil => simp
  | cons a cs ih =>
    simp only [checkCells, Bool.and_eq_true] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

/-- **Soundness.** -/
theorem checkProblem_sound {P : Problem} {cells : List Cell}
    (hok : checkProblem P cells = true) (hlod : 0 < P.lo.2) (hhid : 0 < P.hi.2)
    (hS : Sys P.md P.m d L V I R) (hI : I ≤ P.m) (hRI : R ≤ I) (hRm : R ≤ P.m - 1)
    (hseg : P.inSeg d) (hH : 60 * Hfun d ≤ (P.hα : ℝ) * d + P.hβ)
    (hbase : ∀ e ∈ P.base, e.holds d L V) (halt : ∃ e ∈ P.alts, e.holds d L V) :
    P.obj.holds d L V := by
  simp only [checkProblem, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hoL, hoV⟩, hcells⟩, hcov⟩ := hok
  obtain ⟨c, hc, hin⟩ := anyRect_spec (coverI_spec P.m hcov I R hI hRI hRm)
  exact checkCell_sound hS hlod hhid hseg hH hbase halt (idxOK_spec hoL) (idxOK_spec hoV)
    (checkCells_spec hcells c hc) hin

end Comb

end Leanify.UpperStab
end
end

section
-- from `Leanify.UpperStab.Systems`
set_option autoImplicit false
noncomputable section

namespace Leanify.UpperStab

def segLo : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | 1 => (9, 25)
  | 2 => (23, 60)
  | 3 => (167, 400)
  | 4 => (59, 140)
  | 5 => (3, 7)
  | _ => (37, 84)

def segHi : ℕ → ℕ × ℕ
  | 0 => (9, 25)
  | 1 => (23, 60)
  | 2 => (2, 5)
  | 3 => (59, 140)
  | 4 => (3, 7)
  | 5 => (37, 84)
  | 6 => (17, 36)
  | _ => (4, 9)

/-- `840 E_k(d) = eS k * d + eI k` -/
def eS : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 840
  | 3 => 0
  | 4 => 840
  | 5 => 0
  | _ => 840

def eI : ℕ → ℤ
  | 0 => 70
  | 1 => 70
  | 2 => -252
  | 3 => 84
  | 4 => -270
  | 5 => 90
  | _ => -280

def hA : ℕ → ℤ
  | 0 => 20
  | 1 => 45
  | 2 => 45
  | 3 => 45
  | 4 => 45
  | _ => 66

def hB : ℕ → ℤ
  | 0 => 0
  | 1 => -9
  | 2 => -9
  | 3 => -9
  | 4 => -9
  | _ => -18

/-- `[(n,c), …, (0,c)]` -/
def ramp (c : ℤ) : ℕ → List (ℕ × ℤ)
  | 0 => [(0, c)]
  | n + 1 => (n + 1, c) :: ramp c n

/-- `[(n,c), …, (1,c)]` -/
def ramp1 (c : ℤ) : ℕ → List (ℕ × ℤ)
  | 0 => []
  | n + 1 => (n + 1, c) :: ramp1 c n

theorem lsum_ramp (c : ℤ) (X : ℕ → ℝ) (n : ℕ) :
    lsum (ramp c n) X = (c : ℝ) * ∑ i ∈ Finset.range (n + 1), X i := by
  induction n with
  | zero => simp [ramp]
  | succ n ih => rw [ramp, lsum_cons, ih, Finset.sum_range_succ _ (n + 1)]; ring

theorem lsum_ramp1 (c : ℤ) (X : ℕ → ℝ) (n : ℕ) :
    lsum (ramp1 c n) X = (c : ℝ) * ∑ i ∈ Finset.range n, X (i + 1) := by
  induction n with
  | zero => simp [ramp1]
  | succ n ih => rw [ramp1, lsum_cons, ih, Finset.sum_range_succ]; ring


/-- SHORT rows for a target in `pG`, `p = m + 1`: `V 0 ≤ d - 1/(2p)`, `L 0 + V 0 ≤ 2d - 1/p`. -/
def shortR (m : ℕ) : ERow := ⟨[], [(0, 2 * ((m : ℤ) + 1))], 2 * ((m : ℤ) + 1), -1⟩
def shortH (m : ℕ) : ERow :=
  ⟨[(0, (m : ℤ) + 1)], [(0, (m : ℤ) + 1)], 2 * ((m : ℤ) + 1), -1⟩

/-- WHOLE, branch `g`, actual layers of a kernel of order `p = m + 1`. -/
def wholeDirect (m : ℕ) : ℕ → ERow
  | 0 => ⟨ramp 3 m, [], (m : ℤ) + 1, 0⟩
  | 1 => ⟨ramp 20 m, [(0, 3 * ((m : ℤ) + 1))], 15 * ((m : ℤ) + 1), -(3 * ((m : ℤ) + 1))⟩
  | _ => ⟨ramp 10 m, [(0, 3 * ((m : ℤ) + 1))], 11 * ((m : ℤ) + 1), -(3 * ((m : ℤ) + 1))⟩

/-- WHOLE, branch `g`, on the `N`-grid for kernel orders `p - 1 ≥ m0`; `K = N (m0 + 1)`. -/
def wholeGrid (N m0 : ℕ) : ℕ → ERow
  | 0 => ⟨ramp1 (3 * m0) N, [], (N : ℤ) * (m0 + 1), 0⟩
  | 1 => ⟨ramp1 (20 * m0) N, [(0, 3 * ((N : ℤ) * (m0 + 1)))], 15 * ((N : ℤ) * (m0 + 1)),
      -(3 * ((N : ℤ) * (m0 + 1)))⟩
  | _ => ⟨ramp1 (10 * m0) N, [(0, 3 * ((N : ℤ) * (m0 + 1)))], 11 * ((N : ℤ) * (m0 + 1)),
      -(3 * ((N : ℤ) * (m0 + 1)))⟩





/-- The WHOLE bound, as in `Leanify.UpperStab.wholeBound` (kept Mathlib-only here). -/
def wholeB (d v : ℝ) : ℝ :=
  max (d / 3) (max (3 * d / 4 - 3 / 20 - 3 * v / 20) (11 * d / 10 - 3 / 10 - 3 * v / 10))





theorem whole_alt {S v d c : ℝ} (hc : 0 ≤ c) (h : S ≤ c * wholeB d v) :
    3 * S ≤ c * d ∨ 20 * S + 3 * c * v ≤ 15 * c * d - 3 * c ∨
      10 * S + 3 * c * v ≤ 11 * c * d - 3 * c := by
  unfold wholeB at h
  rcases max_cases (d / 3) (max (3 * d / 4 - 3 / 20 - 3 * v / 20)
    (11 * d / 10 - 3 / 10 - 3 * v / 10)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; left; nlinarith
  · rw [h1] at h
    rcases max_cases (3 * d / 4 - 3 / 20 - 3 * v / 20) (11 * d / 10 - 3 / 10 - 3 * v / 10) with
      ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2] at h; right; left; nlinarith
    · rw [h2] at h; right; right; nlinarith



end Leanify.UpperStab
end
end
