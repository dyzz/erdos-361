module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Std.Data.HashMap

@[expose] public section


/-! # W8LOW: exact checker for Lemma 8.157 (`w8check.py`) — definitions

Lemma 8.157 (windows revision, `parts/s8.8.txt:94–122`) ends with a finite check: for the four target orbits
`(n,c) ∈ {(24,12),(25,5),(27,3),(27,9)}`, `k ∈ {4,5}`, every pair of an active-class set `A` and a half-full set `Z`
of `ℤ/n` admissible in the lemma carries a nonnegative rational combination of the constraint rows dominating
`∑_{i∈A} f_i - nB`.

* `Hyp` states the constraint rows *semantically* on `ZMod n` (what the model analysis supplies).
* A certificate is a list of row *descriptors* with integer multipliers; `rowForm` re-derives each row (with its
  guard) from the descriptor and the actual `(A,Z)`, so nothing about the external enumeration or row indexing is
  trusted.
* Completeness of the enumeration: a pruned search over all `(A,Z)`, every leaf being mapped by a unit fixing `c`
  to a certificate table entry (`Sound.lean` proves both parts).

Everything here is computable; the data are whitespace-separated naturals in string literals (`Data*.lean`). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

/-- `b_i`: `x` at the zero class, `w_i` elsewhere. -/
def bv {n : ℕ} (x : ℝ) (w : ZMod n → ℝ) (i : ZMod n) : ℝ := if i = 0 then x else w i

/-- The constraint rows of Lemma 8.157 (paper s8.8.txt:97–120), semantically on `ZMod n`.
`h = 1/d`, `x = a/d`, `B = bound/d`, `w` the normalised arrival times, `u = θ/d` on `Z`, `f = φ/d` on `A`. -/
structure Hyp (n : ℕ) (c : ZMod n) (k : ℕ) (A Z : Finset (ZMod n)) (h x B : ℝ)
    (w u f : ZMod n → ℝ) : Prop where
  h_nn : 0 ≤ h
  x_nn : 0 ≤ x
  B_nn : 0 ≤ B
  w_nn : ∀ i, 0 ≤ w i
  u_nn : ∀ i, 0 ≤ u i
  f_nn : ∀ i, 0 ≤ f i
  w0 : w 0 = 0
  b0 : (k : ℝ) ≤ h
  b1 : h ≤ k + 1
  b2 : 1 ≤ ((k : ℝ) + 3) * B
  b3 : (k : ℝ) + 1 - h ≤ ((k : ℝ) + 1) * B
  b4 : h ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * B
  b5 : 1 ≤ (n : ℝ) * B
  b6 : 12 - h ≤ 54 * B
  sub : ∀ i j, w (i + j) ≤ w i + w j
  ul : ∀ z ∈ Z, u z ≤ 1
  ub : ∀ z ∈ Z, 2 * bv x w z + x ≤ 2 * u z
  uz : ∀ z ∈ Z, ∀ z' ∈ Z, h + x ≤ u z + u z' + w (c - z - z')
  ua : ∀ z ∈ Z, ∀ j ∈ A, z + j ∉ Z → 1 ≤ u z + bv x w j
  ba : ∀ i ∈ A, i ≠ 0 → x ≤ w i
  bo : ∀ i, i ∉ A → i ≠ 0 → 1 ≤ w i
  f1 : ∀ i ∈ A, f i + bv x w i ≤ 1
  f2 : ∀ i ∈ A, 4 * f i + 2 * bv x w i + 2 * (if i ∈ Z then u i else 1) ≤ 4 + x
  f3 : ∀ i ∈ A, ∀ j ∈ A, ∀ z ∈ Z, ∀ l : List (ZMod n), l.length + 3 = k → (∀ a ∈ l, a ∈ A) →
    i + j + z + l.sum = c → 2 * f i + f j ≤ 1

/-! ## Linear forms -/

inductive Var
  | h | x | B
  | w (i : ℕ)
  | u (i : ℕ)
  | f (i : ℕ)
  | one
deriving DecidableEq, Repr


/-- A linear form `∑ c v`; a row means `form ≤ 0`. -/
abbrev Form := List (ℤ × Var)

/-- `b_i` as a variable (`i < n`). -/
def bvar (i : ℕ) : Var := if i = 0 then .x else .w i

/-- `u_i` if `i ∈ Z`, else the constant `1`. -/
def uvar' (Z : List ℕ) (i : ℕ) : Var := if i ∈ Z then .u i else .one

/-- Row descriptors (python `w8check.rows`, in semantic form). -/
inductive Desc
  | bud (i : ℕ)
  | sub (i j : ℕ)
  | ul (z : ℕ)
  | ub (z : ℕ)
  | uz (z z' : ℕ)
  | ua (z j : ℕ)
  | ba (i : ℕ)
  | bo (i : ℕ)
  | f1 (i : ℕ)
  | f2 (i : ℕ)
  | f3 (i j z : ℕ) (l : List ℕ)
deriving Repr

/-- The budget rows (`k ≤ h`, …). -/
def budForm (n k : ℕ) : ℕ → Option Form
  | 0 => some [((k : ℤ), .one), (-1, .h)]
  | 1 => some [(1, .h), (-((k : ℤ) + 1), .one)]
  | 2 => some [(1, .one), (-((k : ℤ) + 3), .B)]
  | 3 => some [((k : ℤ) + 1, .one), (-1, .h), (-((k : ℤ) + 1), .B)]
  | 4 => some [(1, .h), (-(((k : ℤ) + 1) * ((k : ℤ) + 2)), .B)]
  | 5 => some [(1, .one), (-(n : ℤ), .B)]
  | 6 => some [(12, .one), (-54, .B), (-1, .h)]
  | _ => none

/-- The row of a descriptor, if its guard holds for `(A,Z)` (lists of naturals `< n`). -/
def rowForm (n c k : ℕ) (A Z : List ℕ) : Desc → Option Form
  | .bud i => budForm n k i
  | .sub i j => if i < n ∧ j < n then some [(1, .w ((i + j) % n)), (-1, .w i), (-1, .w j)] else none
  | .ul z => if z ∈ Z then some [(1, .u z), (-1, .one)] else none
  | .ub z => if z ∈ Z then some [(2, bvar z), (1, .x), (-2, .u z)] else none
  | .uz z z' => if z ∈ Z ∧ z' ∈ Z then
      some [(1, .h), (1, .x), (-1, .u z), (-1, .u z'), (-1, .w ((c + n - z + n - z') % n))] else none
  | .ua z j => if z ∈ Z ∧ j ∈ A ∧ (z + j) % n ∉ Z then some [(1, .one), (-1, .u z), (-1, bvar j)] else none
  | .ba i => if i ∈ A ∧ i ≠ 0 then some [(1, .x), (-1, .w i)] else none
  | .bo i => if i < n ∧ i ∉ A ∧ i ≠ 0 then some [(1, .one), (-1, .w i)] else none
  | .f1 i => if i ∈ A then some [(1, .f i), (1, bvar i), (-1, .one)] else none
  | .f2 i => if i ∈ A then some [(4, .f i), (2, bvar i), (2, uvar' Z i), (-4, .one), (-1, .x)] else none
  | .f3 i j z l => if i ∈ A ∧ j ∈ A ∧ z ∈ Z ∧ l.length + 3 = k ∧ (∀ a ∈ l, a ∈ A) ∧
        (i + j + z + l.sum) % n = c % n then some [(2, .f i), (1, .f j), (-1, .one)] else none

/-- The goal `∑_{i∈A} f_i - nB`. -/
def goalForm (n : ℕ) (A : List ℕ) : Form := (A.map fun i => ((1 : ℤ), Var.f i)) ++ [(-(n : ℤ), .B)]

def Form.smul (m : ℤ) (F : Form) : Form := F.map fun t => (m * t.1, t.2)

/-- An injective numeric key of a variable (fast comparison). -/
def Var.key : Var → ℕ
  | .h => 0
  | .x => 1
  | .B => 2
  | .one => 3
  | .w i => 4 + 3 * i
  | .u i => 5 + 3 * i
  | .f i => 6 + 3 * i

/-- Insert a term, merging equal variables. -/
def insertTerm (t : ℤ × Var) : Form → Form
  | [] => [t]
  | s :: L => if s.2.key == t.2.key then
      if s.1 + t.1 = 0 then L else (s.1 + t.1, s.2) :: L
    else s :: insertTerm t L

def combine (L : Form) : Form := L.foldl (fun acc t => insertTerm t acc) []

/-- One certificate: `k`, the sets (sorted lists), the common denominator `D` and the rows with multipliers. -/
structure Entry where
  k : ℕ
  A : List ℕ
  Z : List ℕ
  D : ℕ
  rows : List (ℕ × Desc)

/-- All scaled rows, or `none` if some guard fails. -/
def scaledRows (n c : ℕ) (E : Entry) : Option Form :=
  E.rows.foldr (fun r acc => match rowForm n c E.k E.A E.Z r.2, acc with
    | some F, some G => some (Form.smul (r.1 : ℤ) F ++ G)
    | _, _ => none) (some [])

/-- The certificate check of one entry. -/
def checkEntry (n c : ℕ) (E : Entry) : Bool :=
  decide (0 < E.D) && E.A.Nodup && decide (∀ a ∈ E.A, a < n) && decide (∀ z ∈ E.Z, z < n) &&
  match scaledRows n c E with
  | none => false
  | some F => (combine (F ++ Form.smul (-(E.D : ℤ)) (goalForm n E.A))).all fun t => decide (0 ≤ t.1)

/-! ## Parsing the data strings -/

def tokStep (st : Option ℕ × List ℕ) (ch : Char) : Option ℕ × List ℕ :=
  if ch.isDigit then (some (st.1.getD 0 * 10 + (ch.toNat - 48)), st.2)
  else match st.1 with
    | some v => (none, v :: st.2)
    | none => st

def tokens (s : String) : List ℕ :=
  let st := s.toList.foldl tokStep (none, [])
  (match st.1 with | some v => v :: st.2 | none => st.2).reverse

/-- Read one descriptor (tag and its arguments). -/
def readDesc : List ℕ → Option (Desc × List ℕ)
  | 0 :: i :: r => some (.bud i, r)
  | 1 :: i :: j :: r => some (.sub i j, r)
  | 2 :: z :: r => some (.ul z, r)
  | 3 :: z :: r => some (.ub z, r)
  | 4 :: z :: z' :: r => some (.uz z z', r)
  | 5 :: z :: j :: r => some (.ua z j, r)
  | 6 :: i :: r => some (.ba i, r)
  | 7 :: i :: r => some (.bo i, r)
  | 8 :: i :: r => some (.f1 i, r)
  | 9 :: i :: r => some (.f2 i, r)
  | 10 :: i :: j :: z :: m :: r => some (.f3 i j z (r.take m), r.drop m)
  | _ => none

def readRows : ℕ → List ℕ → Option (List (ℕ × Desc) × List ℕ)
  | 0, r => some ([], r)
  | m + 1, mult :: r => match readDesc r with
    | some (d, r') => match readRows m r' with
      | some (L, r'') => some ((mult, d) :: L, r'')
      | none => none
    | none => none
  | _ + 1, [] => none

def readEntry : List ℕ → Option (Entry × List ℕ)
  | k :: na :: r =>
    let A := r.take na
    match r.drop na with
    | nz :: r1 =>
      let Z := r1.take nz
      match r1.drop nz with
      | D :: m :: r2 => match readRows m r2 with
        | some (rows, r3) => some (⟨k, A, Z, D, rows⟩, r3)
        | none => none
      | _ => none
    | _ => none
  | _ => none

def readEntries : ℕ → List ℕ → List Entry
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, r => match readEntry r with
    | some (E, r') => E :: readEntries fuel r'
    | none => []

def parse (s : String) : List Entry := let t := tokens s; readEntries t.length t

/-! ## The search over all `(A,Z)` -/

inductive St
  | out | inA | inZ
deriving DecidableEq, Repr

/-- Generic pruned search: `search allowed prune leaf m p` explores `m` more elements after the prefix `p`. -/
def search (allowed : ℕ → List St) (prune : List St → Bool) (leaf : List St → Bool) :
    ℕ → List St → Bool
  | 0, p => leaf p
  | m + 1, p => (allowed p.length).all fun s => prune (p ++ [s]) || search allowed prune leaf m (p ++ [s])

/-- Indices of the prefix with a state satisfying `P`. -/
def idxsGo (P : St → Bool) : List St → ℕ → List ℕ
  | [], _ => []
  | s :: p, i => if P s then i :: idxsGo P p (i + 1) else idxsGo P p (i + 1)

def idxs (P : St → Bool) (p : List St) : List ℕ := idxsGo P p 0

def isIn (s : St) : Bool := s != .out
def isZ (s : St) : Bool := s == .inZ

/-- The triple `z1 < z2 < z3` (the three least elements of `Z`) is forced. -/
def allowed (t : ℕ × ℕ × ℕ) (i : ℕ) : List St :=
  if i = t.1 ∨ i = t.2.1 ∨ i = t.2.2 then [.inZ]
  else if i = 0 then [.inA]
  else if i < t.2.2 then [.out, .inA]
  else [.out, .inA, .inZ]

def triple (t : ℕ × ℕ × ℕ) : List ℕ := [t.1, t.2.1, t.2.2]

/-- Partial sets of a prefix (with `0` and the forced triple). -/
def pA (t : ℕ × ℕ × ℕ) (p : List St) : List ℕ := 0 :: triple t ++ idxs isIn p
def pZ (t : ℕ × ℕ × ℕ) (p : List St) : List ℕ := triple t ++ idxs isZ p

/-- Unverified fast finder of a violation `z + a + z' + a' ≡ c` (bitmask sumset). -/
def findViol (n c : ℕ) (Z A : List ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let S : List ℕ := Z.flatMap fun z => A.map fun a => (z + a) % n
  let mask : ℕ := S.foldl (fun m s => m ||| (1 <<< s)) 0
  match S.find? (fun s => (mask >>> ((c + n - s) % n)) % 2 == 1) with
  | none => none
  | some s =>
    let s' := (c + n - s) % n
    let dec (x : ℕ) : Option (ℕ × ℕ) :=
      (Z.flatMap fun z => A.map fun a => (z, a)).find? fun q => (q.1 + q.2) % n == x
    match dec s, dec s' with
    | some (z, a), some (z', a') => some (z, a, z', a')
    | _, _ => none

/-- Prune: a *verified* violation among the decided elements. -/
def prune (n c : ℕ) (t : ℕ × ℕ × ℕ) (p : List St) : Bool :=
  match findViol n c (pZ t p) (pA t p) with
  | none => false
  | some (z, a, z', a') => decide (z ∈ pZ t p ∧ a ∈ pA t p ∧ z' ∈ pZ t p ∧ a' ∈ pA t p ∧
      (z + a + z' + a') % n = c % n)

/-- Unverified finder of `z + z' + a1 + a2 + a3 ≡ c` (the `k = 5` avoidance). -/
def findViol5 (n c : ℕ) (Z A : List ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  -- Zero is impossible in a forbidden triple once the pair test has passed.
  -- One modular complement determines the last class. The caller rechecks it.
  let T := A.filter (· != 0)
  Z.findSome? fun z => Z.findSome? fun z' => T.findSome? fun i => T.findSome? fun j =>
    let r := (c + 4*n - (z+z'+i+j)) % n
    if T.contains r then some (z,z',i,j,r) else none

/-- A verified witness that `c ∈ 2Z + 3A`. -/
def viol5 (n c : ℕ) (Z A : List ℕ) : Bool :=
  match findViol5 n c Z A with
  | none => false
  | some (z, z', a1, a2, a3) => decide (z ∈ Z ∧ z' ∈ Z ∧ a1 ∈ A ∧ a2 ∈ A ∧ a3 ∈ A ∧
      (z + z' + a1 + a2 + a3) % n = c % n)

def gcdList (n : ℕ) (A : List ℕ) : ℕ := A.foldl Nat.gcd n

/-- The conditions of the lemma for `k` (as far as they are checked at a leaf); `false` = provably violated. -/
def condOK (n c k : ℕ) (A Z : List ℕ) : Bool :=
  decide (2 * n / (k + 3) ≤ A.length) && gcdList n A == 1 && !(k == 5 && viol5 n c Z A)

def unitsFix (n c : ℕ) : List ℕ :=
  (List.range n).filter fun u => Nat.gcd u n == 1 && (u * c) % n == c % n

def mapSort (n u : ℕ) (L : List ℕ) : List ℕ := (L.map fun a => (u * a) % n).mergeSort

/-- Lookup table; any implementation is fine since the found entry is compared afterwards. -/
abbrev Table := Std.HashMap (ℕ × List ℕ × List ℕ) Entry

def mkTable (L : List Entry) : Table := L.foldl (fun m E => m.insert (E.k, E.A, E.Z) E) {}

/-- Some unit image of `(A,Z)` is a table entry (keys compared exactly). -/
def covered (T : Table) (n c k : ℕ) (A Z : List ℕ) : Bool :=
  (unitsFix n c).any fun u =>
    match T.get? (k, mapSort n u A, mapSort n u Z) with
    | none => false
    | some E => E.k == k && E.A == mapSort n u A && E.Z == mapSort n u Z

def leaf (T : Table) (n c : ℕ) (p : List St) : Bool :=
  let A := idxs isIn p
  let Z := idxs isZ p
  [4, 5].all fun k => !condOK n c k A Z || covered T n c k A Z

def triples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b => (List.range n).filterMap fun d =>
    if a < b ∧ b < d then some (a, b, d) else none

/-- The whole check of one target orbit `(n,c)`. -/
def checkGroup (n c : ℕ) (L : List Entry) : Bool :=
  L.all (checkEntry n c) &&
  let T := mkTable L
  (triples n).all fun t => search (allowed t) (prune n c t) (leaf T n c) n []

end Shortcut.W8LOW.W8
