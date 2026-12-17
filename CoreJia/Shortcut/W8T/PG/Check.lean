module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Check.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.Row

@[expose] public section


/-! # Part G: the finite check of G62.19 (program only; soundness in `CheckSound`).

Port of `g62sym.py` (all half-class sets `Z`, no unit-symmetry reduction).
Elements of `ZMod n` are represented by naturals `< n`.

* `Row = (den, nums)`: a vertex `π` of the symmetric subadditive polytope, `π i = nums[i]/den`.
* screening (integers, scaled by `2010·den`): for every vertex row and every corner `(h*,x,v)`
  (`h* = 220/67`, 4 corners; the other `h` are dominated because rows are nonnegative with `Σπ ≤ n/2`),
  a branch-and-bound over the orbits `{i, c-z-i}` finds all `(K,L)` whose screening value is positive;
  at every such leaf a certificate is searched (untrusted) and verified (`verify`, trusted, rationals,
  12 corners `h ∈ {3, 220/67, 252/73}`).
-/

set_option autoImplicit false

namespace Shortcut.W8T.PG.Chk

/-- `[i ∈ l]` as a rational -/
def ind (l : List ℕ) (i : ℕ) : ℚ := if l.contains i then 1 else 0

/-- `∑_{i<n} f i` -/
def sumR (n : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range n).map f).sum

def Dset (n c : ℕ) (Z : List ℕ) : List ℕ :=
  (List.range n).filter fun y => !(Z.any fun a => Z.any fun a' => (a + a' + y) % n == c)


def bad (n c : ℕ) (Z : List ℕ) (k l : ℕ) : Bool := Z.any fun a => (a + k + l) % n == c

def badL (n c : ℕ) (Z K L : List ℕ) : Bool := K.any fun k => L.any fun l => bad n c Z k l

/-- the partner `c - z - i` -/
def pj (n c z i : ℕ) : ℕ := (c + 2*n - z - i) % n

/-- codes: 0 = outside `L`, 1 = in `L \ K`, 2 = in `K` -/
def kp (i j a b : ℕ) : List ℕ := (if a = 2 then [i] else []) ++ (if j ≠ i ∧ b = 2 then [j] else [])
def lp (i j a b : ℕ) : List ℕ := (if 1 ≤ a then [i] else []) ++ (if j ≠ i ∧ 1 ≤ b then [j] else [])

def codes (i j : ℕ) : List (ℕ × ℕ) :=
  if i = j then [(0,0),(1,0),(2,0)]
  else [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

def optOK (n c : ℕ) (Z D : List ℕ) (i j a b : ℕ) : Bool :=
  (lp i j a b).all (fun y => D.contains y) &&
  ([i, j].all fun y => !Z.contains y || (kp i j a b).contains y) &&
  !badL n c Z (kp i j a b) (lp i j a b)

def reps (n c z : ℕ) : List ℕ := (List.range n).filter fun i => i ≤ pj n c z i

def opts (n c z : ℕ) (Z D : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (codes i (pj n c z i)).filter fun ab => optOK n c Z D i (pj n c z i) ab.1 ab.2

/-! ## certificates (rationals) -/

structure Corner where
  h : ℚ
  x : ℚ
  v : ℚ

def corners : List Corner :=
  [3, 220/67, 252/73].flatMap fun h =>
    [⟨h, 0, 0⟩, ⟨h, 0, 1⟩, ⟨h, 1/5, 0⟩, ⟨h, 1/5, 7/10⟩]

/-- `c0 + ch h + cx x + cv v - 6 n max(12/67, 1-h/4)` -/
def lin4 (n : ℕ) (c0 ch cx cv : ℚ) (k : Corner) : ℚ :=
  c0 + ch * k.h + cx * k.x + cv * k.v - 6 * n * max (12/67) (1 - k.h/4)

/-- certificate: copies of `b_i` estimated by `Yπ_i` (pc), by `W` (wc), by `x` (xc); bonus copies
`v_y ≤ 1-x/2-b_y` (r) and special copies `v_y ≤ 1-x/2-h/m` (sp). -/
structure Cert where
  pc : Array ℕ
  wc : Array ℕ
  xc : Array ℕ
  r : Array ℕ
  sp : Array ℕ

def gN (l : Array ℕ) (i : ℕ) : ℕ := l.getD i 0

def gL (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def aK (K L : List ℕ) (i : ℕ) : ℕ := (if K.contains i then 1 else 0) + (if L.contains i then 2 else 0)

def inH (n c z : ℕ) (K L : List ℕ) (i : ℕ) : Bool := K.any fun k => L.any fun l => (z + k + l + i) % n == c

def minRow (tab : List Row) (f : Row → ℚ) : ℚ :=
  match tab with
  | [] => 0
  | p :: ps => ps.foldl (fun m q => min m (f q)) (f p)

def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

/-- `Σ pc_i π_i` at a row -/
def rowDot (n : ℕ) (pc : Array ℕ) (p : Row) : ℚ := (sumZ n (fun i => (gN pc i : ℤ) * p.2.getD i 0) : ℚ) / (p.1 : ℚ)

def certM (n : ℕ) (tab : List Row) (ce : Cert) : ℚ := minRow tab (rowDot n ce.pc)

def certVal (n m : ℕ) (Z D K L : List ℕ) (ce : Cert) (M : ℚ) (k : Corner) : ℚ :=
  let kk := sumR n (ind K)
  let ll := sumR n (ind L)
  let t := sumR n (ind Z)
  let dd := sumR n (ind D)
  let R := sumR n fun i => (gN ce.r i : ℚ)
  let S := sumR n fun i => (gN ce.sp i : ℚ)
  let Q := sumR n fun i => (gN ce.wc i : ℚ)
  let J := sumR n fun i => (gN ce.xc i : ℚ)
  lin4 n (kk + 2*ll + R + S + 2*M + 3*Q) (-(S/m) - M - Q)
    ((8*ll + dd)/6 - (R+S)/2 - M - Q - J) (3*t - R - S - 2*M - Q) k

def verify (n c m : ℕ) (Z D : List ℕ) (z : ℕ) (tab : List Row) (K L : List ℕ) (ce : Cert) : Bool :=
  (List.range n).all (fun i => gN ce.pc i + gN ce.wc i + gN ce.xc i == aK K L i + gN ce.r i) &&
  (List.range n).all (fun i => gN ce.wc i == 0 || inH n c z K L i) &&
  (List.range n).all (fun i => decide (gN ce.r i + gN ce.sp i ≤ (if Z.contains i then 3 else 0))) &&
  (List.range n).all (fun i => gN ce.sp i == 0 || (m * i) % n == c) &&
  (let M := certM n tab ce
   corners.all (fun k => decide (certVal n m Z D K L ce M k ≤ 0)))

/-! ## certificate search (untrusted, after g62sym.py `price`) -/

def setL (l : List ℕ) (i v : ℕ) : List ℕ := l.set i v

def shiftCert (n : ℕ) (cc a b : List ℕ) : Cert :=
  { pc := (Array.range n).map fun i => if i = 0 then 0 else gL b i
    wc := (Array.range n).map fun i => gL a i - gL b i
    xc := (Array.range n).map fun i => gL cc i - gL a i + (if i = 0 then gL b 0 else 0)
    r := #[]
    sp := #[] }

def seqs : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (seqs k).flatMap fun s => [0,1,2,3].map fun r => s ++ [r]

def sequence (size : ℕ) : List (List ℕ) :=
  [List.replicate size 1, List.replicate size 2, List.replicate size 3] ++ seqs size

def shiftCerts (n c : ℕ) (z : ℕ) (tab : List Row) (K L : List ℕ) : List Cert :=
  let cc : List ℕ := (List.range n).map (aK K L)
  let key (p : Row) : ℚ := (L.map fun i => (gL cc i : ℚ) * rowVal p i).sum
  let p : Row := match tab with
    | [] => (1, #[])
    | p0 :: ps => ps.foldl (fun best q => if key q < key best then q else best) p0
  let T := L.filter (fun i => inH n c z K L i)
  let U := L.filter (fun i => !inH n c z K L i && i ≠ 0)
  let Ds : List (List ℕ) := [U.filter (fun i => rowVal p i = 0), [], U.filter (fun i => 7 * rowVal p i < 1)]
  Ds.flatMap fun D =>
    let a := D.foldl (fun a i => setL a i 0) cc
    let Es : List (List ℕ) := [T.filter (fun i => 3 * rowVal p i < 1), T, T.filter (fun i => 4 * rowVal p i < 1)]
    Es.flatMap fun E => [3,2,1].map fun j =>
      let b := E.foldl (fun b i => setL b i (gL a i - j)) a
      shiftCert n cc a b

def bonusCert (n : ℕ) (cc : List ℕ) (U : List ℕ) (spc : Option ℕ) (take : List ℕ) : Cert :=
  let tk : List ℕ := (List.range n).map fun i =>
    match (U.zip take).find? (fun e => e.1 = i) with
    | some e => e.2
    | none => 0
  let rr := (Array.range n).map fun i => if spc = some i then 0 else gL tk i
  let ss := (Array.range n).map fun i => if spc = some i then gL tk i else 0
  { pc := (Array.range n).map fun i => if i = 0 then 0 else gL cc i + gN rr i
    wc := #[]
    xc := (Array.range n).map fun i => if i = 0 then gL cc 0 + gN rr 0 else 0
    r := rr
    sp := ss }

/-- untrusted fast search in the bonus mode (`|Z| ≥ 3`): per-row bases are precomputed -/
def bonusFind (n c m : ℕ) (Z D : List ℕ) (tab : List Row) (K L : List ℕ) : Option Cert :=
  let cc : List ℕ := (List.range n).map (aK K L)
  let U := Z.filter (· ≠ 0)
  let kk := sumR n (ind K)
  let ll := sumR n (ind L)
  let t := sumR n (ind Z)
  let dd := sumR n (ind D)
  let J : ℚ := (gL cc 0 : ℚ)
  let rows : List (ℚ × ℤ × List ℤ) := tab.map fun p =>
    ((p.1 : ℚ), sumZ n (fun i => if i = 0 then 0 else (gL cc i : ℤ) * p.2.getD i 0),
      U.map fun y => p.2.getD y 0)
  let specials : List (Option ℕ) := none :: (U.filter (fun i => (m*i) % n = c)).map some
  let good (spc : Option ℕ) (take : List ℕ) : Bool :=
    let w : List ℤ := (U.zip take).map fun e => if spc = some e.1 then 0 else (e.2 : ℤ)
    let M : ℚ := match rows.map (fun r => ((r.2.1 + (List.zipWith (· * ·) w r.2.2).sum : ℤ) : ℚ) / r.1) with
      | [] => 0
      | v :: vs => vs.foldl min v
    let S : ℚ := ((U.zip take).map fun e => if spc = some e.1 then (e.2 : ℚ) else 0).sum
    let R : ℚ := ((U.zip take).map fun e => if spc = some e.1 then 0 else (e.2 : ℚ)).sum
    corners.all fun k => decide (lin4 n (kk + 2*ll + R + S + 2*M) (-(S/m) - M)
      ((8*ll + dd)/6 - (R+S)/2 - M - J) (3*t - R - S - 2*M) k ≤ 0)
  (specials.flatMap fun spc => (sequence U.length).map fun take => (spc, take)).findSome? fun st =>
    if good st.1 st.2 then some (bonusCert n cc U st.1 st.2) else none

def priceOK (n c m : ℕ) (Z D : List ℕ) (z : ℕ) (tab : List Row) (K L : List ℕ) : Bool :=
  if Z.length ≤ 2 then (shiftCerts n c z tab K L).any fun ce => verify n c m Z D z tab K L ce
  else match bonusFind n c m Z D tab K L with
    | some ce => verify n c m Z D z tab K L ce
    | none => false

/-! ## screening (integers scaled by `2010·den`) -/

def dfs (n c : ℕ) (Z : List ℕ) (leaf : List ℕ → List ℕ → Bool) :
    List (List (ℤ × List ℕ × List ℕ)) → ℤ → List ℕ → List ℕ → Bool
  | [], _, K, L => leaf K L
  | o :: rest, r, K, L => o.all fun e =>
      decide (r ≤ e.1) || badL n c Z e.2.1 L || badL n c Z K e.2.2 ||
      dfs n c Z leaf rest (r - e.1) (K ++ e.2.1) (L ++ e.2.2)

def maxL (l : List ℤ) : ℤ :=
  match l with
  | [] => 0
  | s :: ss => ss.foldl max s

/-- a corner `(h*, X/2010, V/2010)` -/
structure ICorner where
  X : ℤ
  V : ℤ


/-- `2010·den·(1 - β_i)` with `β_0 = x`, `β_i = Yπ_i` (`h = h* = 6600/2010`) -/
def fI (den : ℤ) (nums : Array ℤ) (k : ICorner) (i : ℕ) : ℤ :=
  2010 * den - (if i = 0 then k.X * den else (6600 + k.X - 4020 + 2 * k.V) * nums.getD i 0)

def gI (den : ℤ) (nums : Array ℤ) (k : ICorner) (i : ℕ) : ℤ :=
  2 * fI den nums k i + (4 * k.X / 3) * den

def scI (fa ga : Array ℤ) (y a : ℕ) : ℤ :=
  if a = 2 then fa.getD y 0 + ga.getD y 0 else if a = 1 then ga.getD y 0 else 0

def scoreI (fa ga : Array ℤ) (i j a b : ℕ) : ℤ :=
  scI fa ga i a + (if j ≠ i then scI fa ga j b else 0)

/-- orbit data per `z`: `(i, j, [(a, b, K-part, L-part)])` -/
def orbs (n c z : ℕ) (Z D : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ × List ℕ)) :=
  (reps n c z).map fun i =>
    let j := pj n c z i
    (i, j, (opts n c z Z D i).map fun ab => (ab.1, ab.2, kp i j ab.1 ab.2, lp i j ab.1 ab.2))

def constI (n : ℕ) (Z D : List ℕ) (den : ℤ) (k : ICorner) : ℤ :=
  den * ((((List.range n).filter (fun i => D.contains i)).length : ℤ) * (k.X / 6) +
    3 * (((List.range n).filter (fun i => Z.contains i)).length : ℤ) * k.V - 6 * n * 360)

def screen1 (n c m : ℕ) (Z D : List ℕ) (z : ℕ) (tab : List Row)
    (ob : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ × List ℕ))) (p : Row) (k : ICorner) : Bool :=
  let den : ℤ := p.1
  let nums : Array ℤ := p.2
  let fa : Array ℤ := (Array.range n).map (fI den nums k)
  let ga : Array ℤ := (Array.range n).map (gI den nums k)
  let os := ob.map fun o => o.2.2.map fun e => (scoreI fa ga o.1 o.2.1 e.1 e.2.1, e.2.2.1, e.2.2.2)
  let tops := os.map fun o => maxL (o.map (·.1))
  let r := constI n Z D den k + tops.sum
  decide (r ≤ 0) ||
    dfs n c Z (priceOK n c m Z D z tab)
      ((os.zip tops).map fun ot => ot.1.map fun e => (ot.2 - e.1, e.2)) r [] []

/-- rows are positive-denominator, nonnegative, with `Σ π ≤ n/2` -/
def rowOK (n : ℕ) (p : Row) : Bool :=
  decide (0 < p.1) && (List.range n).all (fun i => decide (0 ≤ p.2.getD i 0)) &&
    decide (2 * sumZ n (fun i => p.2.getD i 0) ≤ n * (p.1 : ℤ))


def tabsOK (n : ℕ) (tabs : ℕ → List Row) : Bool :=
  (List.range n).all fun τ => (tabs τ).all (rowOK n)

/-- the partner map is an involution -/
def pjOK (n c : ℕ) : Bool :=
  decide (0 < n) && (List.range n).all fun z => (List.range n).all fun i => pj n c z (pj n c z i) == i


end Shortcut.W8T.PG.Chk
