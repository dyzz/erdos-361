module
public import Shortcut.W8T.KernelQ

@[expose] public section


/-! # W8T: the interval table of Proposition 8.188 on `[2,59]` (r8checkall.py)

For a fixed `n = ⌊U⌋ ∈ [2,58]` and an interval `α ≤ δ ≤ β`, the variables are `w_0, …, w_{n-1}` (indices `0..n-1`) and
`δ` (index `n`), all in `[0,1]`.  The target is `T_0 - pδ ≤ pn` (`p = 12/67`, `H = h_* = 220/67`).
A table entry is a binary tree: an internal node branches on a legal word `W` (`∑_W w ≤ 1` left, `> 1` right),
a leaf is a list of weighted row descriptors, verified by the box Farkas check of `KernelQ`.

Row semantics (`plainRow`, `zRow`, `rightRow`) follow r8checkall.py `verify` line by line:
* plain rows (valid unconditionally): `δ ≤ β`, `δ ≥ α`, `w_j ≤ w_{j-1}`, the pure-word bounds `p`, `d`, `l`,
  and the word bound `∑_W w ≤ 1 + (k-2)/24` (resp. `1 + (k-3)/25` when all multiplicities are even);
* left rows `z`: `∑_W w ≤ 1` for a word on the `≤ 1` side of the path;
* right rows `s`, `r` (valid when `∑_W w > 1`): the occupancy bounds of the half-full quotient, with `r_j` replaced by
  `w_j` or by the prefix lower bound `rank(j)`. -/

set_option autoImplicit false

namespace Shortcut.W8T.R8All
open Shortcut.W8T.Q

/-- `p = 12/67` -/
def pp : ℚ := 12 / 67
/-- `h_* = 220/67` -/
def H : ℚ := 220 / 67

/-- `admissible(m)`: `m ∤ 420` and `m` composite -/
def admissible (m : ℕ) : Bool := (420 % m != 0) && (List.range' 2 (Nat.sqrt m - 1)).any (fun j => m % j == 0)

/-- `pure(k) = (P_k, D_k)` of r8checkall.py -/
def pure (k : ℕ) : ℚ × ℚ :=
  let ms := (List.range' 8 232).filter fun m => 420 % m != 0
  let P1 := ms.map fun m => ((1 + (m - 2) / k : ℕ) : ℚ) / (2 * m)
  let P2 := (ms.filter fun m => 24 ≤ m && admissible m).map fun m =>
    ((1 + (m - 2 - (if k % 2 = 1 then 0 else Nat.gcd 2 m)) / k : ℕ) : ℚ) / m
  let D1 := if 3 < k then ms.map fun m => ((1 + (m - 2) / (k - 2) : ℕ) : ℚ) / m else []
  let P0 : ℚ := max (1 / (k : ℚ)) ((238 + k : ℚ) / (240 * k))
  let D0 : ℚ := if k = 3 then 1 else (236 + k : ℚ) / (240 * (k - 2 : ℕ))
  ((P1 ++ P2).foldl max P0, D1.foldl max D0)

/-- the table of `pure k` for `3 ≤ k ≤ 30` (verified against `pure` in `pureTab_ok`) -/
def pureTab : List (ℕ × ℚ × ℚ) := [
  (3, 9/26, 1), (4, 7/27, 1/2), (5, 2/9, 3/8), (6, 5/27, 5/18), (7, 1/6, 1/4), (8, 4/27, 1/4),
  (9, 5/38, 2/9), (10, 1/8, 2/11), (11, 1/8, 2/11), (12, 1/9, 2/13), (13, 3/32, 2/13), (14, 3/32, 1/8),
  (15, 3/32, 1/8), (16, 1/12, 1/8), (17, 1/12, 1/8), (18, 1/12, 1/8), (19, 1/12, 1/8), (20, 1/12, 1/8),
  (21, 1/12, 1/8), (22, 2/25, 1/8), (23, 2/25, 1/8), (24, 2/27, 1/8), (25, 2/27, 1/8), (26, 1/16, 1/8),
  (27, 1/16, 1/8), (28, 1/16, 1/8), (29, 1/16, 1/8), (30, 1/16, 1/8)]

/-- table lookup -/
def pureT (k : ℕ) : Option (ℚ × ℚ) := (pureTab.find? fun e => e.1 == k).map Prod.snd

/-- `e = 1` iff every letter of the word has even multiplicity -/
def evenWord (W : List ℕ) : Bool := W.all fun i => W.count i % 2 == 0

/-- a legal word for `(n, β)`: `4 ≤ k ≤ 9` letters in `[0,n)` with `∑ ≥ (k - H)(n + β) - 1` -/
def legal (n : ℕ) (b : ℚ) (W : List ℕ) : Bool :=
  4 ≤ W.length && W.length ≤ 9 && W.all (· < n) &&
  decide (((W.length : ℚ) - H) * (n + b) - 1 ≤ (W.sum : ℚ))

/-- sorted, combined form of a raw form -/
def norm (f : Form) : Form := f.foldl (fun acc p => merge acc [p]) []

/-- `∑_{i ∈ W} w_i` -/
def wordForm (W : List ℕ) : Form := norm (W.map fun i => (i, 1))

/-- the word bound `1 + (k-2)/24`, or `1 + (k-3)/25` for an even word -/
def wordBound (W : List ℕ) : ℚ :=
  if evenWord W then 1 + ((W.length : ℚ) - 3) / 25 else 1 + ((W.length : ℚ) - 2) / 24

/-- `rank(j)`: the lower bound for `r_j` is `rankForm · y - rankConst` -/
def rankForm (n : ℕ) (b : ℚ) (j : ℕ) : Form :=
  if j + 1 = n then [(j, 1 / b)] else (List.range' j (n - j)).map fun i => (i, 2 / ((n : ℚ) + b - j))
def rankConst (n : ℕ) (b : ℚ) (j : ℕ) : ℚ :=
  if j + 1 = n then 0 else (1 - 2 / ((n : ℚ) + b - j)) / 24

/-- `⌊q⌋` -/
def qfloor (q : ℚ) : ℤ := Int.fdiv q.num q.den

/-- the bound on `r_j` in an `s` row -/
def sBound (n : ℕ) (b : ℚ) (W : List ℕ) (j : ℕ) : ℚ :=
  let k := W.length
  let e : ℕ := if evenWord W then 1 else 0
  let c := W.count j
  let z := W.count 0
  let L : ℚ := 2 * pp - (1 - 2 / ((n : ℚ) + b)) / 24
  let b0 : ℚ := (1 + ((k : ℚ) - 2 - e) / 64 - z * L) / c
  ((List.range' 24 40).filter admissible).foldl (fun acc (m : ℕ) =>
    let M : ℤ := (m : ℤ) + k - 2 - e * (Nat.gcd m 2 : ℤ)
    max acc ((Int.fdiv (M - ((k : ℤ) - c) - z * qfloor (m * L)) c : ℚ) / m)) b0

/-- row descriptors -/
inductive Desc
  | plus
  | minus
  | mono (j : ℕ)
  | pp (j k : ℕ)
  | dd (j k : ℕ)
  | ll (j k l : ℕ)
  | word (W : List ℕ)
  | z (W : List ℕ)
  | s (W : List ℕ) (j : ℕ) (useRank : Bool)
  | r (W high : List ℕ)
deriving Repr

/-- legality of the pure index `j` for `k` letters -/
def pureOK (n : ℕ) (b : ℚ) (j k : ℕ) : Bool :=
  j < n && 3 ≤ k && (k == 3 || decide (((k : ℚ) - H) * (n + b) - 1 ≤ (k * j : ℕ)))

/-- unconditional rows -/
def plainRow (n : ℕ) (a b : ℚ) : Desc → Option Ineq
  | .plus => some ⟨[(n, 1)], b⟩
  | .minus => some ⟨[(n, -1)], -a⟩
  | .mono j => if 0 < j ∧ j < n then some ⟨[(j - 1, -1), (j, 1)], 0⟩ else none
  | .pp j k => if pureOK n b j k then (pureT k).map fun PD => ⟨[(j, 1)], PD.1⟩ else none
  | .dd j k => if pureOK n b j k && j + 1 == n then (pureT k).map fun PD => ⟨[(j, 1), (n, -PD.2)], 0⟩ else none
  | .ll j k l =>
      if pureOK n b j k && k < l then
        match pureT k, pureT l with
        | some PDk, some PDl =>
          let y := fun (zz : ℚ) => PDl.1 + PDk.2 * max 0 ((1 - H / l) * (n + zz) - j - 1 / (l : ℚ))
          let slope := (y b - y a) / (b - a)
          some ⟨[(j, 1), (n, -slope)], y a - a * slope⟩
        | _, _ => none
      else none
  | .word W => if legal n b W then some ⟨wordForm W, wordBound W⟩ else none
  | _ => none

/-- the left row of a word: `∑_W w ≤ 1` -/
def zRow (W : List ℕ) : Ineq := ⟨wordForm W, 1⟩

/-- the right rows of the word `W` (valid when `∑_W w > 1`) -/
def rightRow (n : ℕ) (b : ℚ) (W : List ℕ) : Desc → Option Ineq
  | .s W' j useRank =>
      if W' == W && j ∈ W && 0 < j then
        if useRank then some ⟨norm (rankForm n b j), sBound n b W j + rankConst n b j⟩
        else some ⟨[(j, 1)], sBound n b W j⟩
      else none
  | .r W' high =>
      if W' == W then
        some ⟨norm (W.flatMap fun i => if i ∈ high then rankForm n b i else [(i, 1)]),
          wordBound W + ((W.filter (· ∈ high)).map (rankConst n b)).sum⟩
      else none
  | _ => none

/-- the rows available at a leaf with path words `left` (`≤ 1`) and `right` (`> 1`) -/
def rowAt (n : ℕ) (a b : ℚ) (left right : List (List ℕ)) : Desc → Option Ineq
  | .z W => if W ∈ left then some (zRow W) else none
  | .s W j u => if W ∈ right then rightRow n b W (.s W j u) else none
  | .r W hi => if W ∈ right then rightRow n b W (.r W hi) else none
  | d => plainRow n a b d

/-- the target `∑_{j<n} w_j - pδ` -/
def goal (n : ℕ) : Form := (List.range n).map (fun i => (i, 1)) ++ [(n, -pp)]

/-- a table tree -/
inductive Tree
  | node (W : List ℕ) (l r : Tree)
  | leaf (rows : List (Desc × ℚ))

/-- the tree check -/
def checkTree (n : ℕ) (a b : ℚ) : List (List ℕ) → List (List ℕ) → Tree → Bool
  | left, right, .node W l r => legal n b W && checkTree n a b (W :: left) right l && checkTree n a b left (W :: right) r
  | left, right, .leaf rows => dcheck (rowAt n a b left right) (goal n) (-(pp * n)) (some 1) ⟨1, rows⟩

/-- the intervals of one `n` are `0 = a_0 < b_0 = a_1 < … < b_last = 1` -/
def contiguous : ℚ → List (ℚ × ℚ × Tree) → Bool
  | cut, [] => cut == 1
  | cut, (a, b, _) :: rest => a == cut && decide (a < b) && decide (b ≤ 1) && contiguous b rest

/-- the check of the table of one `n` -/
def checkN (n : ℕ) (tab : List (ℚ × ℚ × Tree)) : Bool :=
  contiguous 0 tab && tab.all fun e => checkTree n e.1 e.2.1 [] [] e.2.2

theorem checkTree_sound (n : ℕ) (a b : ℚ) (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hplain : ∀ d r, plainRow n a b d = some r → r.Holds y)
    (hdich : ∀ W, legal n b W = true → (zRow W).Holds y ∨ ∀ d r, rightRow n b W d = some r → r.Holds y) :
    ∀ (t : Tree) (left right : List (List ℕ)), checkTree n a b left right t = true →
      (∀ W ∈ left, (zRow W).Holds y) → (∀ W ∈ right, ∀ d r, rightRow n b W d = some r → r.Holds y) →
      (goal n).ev y + ((-(pp * n) : ℚ) : ℝ) ≤ 0 := by
  intro t
  induction t with
  | node W l r ihl ihr =>
    intro left right hc hl hr
    simp only [checkTree, Bool.and_eq_true] at hc
    obtain ⟨⟨hW, hcl⟩, hcr⟩ := hc
    rcases hdich W hW with hz | hR
    · exact ihl (W :: left) right hcl (fun W' hW' => by
        rcases List.mem_cons.1 hW' with rfl | h
        · exact hz
        · exact hl W' h) hr
    · exact ihr left (W :: right) hcr hl (fun W' hW' => by
        rcases List.mem_cons.1 hW' with rfl | h
        · exact hR
        · exact hr W' h)
  | leaf rows =>
    intro left right hc hl hr
    simp only [checkTree] at hc
    refine dcheck_sound hc y hy0 (fun u hu j => by cases hu; simpa using hy1 j) ?_
    intro d r hd
    cases d with
    | z W =>
      simp only [rowAt] at hd
      split_ifs at hd with hW
      cases hd; exact hl W hW
    | s W j u =>
      simp only [rowAt] at hd
      split_ifs at hd with hW
      exact hr W hW _ _ hd
    | r W hi =>
      simp only [rowAt] at hd
      split_ifs at hd with hW
      exact hr W hW _ _ hd
    | _ => exact hplain _ _ (by simpa only [rowAt] using hd)

end Shortcut.W8T.R8All
