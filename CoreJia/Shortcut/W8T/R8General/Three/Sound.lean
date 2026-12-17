module
public import Shortcut.W8T.R8General.Three.Shape
public import Shortcut.W8T.R8General.Three.Branch

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

theorem State.split (s : State n c Z z K L G R H B) (i : ℕ) :
    State n c Z z K L G (R.erase i) H B ∨
    State n c Z z K L (canon n (i::G)) (R.erase i) H B := by
  have hr : ∀ j ∈ R, j ≠ i → j ∈ R.erase i := by
    intro j hj he
    exact (List.mem_erase_of_ne he).mpr hj
  by_cases e : i ∈ L
  · right
    refine { s with
      gnd := List.nodup_range.filter _
      rnd := s.rnd.erase i
      gl := ?_
      cover := ?_ }
    · intro j hj
      simp only [canon,List.mem_filter,List.contains_iff_mem,List.mem_cons] at hj
      exact hj.2.elim (fun h => h.symm ▸ e) (s.gl j)
    · intro j hj
      simp only [canon,List.mem_filter,List.mem_range,List.contains_iff_mem,List.mem_cons]
      have h1 : j < n := s.S.Ln j hj
      by_cases he : j = i
      · exact Or.inl ⟨h1,Or.inl he⟩
      exact (s.cover j hj).imp (fun h => ⟨h1,Or.inr h⟩) (fun h => hr j h he)
  · left
    refine { s with rnd := s.rnd.erase i, cover := ?_ }
    intro j hj
    have he : j ≠ i := by rintro rfl;exact e hj
    exact (s.cover _ hj).imp_right (fun h => hr _ h he)

theorem State.splitK (s : State n c Z z K L G R H B) (i : ℕ) :
    State n c Z z K L G R H (i::B) ∨ State n c Z z K L G R (i::H) B := by
  by_cases h : i ∈ K
  · right
    refine { s with hk := ?_ }
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · exact h
    · exact s.hk _ h'
  · left
    refine { s with bk := ?_ }
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · exact h
    · exact s.bk _ h'

def Paid (n c : ℕ) (Z : List ℕ) (z : ℕ) (G R H B : List ℕ) : Prop :=
  ∀ {K L : List ℕ}, State n c Z z K L G R H B → ∀ y : ℕ → ℝ, (∀ j, 0 ≤ y j) →
    (∀ j, y j ≤ 8) → Rows (cfg n c Z z K L) y →
    (goal (cfg n c Z z K L)).ev y + (const (cfg n c Z z K L) : ℝ) ≤ 0

theorem divide (i : ℕ)
    (a : Paid n c Z z G (R.erase i) H B) (b : Paid n c Z z (canon n (i::G)) (R.erase i) H B) :
    Paid n c Z z G R H B := by
  intro K L s
  exact (s.split i).elim (fun h => a h) (fun h => b h)

def fee (n : ℕ) (p : Plan) (L : List ℕ) (y : ℕ → ℝ) (i : ℕ) :=
  if i ∈ L then baseGain y i else if p.toK n i = n then 0 else 6-6*y 1

theorem pairFee (s : State n c Z z K L G R H B) (hp : ∀ i, 0 ≤ y i)
    (hr : Rows (cfg n c Z z K L) y) (p : Plan) (e : Tile) (he : Tile.valid n c Z e) :
    ((Tile.points e).map (fee n p L y)).sum ≤ (Tile.points e).length * (12-4*y 1)
    - (4+y 1-6*y 2)*Tile.mark n e - (2-7*y 1+6*y 2)*Tile.tight n p e := by
  let f := fee n p L y
  have hx := row_x hr
  have hw := weights s.S hr (hp 1)
  have mx (i : ℕ) : f i ≤ 12-4*y 1 := by
    unfold f fee
    split
    · rename_i hi; unfold baseGain; linarith only [(hw i hi).1]
    · split <;> linarith only [hx,hp 1]
  have miss (i : ℕ) (hi : i ∉ L) : f i ≤ 6-6*y 1 := by
    simp only [f,fee,ite_eq_right hi]; split <;> linarith only [hx]
  obtain ⟨i,j,a,b⟩ := e
  change i < n ∧ j < n ∧ (a < n → a ∈ Z ∧ b ∈ Z ∧
    (i+j)%n = (cfg n c Z z K L).sub (a+b)) at he
  by_cases ha : a < n
  · obtain ⟨qa,qb,eq⟩ := he.2.2 ha
    have hb := row_b3 hr rfl
    have present (hi : i ∈ L) (hj : j ∈ L) : f i+f j ≤ 12+4*y 1 ∧ f i+f j ≤ 48*y 2+4*y 1 := by
      have h1 := pairAt hr qa qb s.S.npos
      have h2 := row_sub hr hp i he.1 j he.2.1
      rw [eq] at h2
      have h3 : (3:ℝ) ≤ y 0 := by simpa [cfg] using row_hlo hr
      have h4 (k : ℕ) : ww y k ≤ bb y k := by unfold ww bb; split <;> simp [hp]
      simp only [f,fee,ite_eq_left hi,ite_eq_left hj,baseGain]
      constructor <;> linarith only [h1,h2,h3,h4 i,h4 j,hb.2,hp ((cfg n c Z z K L).v a),hp ((cfg n c Z z K L).v b)]
    by_cases ij : i=j
    · subst j
      have u : f i + f i ≤ 12+4*y 1 := by
        by_cases hi : i ∈ L
        · exact (present hi hi).1
        · linarith only [miss i hi,hp 1]
      simp [Tile.tight,Tile.mark,Tile.points,ha]
      unfold f at u
      linarith only [u]
    by_cases tt : p.toK n i = n ∧ p.toK n j = n
    · have u : f i + f j ≤ 12+4*y 1 := by
        by_cases hi : i ∈ L
        · by_cases hj : j ∈ L
          · exact (present hi hj).1
          · have zz : f j = 0 := by simp [f,fee,hj,tt.2]
            linarith only [zz,mx i,hp 1]
        · have zz : f i = 0 := by simp [f,fee,hi,tt.1]
          linarith only [zz,mx j,hp 1]
      simp only [Tile.tight,Tile.mark,Tile.points,ij,false_or,and_self,tt,ha,ite_true,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      push_cast
      unfold f at u
      linarith only [u]
    · have u : f i + f j ≤ 16-10*y 1+12*y 2 := by
        by_cases hi : i ∈ L
        · by_cases hj : j ∈ L
          · linarith only [(present hi hj).1,(present hi hj).2,hx]
          · linarith only [mx i,miss j hj,hb.1]
        · linarith only [mx j,miss i hi,hb.1]
      simp only [Tile.tight,Tile.mark,Tile.points,ij,false_or,and_self,tt,ha,ite_true,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      push_cast
      unfold f at u
      linarith only [u]
  · have x := mx i
    have z' := mx j
    unfold f at x z'
    simp only [Tile.tight,Tile.mark,ha,ite_false,ite_self,Tile.points]
    split <;> simp <;> linarith only [x,z']

theorem allFee (s : State n c Z z K L G R H B) (hp : ∀ i, 0 ≤ y i)
    (hr : Rows (cfg n c Z z K L) y) (p : Plan) (es : List Tile)
    (he : ∀ e ∈ es, Tile.valid n c Z e) :
    ((es.flatMap Tile.points).map (fee n p L y)).sum ≤ (es.flatMap Tile.points).length * (12-4*y 1)
    - (4+y 1-6*y 2)*(es.map (Tile.mark n)).sum - (2-7*y 1+6*y 2)*(es.map (Tile.tight n p)).sum := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have u := pairFee s hp hr p a (he a (by simp))
    have v := ih (fun e h => he e (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_append,List.map_cons,List.sum_cons,Nat.cast_add]
    linarith only [u,v]

theorem wideBound (s : State n c Z z K L G R H B) (hp : ∀ i, 0 ≤ y i)
    (hr : Rows (cfg n c Z z K L) y) (p : Plan) (e : admissible n c Z G R B p = true) :
    let M := G.filter (fun i => p.keep.contains i)
    let t := (R.filter (fun i => p.keep.contains i)).length
    let a := (p.tiles.map (Tile.mark n)).sum
    let f := (p.tiles.map (Tile.tight n p)).sum
    (∑ i ∈ K.toFinset, gain y i) + (∑ i ∈ L.toFinset, baseGain y i) ≤
      (∑ i ∈ M.toFinset, gain y i) + (∑ i ∈ G.toFinset, baseGain y i) +
      12 * R.length + 6 * t - (4 * R.length + 6 * t) * y 1 -
      (4 + y 1 - 6*y 2) * a - (2 - 7*y 1 + 6*y 2) * f := by
  intro M t a f
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨nd,sub⟩,len⟩,valid⟩,cover⟩ := e
  let X := (p.tiles.flatMap Tile.points).toFinset
  let J := (X \ L.toFinset).filter fun i => p.toK n i ≠ n
  let T := R.filter (fun i => p.keep.contains i)
  let q := fee n p L y
  have hx := row_x hr
  have hw := weights s.S hr (hp 1)
  have hpos (i : ℕ) : 0 ≤ q i := by
    unfold q fee; split
    · rename_i hi; unfold baseGain; linarith only [(hw i hi).2,hp 1]
    · split <;> linarith only [hx]
  have card : (K.toFinset \ M.toFinset).card ≤ t + J.card := by
    have hsub : K.toFinset \ M.toFinset ⊆ T.toFinset ∪ J.image (p.toK n) := by
      intro k hk
      simp only [M,mem_sdiff,List.mem_toFinset,List.mem_filter,List.contains_iff_mem] at hk
      have hl := s.S.KL k hk.1
      have hn : k < n := s.S.Ln k hl
      have h := s.cover k hl
      rcases cover k (List.mem_append.mpr h) with keep|bad|⟨a,ha,i,hi,bad⟩|⟨i,hi,ek,a,ha,eq⟩
      · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨h.resolve_left (fun hg => hk.2 ⟨hg,keep⟩),List.contains_iff_mem.mpr keep⟩))
      · exact False.elim (s.bk k bad hk.1)
      · exact False.elim (s.avoid _ ha _ hk.1 i ((List.mem_cons.mp hi).elim (fun h => h.symm ▸ hl) (s.gl i)) bad)
      · refine mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr (sub i hi),?_⟩,?_⟩,ek⟩)
        · exact fun hh => s.avoid _ ha _ hk.1 _ (List.mem_toFinset.mp hh) eq
        · omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) card_image_le))
  have hk := addBound K.toFinset M.toFinset (gain y) (6 - 6 * y 1)
    (by intro i hi; unfold gain; linarith only [(hw i (s.S.KL i (List.mem_toFinset.mp hi))).1])
    (by intro i hi; unfold gain; linarith only [(hw i (s.gl i (List.mem_of_mem_filter (List.mem_toFinset.mp hi)))).2])
  have hc : ((K.toFinset \ M.toFinset).card : ℝ) ≤ (t:ℝ) + J.card := by exact_mod_cast card
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ 6-6*y 1 by linarith)
  have hl : L.toFinset.sum (baseGain y) ≤ G.toFinset.sum (baseGain y) + (X ∩ L.toFinset).sum q := by
    have hg : G.toFinset ⊆ L.toFinset := fun i hi =>
      List.mem_toFinset.mpr (s.gl i (List.mem_toFinset.mp hi))
    have hsub : L.toFinset \ G.toFinset ⊆ X ∩ L.toFinset := by
      intro i hi
      simp only [X,mem_sdiff,mem_inter,List.mem_toFinset] at hi ⊢
      exact ⟨sub i ((s.cover i hi.1).resolve_left hi.2),hi.1⟩
    rw [← sum_sdiff hg (f := baseGain y),add_comm]
    apply add_le_add le_rfl
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hpos i))
    intro i hi
    exact (ite_eq_left (List.mem_toFinset.mp (mem_sdiff.mp hi).1) : q i = _).symm
  have splitX : X.sum q = (X ∩ L.toFinset).sum q + (J.card : ℝ)*(6-6*y 1) := by
    rw [← sum_inter_add_sum_sdiff X L.toFinset q]
    congr 1
    rw [← nsmul_eq_mul, ← sum_const]
    unfold J
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    have hn : i ∉ L := fun h => (mem_sdiff.mp hi).2 (List.mem_toFinset.mpr h)
    by_cases h : p.toK n i = n <;> simp [q,fee,hn,h]
  have total := allFee s hp hr p p.tiles valid
  rw [← List.sum_toFinset _ nd,len] at total
  change X.sum q ≤ _ at total
  rw [splitX] at total
  dsimp only [a,f]
  linarith only [hc',hk,hl,total]

theorem wideFinish (s : State n c Z z K L G R H B) (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hr : Rows (cfg n c Z z K L) y) (p : Plan) (d : DCert Rw) (hd : wideCheck n c Z z G R H B p d = true) :
    (goal (cfg n c Z z K L)).ev y + (const (cfg n c Z z K L) : ℝ) ≤ 0 := by
  let ok := fun i => p.keep.contains i
  let M := G.filter ok
  let t := (R.filter ok).length
  let C := cfg n c Z z M G
  have sc : Setting C := ⟨s.S.npos,s.S.cn,le_rfl,s.S.Znd,s.gnd.filter _,s.gnd,s.S.Zn,
    fun i hi => s.S.Ln i (s.gl _ hi),fun _ hi => List.mem_of_mem_filter hi,s.S.zZ,s.S.zz⟩
  simp only [wideCheck,Bool.and_eq_true] at hd
  obtain ⟨adm,hd⟩ := hd
  let a : ℤ := (p.tiles.map (Tile.mark n)).sum
  let f : ℤ := (p.tiles.map (Tile.tight n p)).sum
  change project (rowOf (cfg n c Z z H G)) (merge (goal C) [(1,-(4*(R.length : ℤ)+6*t+a-7*f)),(2,6*(a-f))])
    (const C+12*(R.length : ℤ)+6*t-4*a-2*f) d = true at hd
  have hh := project_sound rfl hd y hy0 hy8 (restrictRows s hr)
  rw [ev_merge, Form.ev_cons, Form.ev_cons, show Form.ev [] y = 0 from rfl] at hh
  push_cast at hh
  have hc := score sc y
  have hb := wideBound s hy0 hr p adm
  rw [score s.S]
  dsimp only [C,cfg,M,ok,t,Cfg.v,a,f] at hh hc hb ⊢
  generalize (p.tiles.map (Tile.mark n)).sum = aa at hh hb
  generalize (p.tiles.map (Tile.tight n p)).sum = ff at hh hb
  push_cast at hh
  linarith only [hh,hc,hb]

theorem test_sound (t : Tree) (e : test n c Z z G R H B t = true) : Paid n c Z z G R H B := by
  induction t generalizing G R H B with
  | wide p d =>
    intro K L s y hy0 hy8 hr
    exact wideFinish s hy0 hy8 hr p d e
  | done d =>
    intro K L s y hy0 hy8 hr
    exact finish s hy0 hy8 hr d e
  | left i a b ha hb =>
    rw [test, fastDigits_eq, Bool.and_eq_true] at e
    exact divide i (ha e.1) (hb e.2)
  | right i a b ha hb =>
    rw [test, Bool.and_eq_true] at e
    intro K L s
    exact (s.splitK i).elim (fun h => ha e.1 h) (fun h => hb e.2 h)

theorem certified_sound (p : Certified n c Z z G R H B) : Paid n c Z z G R H B := by
  induction p with
  | direct h => exact test_sound _ h
  | left i _ _ h1 h2 => exact divide i h1 h2

theorem ticket_sound (ticket : Ticket n c (Z,z)) (S : Setting (cfg n c Z z K L))
    (h₁ : ∀ i ∈ Z, i ∈ K) (h₂ : ∀ i ∈ L, i ∈ Dof n c Z)
    (h₃ : ∀ a ∈ Z, ∀ i ∈ K, ∀ j ∈ L, (a+i+j)%n ≠ c)
    (h0 : ∀ j, 0 ≤ y j) (h8 : ∀ j, y j ≤ 8) (hr : Rows (cfg n c Z z K L) y) :
    (goal (cfg n c Z z K L)).ev y + (const (cfg n c Z z K L) : ℝ) ≤ 0 := by
  apply certified_sound ticket _ y h0 h8 hr
  refine ⟨S,h₃,S.Znd,(List.nodup_range.filter _).filter _,fun i hi => S.KL i (h₁ i hi),?_,h₁,by simp⟩
  intro i hi
  by_cases h : i ∈ Z
  · exact .inl h
  · exact .inr (List.mem_filter.mpr ⟨h₂ i hi,by simpa using h⟩)
#print axioms ticket_sound
end Shortcut.W8T.R8General.LB.Three
