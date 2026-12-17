module
public import Shortcut.W8T.R8General.Three.Bounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

theorem restrictRows (s : State n c Z z K L G R H B) (hr : Rows (cfg n c Z z K L) y) :
    Rows (cfg n c Z z H G) y := by
  intro d r hd
  apply hr d
  cases d with
  | wle i =>
    simp only [rowOf,cfg] at hd ⊢
    split at hd
    · rename_i h
      rw [ite_eq_left ⟨h.1,h.2.1,s.gl _ h.2.2⟩]; exact hd
    · contradiction
  | vshift a i =>
    have hsub : (cfg n c Z z H G).shiftSet a ⊆ (cfg n c Z z K L).shiftSet a := by
      intro j hj
      simp only [Cfg.shiftSet,cfg,ite_true,List.mem_flatMap,List.mem_map] at hj ⊢
      obtain ⟨k,hk,l,hl,e⟩ := hj
      exact ⟨k,s.hk _ hk,l,s.gl _ hl,e⟩
    simp only [rowOf] at hd ⊢
    split at hd
    · rename_i h
      rw [ite_eq_left ⟨h.1,hsub h.2⟩]; exact hd
    · contradiction
  | _ => exact hd

theorem weights {C : Cfg} (S : Setting C) (hr : Rows C y) (hy : 0 ≤ y 1) (i : ℕ) (hi : i ∈ C.L) :
    y 1 ≤ bb y i ∧ bb y i ≤ 1 := by
  by_cases e : i = 0
  · simp only [bb,e,ite_true]; exact ⟨le_rfl,by linarith [row_x hr]⟩
  have hl := S.Ln i hi
  have hp : 1 ≤ i := by omega
  have hh := hr (.wle i) ⟨[(i+2,1)],1⟩ (by simp [rowOf,hi,hl,hp])
  simp [Ineq.Holds,Form.ev] at hh
  exact ⟨by simpa [bb,e] using row_xw hr hp hl,by simpa [bb,e] using hh⟩

/-- If a threshold position is missing, its only remaining charge is one
possible extra K position, since the full-class set is a singleton. -/
theorem pairBound (s : State n c Z z K L G R H B) (hz : Z.length = 1)
    (hy0 : ∀ j, 0 ≤ y j) (hr : Rows (cfg n c Z z K L) y) :
    (∑ i ∈ L.toFinset, baseGain y i) +
      ((R.toFinset \ L.toFinset).card : ℝ) * (6 - 6*y 1) ≤
    (∑ i ∈ G.toFinset, baseGain y i) + R.length * (12-4*y 1) -
      (4 + y 1 - 6*y 2) * (R.filter (matched n c z R)).length -
      (2 - 7*y 1 + 6*y 2) * ((R.filter (matched n c z R)).filter fun i => mate n c z i == i).length := by
  let X := R.toFinset
  let J := (R.filter (matched n c z R)).toFinset
  let f := mate n c z
  let q := fun i => if i ∈ L then baseGain y i else 6 - 6*y 1
  have h := weights s.S hr (hy0 1)
  have hx := row_x hr
  have hp := hy0 1
  have qpos : ∀ i, 0 ≤ q i := by
    intro i
    unfold q; split
    · rename_i hi; unfold baseGain; linarith only [(h i hi).2,hp]
    · linarith only [hx]
  have qmax : ∀ i, q i ≤ 12-4*y 1 := by
    intro i
    unfold q; split
    · rename_i hi; unfold baseGain; linarith only [(h i hi).1]
    · linarith only [hp]
  have sub : J ⊆ X := by
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hi))
  have hj : ∀ i ∈ J, i < n ∧ f i ∈ R := by
    simp [J, f, matched]
  have hn : 0 < n := s.S.npos
  have ht : tau n c z < n := Nat.mod_lt _ hn
  have hf : ∀ i, f i < n := fun i => Nat.mod_lt _ hn
  have he : ∀ i, (i + f i)%n = tau n c z :=
    fun i => (sub_eq_iff hn (hf i) ht).mp rfl
  have back : ∀ i ∈ J, f (f i) = i := by
    intro i hi
    exact (sub_eq_iff hn (hj i hi).1 ht).mpr (by rw [Nat.add_comm]; exact he i)
  have into : ∀ i ∈ J, f i ∈ J := by
    intro i hi
    have hb := back i hi
    have hh := List.mem_toFinset.mp (sub hi)
    have hm := (hj i hi).2
    have hf' := hf i
    change f i ∈ (R.filter (fun j => decide (j < n) && R.contains (f j))).toFinset
    simp [hf',hm,hb,hh]
  have perm : (∑ i ∈ J, q (f i)) = ∑ i ∈ J, q i := by
    refine sum_bij (fun i _ => f i) into ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      exact (back i hi).symm.trans ((congrArg f e).trans (back j hj))
    · exact fun i hi => ⟨f i,into i hi,back i hi⟩
  -- Two present entries cost at most min (12+4x) (48B+4x).
  -- A missing partner costs at most 18-10x for the pair.
  -- For a fixed point, the mixed case is impossible.
  have hB := row_b3 hr rfl
  have present (i : ℕ) (hi : i ∈ J) (a : i ∈ L) (b : f i ∈ L) :
      q i + q (f i) ≤ 12 + 4*y 1 ∧ q i + q (f i) ≤ 48*y 2 + 4*y 1 := by
    have hlow : (3:ℝ) ≤ y 0 := by simpa [cfg] using row_hlo hr
    have hpair := row_vpair hr s.S
    have hs := row_sub hr hy0 i (hj i hi).1 (f i) (hf i)
    rw [he] at hs
    have hbb : ∀ k, ww y k ≤ bb y k := by
      intro k; unfold ww bb; split <;> simp [hp]
    change y 0 + y 1 - 2 + 2 * y _ ≤ ww y (tau n c z) at hpair
    simp only [q, ite_eq_left a, ite_eq_left b, baseGain]
    constructor <;> linarith only [hlow,hB.2,hpair,hs,hbb i,hbb (f i),hy0 ((cfg n c Z z K L).v z)]
  let D := J.filter fun i => f i = i
  have dsub : D ⊆ J := filter_subset _ _
  have single : ∀ i ∈ D, q i + q (f i) ≤ 12 + 4*y 1 := by
    intro i hi
    obtain ⟨hi,heq⟩ := mem_filter.mp hi
    by_cases a : i ∈ L
    · exact (present i hi a (heq.symm ▸ a : f i ∈ L)).1
    · rw [heq,show q i = 6 - 6*y 1 from ite_eq_right a]
      linarith only [hp]
  have pair : ∀ i ∈ J \ D, q i + q (f i) ≤ 16 - 10*y 1 + 12*y 2 := by
    intro i hi
    by_cases a : i ∈ L
    · by_cases b : f i ∈ L
      · have hq := present i (mem_sdiff.mp hi).1 a b
        linarith only [hx,hq.1,hq.2]
      · rw [show q (f i) = 6 - 6*y 1 from ite_eq_right b]
        linarith only [qmax i,hB.1]
    · rw [show q i = 6 - 6*y 1 from ite_eq_right a]
      linarith only [qmax (f i),hB.1]
  have hh := sum_le_card_nsmul (J \ D) (fun i => q i + q (f i)) _ pair
  have hd := sum_le_card_nsmul D (fun i => q i + q (f i)) _ single
  have sumJ := add_le_add hh hd
  rw [sum_sdiff dsub, sum_add_distrib, perm, nsmul_eq_mul, nsmul_eq_mul,
      card_sdiff_of_subset dsub, Nat.cast_sub (card_le_card dsub)] at sumJ
  have dc : D.card = ((R.filter (matched n c z R)).filter fun i => mate n c z i == i).length := by
    have eq : D = ((R.filter (matched n c z R)).filter fun i => mate n c z i == i).toFinset := by
      ext i
      simp [D,J,f,and_assoc,and_left_comm,and_comm]
    rw [eq, List.toFinset_card_of_nodup ((s.rnd.filter _).filter _)]
  have rem := sum_le_card_nsmul (X \ J) q _ (fun i _ => qmax i)
  rw [nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at rem
  have total : X.sum q ≤ X.card * (12-4*y 1) - (4+y 1-6*y 2)*J.card - (2-7*y 1+6*y 2)*D.card := by
    rw [← sum_sdiff sub (f := q)] 
    linarith only [sumJ,rem]
  have lhs : L.toFinset.sum (baseGain y) ≤ G.toFinset.sum (baseGain y) + (X ∩ L.toFinset).sum q := by
    have hg : G.toFinset ⊆ L.toFinset := fun i hi =>
      List.mem_toFinset.mpr (s.gl i (List.mem_toFinset.mp hi))
    have hsub : L.toFinset \ G.toFinset ⊆ X ∩ L.toFinset := by
      intro i hi
      simp only [X,mem_sdiff,mem_inter,List.mem_toFinset] at hi ⊢
      exact ⟨(s.cover _ hi.1).resolve_left hi.2,hi.1⟩
    rw [← sum_sdiff hg (f := baseGain y), add_comm]
    apply add_le_add le_rfl
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => qpos i))
    intro i hi
    exact (if_pos (List.mem_toFinset.mp (mem_sdiff.mp hi).1) : q i = _).symm
  have splitX : X.sum q = (X ∩ L.toFinset).sum q + ((X \ L.toFinset).card : ℝ)*(6-6*y 1) := by
    rw [← sum_inter_add_sum_sdiff X L.toFinset q]
    congr 1
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => if_neg (fun e => (mem_sdiff.mp hi).2 (List.mem_toFinset.mpr e))
  rw [dc,splitX,show X.card = R.length from List.toFinset_card_of_nodup s.rnd,
      show J.card = _ from List.toFinset_card_of_nodup (s.rnd.filter (matched n c z R))] at total
  dsimp only [X] at total lhs
  linarith only [total,lhs]

theorem bound (s : State n c Z z K L G R H B)
    (hy0 : ∀ j, 0 ≤ y j) (hr : Rows (cfg n c Z z K L) y) :
    let ok := can n c Z G R B
    let M := G.filter ok
    let t := (R.filter ok).length
    (∑ i ∈ K.toFinset, gain y i) + (∑ i ∈ L.toFinset, baseGain y i) ≤
      (∑ i ∈ M.toFinset, gain y i) + (∑ i ∈ G.toFinset, baseGain y i) +
      12 * R.length + 6 * t - (4 * R.length + 6 * t) * y 1 -
      (4 + y 1 - 6*y 2) * pairCount n c z Z R - (2 - 7*y 1 + 6*y 2) * fixedCount n c z Z R := by
  intro ok M t
  have h := weights s.S hr (hy0 1)
  have hx := row_x hr
  let lost := (R.toFinset \ L.toFinset).card
  have cnt : (L.toFinset \ G.toFinset).card + lost ≤ R.length := by
    rw [← List.toFinset_card_of_nodup s.rnd]
    have sub : L.toFinset \ G.toFinset ⊆ R.toFinset ∩ L.toFinset := by
      intro i hi
      simp only [mem_sdiff,mem_inter,List.mem_toFinset] at hi ⊢
      exact ⟨(s.cover i hi.1).resolve_left hi.2,hi.1⟩
    exact (Nat.add_le_add_right (card_le_card sub) _).trans (card_inter_add_card_sdiff _ _).le
  have hk := addBound K.toFinset M.toFinset (gain y) (6 - 6 * y 1)
    (by
      intro i hi
      have h1 := (h i (s.S.KL i (List.mem_toFinset.mp hi))).1
      unfold gain; linarith)
    (by
      intro i hi
      have h1 := (h i (s.gl i (List.mem_of_mem_filter (List.mem_toFinset.mp hi)))).2
      unfold gain; linarith)
  by_cases hz : Z.length = 1
  · have cc := extraSharp s
    simp only [hz,show min 2 1 = 1 by decide,one_mul] at cc
    have one : ((K.toFinset \ M.toFinset).card : ℝ) ≤ t + (lost : ℝ) := by exact_mod_cast cc
    have hd := mul_le_mul_of_nonneg_right one (show 0 ≤ 6-6*y 1 by linarith)
    have bbnd := pairBound s hz hy0 hr
    simp only [pairCount,fixedCount,hz,if_true,Nat.cast_mul,Nat.cast_ofNat]
    unfold lost at hd
    linarith only [hk,bbnd,hd]
  simp only [pairCount,fixedCount,hz,if_false,Nat.cast_zero,sub_zero]
  have hl := addBound L.toFinset G.toFinset (baseGain y) (12 - 4*y 1)
    (by
      intro i hi
      have h1 := (h i (List.mem_toFinset.mp hi)).1
      unfold baseGain; linarith)
    (by
      intro i hi
      have h1 := (h i (s.gl i (List.mem_toFinset.mp hi))).2
      unfold baseGain; linarith [hy0 1])
  have c1 : ((K.toFinset \ M.toFinset).card : ℝ) ≤ t + 2 * (lost : ℝ) := by
    exact_mod_cast extra s
  have c2 : ((L.toFinset \ G.toFinset).card : ℝ) + lost ≤ R.length := by exact_mod_cast cnt
  have h1 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ 6-6*y 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ 12-4*y 1 by linarith)
  linarith only [h1,h2,hk,hl,mul_nonneg (Nat.cast_nonneg (α := ℝ) lost) (hy0 1)]

theorem finish (s : State n c Z z K L G R H B) (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hr : Rows (cfg n c Z z K L) y) (d : DCert Rw) (hd : terminal n c Z z G R H B d = true) :
    (goal (cfg n c Z z K L)).ev y + (const (cfg n c Z z K L) : ℝ) ≤ 0 := by
  let ok := can n c Z G R B
  let M := G.filter ok
  let t := (R.filter ok).length
  let C := cfg n c Z z M G
  have sc : Setting C := ⟨s.S.npos,s.S.cn,le_rfl,s.S.Znd,s.gnd.filter _,s.gnd,s.S.Zn,
    fun i hi => s.S.Ln i (s.gl _ hi),fun _ hi => List.mem_of_mem_filter hi,s.S.zZ,s.S.zz⟩
  simp only [terminal,fastPartners_eq] at hd
  let a : ℤ := pairCount n c z Z R
  let f : ℤ := fixedCount n c z Z R
  change project (rowOf (cfg n c Z z H G)) (merge (goal C) [(1,-(4*(R.length : ℤ)+6*t+a-7*f)),(2,6*(a-f))])
    (const C+12*(R.length : ℤ)+6*t-4*a-2*f) d = true at hd
  have hh := project_sound rfl hd y hy0 hy8 (restrictRows s hr)
  rw [ev_merge, Form.ev_cons, Form.ev_cons, show Form.ev [] y = 0 from rfl] at hh
  push_cast at hh
  have hc := score sc y
  have hb := bound s hy0 hr
  rw [score s.S]
  dsimp only [C,cfg,M,ok,t,Cfg.v,a,f] at hh hc hb ⊢
  push_cast at hh
  linarith only [hh,hc,hb]
end Shortcut.W8T.R8General.LB.Three
