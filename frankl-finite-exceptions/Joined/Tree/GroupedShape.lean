module

public import Mathlib.Data.List.GetD
public import Joined.Tree.BranchMean
public import Joined.Tree.GroupIntervals

@[expose] public section

open WindowMerge Finset
open scoped BigOperators

namespace WindowTree

/-- Bisect the actual interval of complete groups. Row counts include
the extra rows of the first remainder groups. -/
def groupedIntervalShape (q rem start count : ℕ) (fuel : ℕ) : MergeShape :=
  match fuel with
  | 0 => .leaf (groupIntervalRows q rem start count-1)
  | fuel+1 =>
    if count ≤ 1 then .leaf (groupIntervalRows q rem start count-1)
    else
      let l := count/2
      let r := count-l
      .split (groupedIntervalShape q rem start l fuel)
        (groupedIntervalShape q rem (start+l) r fuel)

theorem groupedIntervalShape_rows (q rem start count fuel : ℕ)
    (hq : 0 < q) (hc : 0 < count) :
    (groupedIntervalShape q rem start count fuel).rows = groupIntervalRows q rem start count := by
  have h (s c : ℕ) (hc' : 0 < c) : 0 < groupIntervalRows q rem s c :=
    (Nat.mul_pos hq hc').trans_le (groupIntervalRows_bounds ..).1
  induction fuel generalizing start count with
  | zero => simp [groupedIntervalShape, MergeShape.rows, Nat.sub_add_cancel (h start count hc)]
  | succ fuel ih =>
    rw [groupedIntervalShape]
    split_ifs with hcount
    · simp [MergeShape.rows, Nat.sub_add_cancel (h start count hc)]
    · change (groupedIntervalShape q rem start (count/2) fuel).rows +
        (groupedIntervalShape q rem (start+count/2) (count-count/2) fuel).rows = _
      rw [ih _ _ (by omega), ih _ _ (by omega), ← groupIntervalRows_add,
        Nat.add_sub_of_le (by omega : count/2 ≤ count)]

/-- Document every child-to-parent growth inequality on a tree. -/
def GroupBranchGrowth (q : ℕ) (tree : MergeShape) : Prop :=
  MergeShape.rec (motive := fun _ => Prop)
    (fun r => q ≤ (.leaf r : MergeShape).rows)
    (fun l r gl gr => 5*l.rows ≤ 4*(l.rows+r.rows) ∧
      5*r.rows ≤ 4*(l.rows+r.rows) ∧ gl ∧ gr) tree

theorem groupedIntervalShape_growth (q rem start count fuel : ℕ)
    (hq : 2 ≤ q) (hc : 0 < count) :
    GroupBranchGrowth q (groupedIntervalShape q rem start count fuel) := by
  have hpos (s c : ℕ) (hc' : 0 < c) : 0 < groupIntervalRows q rem s c :=
    (Nat.mul_pos (by omega) hc').trans_le (groupIntervalRows_bounds ..).1
  have hLeaf (s c : ℕ) (hc' : 0 < c) :
      GroupBranchGrowth q (.leaf (groupIntervalRows q rem s c-1)) := by
    simp only [GroupBranchGrowth,MergeShape.rows,Nat.sub_add_cancel (hpos s c hc')]
    exact (Nat.le_mul_of_pos_right q hc').trans (groupIntervalRows_bounds ..).1
  induction fuel generalizing start count with
  | zero => exact hLeaf start count hc
  | succ fuel ih =>
    rw [groupedIntervalShape]
    split_ifs with hcount
    · exact hLeaf start count hc
    · let l := count/2
      let r := count-l
      have hl : 0 < l := by dsimp [l]; omega
      have hr : 0 < r := by dsimp [r,l]; omega
      let tL := groupedIntervalShape q rem start l fuel
      let tR := groupedIntervalShape q rem (start+l) r fuel
      have heL := groupedIntervalShape_rows q rem start l fuel (by omega) hl
      have heR := groupedIntervalShape_rows q rem (start+l) r fuel (by omega) hr
      obtain ⟨_,_,hgL,hgR⟩ := grouped_children_ratio hq hl hr (by dsimp [r,l]; omega)
        (by dsimp [r,l]; omega) (groupIntervalRows_bounds q rem start l)
        (groupIntervalRows_bounds q rem (start+l) r)
      change 5*tL.rows ≤ 4*(tL.rows+tR.rows) ∧ 5*tR.rows ≤ 4*(tL.rows+tR.rows) ∧
        GroupBranchGrowth q tL ∧ GroupBranchGrowth q tR
      exact ⟨by simpa [tL,tR,heL,heR] using hgL, by simpa [tL,tR,heL,heR] using hgR,
        ih _ _ hl, ih _ _ hr⟩

private theorem branch_leaf_parent (tree : MergeShape) (path : List MergeShape)
    (hpath : path ∈ completedBranches tree) (hindex : path.length = i+1) :
    path.getD i (.leaf 0) = tree := by
  induction tree generalizing path i with
  | leaf r =>
    simp only [completedBranches,List.mem_singleton] at hpath
    subst path
    have hi : i = 0 := by simp at hindex; omega
    simp [hi]
  | split l r ihL ihR =>
    change path ∈ (completedBranches l ++ completedBranches r).map (fun p => p ++ [.split l r]) at hpath
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hpath
    have hi : i = p.length := by simp at hindex; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- Along each actual growing branch, the row size at level i is at
least q (5/4)^i. -/
theorem grouped_branch_geometric (q : ℕ) (tree : MergeShape)
    (hg : GroupBranchGrowth q tree) (path : List MergeShape)
    (hp : path ∈ completedBranches tree) (i : ℕ) (hi : i < path.length) :
    (q : ℝ)*(5/4)^i ≤ (path.getD i (.leaf 0)).rows := by
  induction tree generalizing path i with
  | leaf n =>
    simp only [completedBranches,List.mem_singleton] at hp
    subst path
    have hi' : i = 0 := by simp at hi; omega
    have hg' : q ≤ (.leaf n : MergeShape).rows := hg
    simpa only [hi',List.getD_cons_zero,pow_zero,mul_one] using (show (q : ℝ) ≤ (.leaf n : MergeShape).rows by exact_mod_cast hg')
  | split l r ihL ihR =>
    change 5*l.rows ≤ 4*(l.rows+r.rows) ∧ 5*r.rows ≤ 4*(l.rows+r.rows) ∧ _ ∧ _ at hg
    obtain ⟨hl,hr,hL,hR⟩ := hg
    change path ∈ (completedBranches l ++ completedBranches r).map (fun p => p ++ [.split l r]) at hp
    obtain ⟨p,hpMem,hEq⟩ := List.mem_map.mp hp
    subst path
    have hne : p ≠ [] := by
      have h : ∀ t : MergeShape, [] ∉ completedBranches t := by
        intro t
        cases t with
        | leaf n => simp [completedBranches]
        | split a b =>
          simp [completedBranches]
      exact fun he => by
        subst p
        exact (List.mem_append.mp hpMem).elim (h l) (h r)
    by_cases hip : i < p.length
    · rw [List.getD_append _ _ _ _ hip]
      exact (List.mem_append.mp hpMem).elim
        (fun hp' => ihL hL p hp' i hip) (fun hp' => ihR hR p hp' i hip)
    · have hLast : i = p.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      have hpos : 0 < p.length := List.length_pos_iff.mpr hne
      have hprev : p.length-1 < p.length := by omega
      have hidx : p.length = p.length-1+1 := by omega
      rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hip), hLast, Nat.sub_self, List.getD_cons_zero]
      have hsum : ((.split l r : MergeShape).rows : ℝ) = (l.rows : ℝ)+r.rows := by
        change ((l.rows+r.rows : ℕ) : ℝ) = _
        push_cast
        rfl
      have hsL : (5/4 : ℝ)*l.rows ≤ ((.split l r : MergeShape).rows : ℝ) := by
        rw [hsum]
        have hh : (5 : ℝ)*l.rows ≤ 4*((l.rows : ℝ)+r.rows) := by exact_mod_cast hl
        linarith
      have hsR : (5/4 : ℝ)*r.rows ≤ ((.split l r : MergeShape).rows : ℝ) := by
        rw [hsum]
        have hh : (5 : ℝ)*r.rows ≤ 4*((l.rows : ℝ)+r.rows) := by exact_mod_cast hr
        linarith
      conv_lhs => rw [hidx,pow_succ,← mul_assoc,mul_comm _ (5/4 : ℝ)]
      rcases List.mem_append.mp hpMem with hp' | hp'
      · have h := ihL hL p hp' (p.length-1) hprev
        rw [branch_leaf_parent l p hp' hidx] at h
        exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans hsL
      · have h := ihR hR p hp' (p.length-1) hprev
        rw [branch_leaf_parent r p hp' hidx] at h
        exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans hsR


/-- With enough fuel, every leaf represents a single complete group
of size q or q+1, and keeping one single row in an odd group leaves
at least one pair for every three rows. -/
theorem groupedIntervalShape_pairs (q rem start count fuel : ℕ)
    (hq : 2 ≤ q) (hc : 0 < count) (hfuel : count ≤ fuel) :
    let tree := groupedIntervalShape q rem start count fuel
    (tree.rows : ℝ) ≤ 3*groupedLeafSum (fun extra => ((extra+1)/2 : ℕ)) tree := by
  intro tree
  induction fuel generalizing start count with
  | zero => omega
  | succ fuel ih =>
    dsimp only [tree,groupedIntervalShape]
    split_ifs with hcount
    · let z := groupIntervalRows q rem start count
      have hpos : 2 ≤ z := by
        have he : count = 1 := by omega
        dsimp [z]
        rw [he]
        exact hq.trans (by simpa using (groupIntervalRows_bounds q rem start 1).1)
      have hcast : ((z : ℝ) ≤ 3*((z/2 : ℕ) : ℝ)) := by exact_mod_cast (show z ≤ 3*(z/2) by omega)
      change (((z-1+1 : ℕ) : ℝ)) ≤ 3*(((z-1+1)/2 : ℕ) : ℝ)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ z)]
    · let l := count/2
      let r := count-l
      let tL := groupedIntervalShape q rem start l fuel
      let tR := groupedIntervalShape q rem (start+l) r fuel
      have hl : 0 < l := by dsimp [l]; omega
      have hr : 0 < r := by dsimp [r,l]; omega
      have h1 := ih start l hl (by dsimp [l]; omega)
      have h2 := ih (start+l) r hr (by dsimp [r,l]; omega)
      change (↑(tL.rows+tR.rows) : ℝ) ≤ 3*(groupedLeafSum _ tL+groupedLeafSum _ tR)
      push_cast
      linarith only [h1,h2]

/-- The root of the actual grouped tree has r rows and each child
has at most three fifths of them. -/
theorem groupedIntervalShape_root {q r : ℕ} (hq : 20 ≤ q) (hr : q*q ≤ r) :
    let tree := groupedIntervalShape q (r%q) 0 (r/q) (r/q)
    ∃ tL tR : MergeShape, tree = .split tL tR ∧
      tL.rows+tR.rows = r ∧ 5*tL.rows ≤ 3*r ∧ 5*tR.rows ≤ 3*r := by
  intro tree
  let n := r/q
  have hn : 20 ≤ n := hq.trans ((Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hr)
  obtain ⟨fuel,hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let l := n/2
  let rr := n-l
  let tL := groupedIntervalShape q (r%q) 0 l fuel
  let tR := groupedIntervalShape q (r%q) l rr fuel
  refine ⟨tL,tR,?_,?_⟩
  · change groupedIntervalShape q (r%q) 0 n n = _
    conv_lhs =>
      enter [5]
      rw [hfuel]
    rw [groupedIntervalShape, ite_eq_right (by omega : ¬ n ≤ 1)]
    simp only [tL,tR,l,rr, Nat.zero_add]
  · rw [groupedIntervalShape_rows _ _ _ _ _ (by omega) (by dsimp [l]; omega),
      groupedIntervalShape_rows _ _ _ _ _ (by omega) (by dsimp [rr,l]; omega)]
    exact grouped_root_halves hq hr


/-- Specialize the branch bound to the actual bisection of q- or
q+1-row groups. The branch sizes, total row count and count of pairs
are consequences of the construction. -/
theorem grouped_clip_mean_estimate {r q J B : ℕ} (hq : 20 ≤ q)
    (hr : q*q ≤ r) (hJ : 2 ≤ J)
    (mean failure err : MergeShape → ℝ)
    (μ gain M A C c κ δ : ℝ) (hgain : 0 ≤ gain) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : δ^(κ/2) ≤ 1/2) (hB : 2 ≤ (κ/2)*B)
    (hleaf : ∀ extra, μ*(.leaf extra : MergeShape).rows + gain*(((extra+1)/2 : ℕ) : ℝ) ≤
      mean (.leaf extra) + (err (.leaf extra)+2*M*failure (.leaf extra))*(.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, mean x+mean y ≤ mean (.split x y) +
      (err (.split x y)+2*M*failure (.split x y))*(.split x y : MergeShape).rows)
    (hroot : mean (groupedIntervalShape q (r%q) 0 (r/q) (r/q)) ≤ ((J*r/q : ℕ) : ℝ)+1)
    (herr : ∀ t, err t ≤ A*(t.rows : ℝ)^(-83/200 : ℝ))
    (hpoly : ∀ t, failure t ≤ 16*(δ/(t.rows : ℝ)^(J-1)) + C*t.rows*δ^(1+c) + 18*(t.rows : ℝ)^2*δ^2)
    (hexp : ∀ t, B ≤ t.rows → failure t ≤ δ^(κ*t.rows)) :
    μ+gain/3 ≤ (J : ℝ)/q + 1/(r : ℝ) +
      (A*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ)) +
        2*M*(80*(δ/(q : ℝ)^(J-1))+((C*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c 1))) := by
  let tree := groupedIntervalShape q (r%q) 0 (r/q) (r/q)
  have hq' : 0 < q := by omega
  have hcnt : 0 < r/q := hq'.trans_le ((Nat.le_div_iff_mul_le hq').mpr hr)
  have hr' : 0 < r := (Nat.mul_pos hq' hq').trans_le hr
  have hrows : tree.rows = r :=
    (groupedIntervalShape_rows q (r%q) 0 (r/q) (r/q) hq' hcnt).trans (groupIntervalRows_all hq' hr)
  have hg : GroupBranchGrowth q tree := groupedIntervalShape_growth q (r%q) 0 (r/q) (r/q) (by omega) hcnt
  have hh (path : List MergeShape) (hp : path ∈ completedBranches tree) (i : ℕ)
      (hi : i ∈ range path.length) :
      (q : ℝ)*(5/4)^i ≤ (path.getD i (.leaf 0)).rows ∧ i ≤ (path.getD i (.leaf 0)).rows := by
    have h := grouped_branch_geometric q tree hg path hp i (mem_range.mp hi)
    refine ⟨h,?_⟩
    have hq₄ : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
    have hiR : (0 : ℝ) ≤ i := by positivity
    have hbase := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/4 by norm_num) i
    rw [show (1 : ℝ)+1/4 = 5/4 by norm_num] at hbase
    have ht := mul_le_mul hq₄ hbase (show 0 ≤ (1 : ℝ)+(i : ℝ)*(1/4) by positivity)
      (show (0 : ℝ) ≤ q by positivity)
    exact_mod_cast (show (i : ℝ) ≤ (path.getD i (.leaf 0)).rows by linarith only [h, ht])
  have hroot' : mean tree ≤ ((J*tree.rows/q : ℕ) : ℝ)+1 := by
    rw [hrows]
    exact hroot
  have hresult := completed_branch_mean_bound tree J q B hq' hJ (hrows.symm ▸ hr')
    mean failure err (fun extra => (((extra+1)/2 : ℕ) : ℝ)) μ gain M A C c κ δ
    hgain hM hA hC hκ hδ hδ₁ hsmall hB
    (groupedIntervalShape_pairs q (r%q) 0 (r/q) (r/q) (by omega) hcnt le_rfl)
    hleaf hstep hroot' hh herr hpoly hexp
  rwa [hrows] at hresult

end WindowTree
