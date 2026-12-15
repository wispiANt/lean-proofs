module

public import Fusible.FrontierReferenceGain
public import Fusible.RankTwo

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section


/-- The accumulation point reached by iterating the intervals priced by
the rank-two limit theorem. -/
def FrontierRankThreeCutoff : ℚ := P+4*gapOf R

private def point (x : ℚ) (j : ℕ) : ℚ := x+8*gapOf x-8*gapOf x/2^j

private theorem point_zero (x : ℚ) : point x 0=x := by simp [point]

private theorem point_lb (x : ℚ) (j : ℕ) : x≤point x j := by
  have l := div_le_self (show 0≤8*gapOf x by linarith [gapOf_pos x])
    (show (1:ℚ)≤2^j from one_le_pow₀ (by norm_num))
  unfold point
  linarith

private theorem point_ub (x : ℚ) (j : ℕ) : point x j<x+8*gapOf x := by
  have p := div_pos (show 0<8*gapOf x by linarith [gapOf_pos x])
    (show (0:ℚ)<2^j by positivity)
  unfold point
  linarith

private theorem point_step {x : ℚ} {j : ℕ} (height : hmax (point x j)=hmax x+j) :
    point x (j+1)=point x j+4*gapOf (point x j) := by
  rw [SE1.gap_pow j height]
  unfold point
  rw [pow_succ]
  ring

private theorem point_approach {x q : ℚ} (hi : q<x+8*gapOf x) : ∃ j, q<point x j := by
  have p : 0<8*gapOf x := by linarith [gapOf_pos x]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0<x+8*gapOf x-q by linarith) p) (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at hj
  have bound := (lt_div_iff₀ p).mp hj
  refine ⟨j,?_⟩
  unfold point
  rw [div_eq_mul_one_div]
  linarith

private theorem rank_two_top {x : ℚ} (l : Limit x) : Limit (x+4*gapOf x) :=
  ⟨SE1.chain_top_fus l.1 l.2.1 l.2.2,by linarith [l.2.1,gapOf_pos x],
    SE1.chain_top_ns l.1 l.2.1 l.2.2⟩

private theorem gap_size : gapOf (6145/2048:ℚ)≤1/32768 := by
  have h : 15≤hmax (6145/2048:ℚ)+1 := by have := first_ref_height_lower; omega
  exact (show gapOf (6145/2048:ℚ)≤bit 15 from Theorem6.bit_le h)

private theorem ref_range (j : ℕ) : point R j<P := by
  have ru := point_ub R j
  change point R j < (6145/2048:ℚ)+8*gapOf (6145/2048) at ru
  change point R j<(3073/1024:ℚ)
  linarith [gap_size]

private theorem cutoff_eq (h : hmax P=hmax R+1) : FrontierRankThreeCutoff=P+8*gapOf P := by
  unfold FrontierRankThreeCutoff
  rw [SE1.gap_two h.symm]
  ring

private theorem cutoff_range : FrontierRankThreeCutoff<P+1/4096 := by
  unfold FrontierRankThreeCutoff
  change (3073/1024:ℚ)+4*gapOf (6145/2048)<(3073/1024:ℚ)+1/4096
  linarith [gap_size]

private theorem ref_initial : Limit R := by
  have er : Theorem6.edge (2:ℚ) 1=R := by
    unfold Theorem6.edge Theorem6.S gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [R]
  rw [← er]
  exact Theorem6.edge_limit Band.two_limit'.1 (by norm_num) 1

private theorem parent_initial : Limit P := by
  convert Theorem6.add_one_limit frontier_window.1 using 1
  norm_num [P]

private theorem ref_point (j : ℕ) :
    Limit (point R j) ∧ hmax (point R j)=hmax R+j ∧
      EnxLimit.Grid (point R j) (hmax (point R j)-2) := by
  have H : 715≤hmax R := first_ref_height_lower
  induction j with
  | zero =>
    rw [point_zero]
    exact ⟨ref_initial,by omega,gUp (n := 11) ⟨6145,by norm_num [R]⟩ (by omega)⟩
  | succ j ih =>
    obtain ⟨lim,height,grid⟩ := ih
    have e := point_step height
    have nz : 1<point R j := (show (1:ℚ)<R by norm_num [R]).trans_le (point_lb R j)
    have limNext : Limit (point R (j+1)) := e.symm ▸ rank_two_top lim
    have ebit : 4*gapOf (point R j)=bit (hmax (point R j)-1) := by
      unfold gapOf bit
      rw [show hmax (point R j)+1=(hmax (point R j)-1)+2 by omega,pow_add]
      field_simp
      ring
    have grow := right_grid_gain (P := P) (fun t ft lt => good_first_band ⟨t,ft⟩ lt)
      nz.le grid limNext.1 (by rw [e]; linarith [gapOf_pos (point R j)])
      (by
        rw [e,ebit]
        have le : bit (hmax (point R j)-1)<bit (hmax (point R j)-2) :=
          Theorem6.bit_lt (by omega)
        linarith) (ref_range (j+1))
    have bound := R2.rank_two_height lim.1 nz lim.2.2
    rw [← e] at bound
    have heightNext : hmax (point R (j+1))=hmax R+(j+1) := by omega
    refine ⟨limNext,heightNext,?_⟩
    have t := gAdd (gUp grid (show hmax (point R j)-2≤hmax (point R (j+1))-2 by omega))
      (gPow (hmax (point R j)-1) (hmax (point R (j+1))-2) (by omega))
    have val : point R (j+1)=point R j+1/2^(hmax (point R j)-1) := by
      rw [e,ebit]
    exact val.symm ▸ t

private theorem point_reference (h : hmax P=hmax R+1) (j : ℕ) :
    ref (point P j) v 0=point R j := by
  rw [frontier_first_strip_affine]
  unfold point
  rw [SE1.gap_two h.symm]
  ring

private theorem canonical_lower {q : ℚ} (iv : InIv v (S v) q 0) (f : IsFusible (ref q v 0)) :
    hmax (ref q v 0)+1≤hmax q := by
  have lo : Theorem6.edge v 0≤q := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : q<Theorem6.edge v (0+1) := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.2
  obtain ⟨legal,val⟩ := Theorem6.window_fusion lo hi
  exact (Splits.fuse_lb (Splits.sj_fus iv.1 1).1 f legal val.symm).2.2

private theorem parent_point (h : hmax P=hmax R+1) (j : ℕ) :
    Limit (point P j) ∧ hmax (point P j)=hmax P+j := by
  induction j with
  | zero => rw [point_zero,Nat.add_zero]; exact ⟨parent_initial,rfl⟩
  | succ j ih =>
    have e := point_step ih.2
    have lr := ref_point (j+1)
    have fp : IsFusible (ref (point P (j+1)) v 0) := (point_reference h (j+1)).symm ▸ lr.1.1
    have hi := point_ub P (j+1)
    rw [← cutoff_eq h] at hi
    have lb := canonical_lower (frontier_first_strip (point_lb P (j+1)) (hi.trans cutoff_range)) fp
    rw [point_reference h (j+1),lr.2.1] at lb
    have cap := R2.rank_two_height ih.1.1
      ((show (1:ℚ)<P by norm_num [P]).trans_le (point_lb P j)) ih.1.2.2
    rw [← e] at cap
    exact ⟨e.symm ▸ rank_two_top ih.1,by omega⟩

private theorem point_interval {q : ℚ} (h : hmax P=hmax R+1)
    (above : P≤q) (below : q<FrontierRankThreeCutoff) :
    ∃ j, point P j≤q ∧ q<point P j+4*gapOf (point P j) := by
  rw [cutoff_eq h] at below
  have e := point_approach below
  have ht := Nat.find_spec e
  rcases eq : Nat.find e with _|j
  · rw [eq,point_zero] at ht
    linarith
  · have before := Nat.find_min e (show j<Nat.find e by omega)
    rw [eq,point_step (parent_point h j).2] at ht
    exact ⟨j,le_of_not_gt before,ht⟩

/-- The rank-two chains cover the open extended interval from the left.
At a chain join we use the chain ending at the join. -/
theorem frontier_rank_three_left_phase {q : ℚ} (h : hmax P=hmax R+1)
    (lo : P<q) (hi : q<FrontierRankThreeCutoff) :
    ∃ a, Limit a ∧ a<q ∧ q≤a+4*gapOf a := by
  rw [cutoff_eq h] at hi
  have e : ∃ j, q≤point P j := by
    obtain ⟨j,jp⟩ := point_approach hi
    exact ⟨j,jp.le⟩
  have ht := Nat.find_spec e
  rcases eq : Nat.find e with _|j
  · rw [eq,point_zero] at ht
    exact (not_le_of_gt lo ht).elim
  · have before := Nat.find_min e (show j<Nat.find e by omega)
    have phase := parent_point h j
    rw [eq,point_step phase.2] at ht
    exact ⟨point P j,phase.1,lt_of_not_ge before,ht⟩

/-- Strong rank two prices the original interval's accumulation point
and all the successive rank-two chains until the next accumulation. -/
theorem good_below_frontier_rank_three (h : hmax P=hmax R+1) :
    ∀ q : ℚ, IsFusible q → q<FrontierRankThreeCutoff → Good q := by
  intro q fq hi
  by_cases below : q<P
  · exact good_first_band ⟨q,fq⟩ below
  have lo : P≤q := le_of_not_gt below
  obtain ⟨j,low,high⟩ := point_interval h lo hi
  let x := point P j
  let r := point R j
  obtain ⟨px,hx⟩ := parent_point h j
  obtain ⟨lr,hr,_⟩ := ref_point j
  have eqh : hmax x=hmax r+1 := by unfold x r; omega
  obtain ⟨i,n,e,hq⟩ := SE1.chain_mem px.1 px.2.1 px.2.2 fq low high
  let a := frontierLimitAt x i
  let b := frontierLimitAt r i
  change q=a+2*(gapOf x/2^i)*(1-1/2^n) at e
  obtain ⟨fb,_,_,hb⟩ := SE1.chain_pts lr.1 lr.2.1 lr.2.2 i
  change IsFusible b at fb
  change hmax b=hmax r+i at hb
  have bn := Splits.sj_fus fb n
  have rr : R+2*(x-P)=r := (frontier_first_strip_affine x).symm.trans (point_reference h j)
  have re : ref q v 0=Splits.sj b n := by
    rw [frontier_first_strip_affine,e,Splits.sj_eq,← Splits.two_gap,SE1.gap_pow i hb]
    unfold a b frontierLimitAt
    rw [SE1.gap_two eqh.symm,← rr]
    ring
  intro a₀ b₀ n₀ iv
  rw [← T_eq iv,T_eq (frontier_first_strip lo (hi.trans cutoff_range))]
  change IsFusible (ref q v 0) ∧ hmax q=hmax (ref q v 0)+1
  rw [re,bn.2,hb,hq]
  change IsFusible (Splits.sj b n) ∧ hmax x+i+n=hmax r+i+n+1
  exact ⟨bn.1,by omega⟩

/-- Partner membership reaches the next accumulation point, inclusive. -/
theorem conj_7_1_through_frontier_rank_three (h : hmax P=hmax R+1)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (fq : IsFusible q)
    (bound : q≤FrontierRankThreeCutoff) : IsFusible (partner x y q n) :=
  membership fq iv fun t ft lt => good_below_frontier_rank_three h t ft (lt.trans_le bound)

private theorem point_limit {x : ℚ} (limits : ∀ j, Limit (point x j)) : Limit (x+8*gapOf x) := by
  have start : Limit x := by simpa only [point_zero] using limits 0
  have pos : 0<x+8*gapOf x := by linarith [start.2.1,gapOf_pos x]
  have fc : IsFusible (x+8*gapOf x) := by
    obtain ⟨p,fp,le,largest⟩ := exists_pred pos.le
    rcases le.eq_or_lt with e|lt
    · exact e ▸ fp
    · obtain ⟨j,jp⟩ := point_approach lt
      exact (not_le_of_gt jp (largest _ (limits j).1 (point_ub x j).le)).elim
  refine ⟨fc,pos,?_⟩
  rintro ⟨p,fp,e⟩
  obtain ⟨j,closer⟩ := point_approach (show p<x+8*gapOf x by linarith [gapOf_pos p])
  exact (succ_eq fp).2 _ (limits j).1 ⟨closer,e ▸ point_ub x j⟩

/-- The new accumulation is attained and is a limit. -/
theorem frontier_rank_three_cutoff_limit (h : hmax P=hmax R+1) : Limit FrontierRankThreeCutoff := by
  rw [cutoff_eq h]
  exact point_limit fun j => (parent_point h j).1

/-- The corresponding reference accumulation is also an occupied limit. -/
theorem frontier_rank_three_reference_limit : Limit (R+8*gapOf R) :=
  point_limit fun j => (ref_point j).1

private theorem cutoff_window : InIv v (S v) FrontierRankThreeCutoff 0 :=
  frontier_first_strip (by unfold FrontierRankThreeCutoff; linarith [gapOf_pos R]) cutoff_range

/-- The reference at the new accumulation is the corresponding
accumulation of the reference limits. -/
theorem frontier_rank_three_cutoff_reference : T FrontierRankThreeCutoff=R+8*gapOf R := by
  rw [T_eq cutoff_window]
  change ref FrontierRankThreeCutoff v 0=_
  rw [frontier_first_strip_affine]
  unfold FrontierRankThreeCutoff
  ring

/-- The exact height required to continue at the new accumulation. -/
theorem frontier_rank_three_cutoff_good_iff :
    Good FrontierRankThreeCutoff ↔ hmax FrontierRankThreeCutoff=hmax (R+8*gapOf R)+1 := by
  constructor
  · intro good
    have h := (good _ _ _ cutoff_window).2
    rw [← T_eq cutoff_window,frontier_rank_three_cutoff_reference] at h
    exact h
  · intro eq a b n iv
    rw [← T_eq iv,frontier_rank_three_cutoff_reference]
    exact ⟨frontier_rank_three_reference_limit.1,eq⟩

/-- A rank-two step from any limit in the covered interval ends at the
next member of the sequence. Such steps cannot price its accumulation. -/
theorem frontier_rank_two_step_stays_below (h : hmax P=hmax R+1)
    {q : ℚ} (lim : Limit q) (lo : P≤q) (hi : q<FrontierRankThreeCutoff) :
    q+4*gapOf q<FrontierRankThreeCutoff := by
  obtain ⟨j,low,high⟩ := point_interval h lo hi
  let x := point P j
  have ph := parent_point h j
  obtain ⟨i,n,eq,hq⟩ := SE1.chain_mem ph.1.1 ph.1.2.1 ph.1.2.2 lim.1 low high
  let a := frontierLimitAt x i
  obtain ⟨fa,_,_,ha⟩ := SE1.chain_pts ph.1.1 ph.1.2.1 ph.1.2.2 i
  change IsFusible a at fa
  change hmax a=hmax x+i at ha
  change q=a+2*(gapOf x/2^i)*(1-1/2^n) at eq
  have eqRun : q=Splits.sj a n := by
    rw [eq,Splits.sj_eq,← Splits.two_gap,SE1.gap_pow i ha]
    ring
  cases n with
  | zero =>
    rw [RunWords.sj_zero] at eqRun
    have e : q+4*gapOf q=point P (j+1) := by
      rw [eqRun,SE1.gap_pow i ha,point_step ph.2]
      unfold a frontierLimitAt x
      ring
    rw [e,cutoff_eq h]
    exact point_ub P (j+1)
  | succ n =>
    exact (lim.2.2 (eqRun ▸ Theorem6.run_point_succ' fa n)).elim

/-- The first successor-run accumulation from the previous theorem has Good
by strong rank two. -/
theorem frontier_limit_cutoff_good (h : hmax P=hmax R+1) : Good FrontierLimitCutoff := by
  have less : FrontierLimitCutoff<FrontierRankThreeCutoff := by
    unfold FrontierLimitCutoff FrontierRankThreeCutoff
    change P+2*gapOf R<P+4*gapOf R
    linarith [gapOf_pos R]
  exact good_below_frontier_rank_three h _ (frontier_limit_cutoff_limit h).1 less

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_frontier_rank_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_through_frontier_rank_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_cutoff_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_good
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_two_step_stays_below
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_cutoff_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_cutoff_good_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_left_phase
