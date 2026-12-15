module

public import Fusible.EndpointRun

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

abbrev P : ℚ := 3073/1024
abbrev R : ℚ := 6145/2048
abbrev v : ℚ := 2049/1024

/-- The limit of the sequence obtained by taking the first later limit
repeatedly, starting at the first frontier. -/
def FrontierLimitCutoff : ℚ := P + 2 * gapOf R

/-- The j-th limit in that sequence, for a starting limit x. -/
def frontierLimitAt (x : ℚ) (j : ℕ) : ℚ :=
  x + 4 * gapOf x - (4 * gapOf x) / 2^j

private theorem frontier_limit_iterate {x : ℚ} (hx : Limit x) (j : ℕ) :
    Limit (frontierLimitAt x j) ∧ hmax (frontierLimitAt x j) = hmax x+j := by
  obtain ⟨fx,pos,ns,height⟩ := SE1.chain_pts hx.1 hx.2.1 hx.2.2 j
  exact ⟨⟨fx,pos,ns⟩,height⟩

private theorem frontier_limit_at_lt (x : ℚ) (j : ℕ) :
    frontierLimitAt x j < x+4*gapOf x := by
  unfold frontierLimitAt
  have pos := div_pos (show 0<4*gapOf x by linarith [gapOf_pos x])
    (show (0:ℚ)<2^j by positivity)
  linarith

private theorem frontier_endpoint_limit : Limit P := by
  convert Theorem6.add_one_limit frontier_window.1 using 1
  norm_num [P]

private theorem frontier_ref_limit : Limit R := by
  have h := Theorem6.edge_limit Band.two_limit'.1 (by norm_num : (0:ℚ)<2) 1
  have e : Theorem6.edge (2:ℚ) 1=R := by
    unfold Theorem6.edge Theorem6.S gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [R]
  rwa [e] at h

private theorem frontier_limit_cutoff_eq (h : hmax P=hmax R+1) :
    FrontierLimitCutoff=P+4*gapOf P := by
  unfold FrontierLimitCutoff
  rw [SE1.gap_two h.symm]
  ring

private theorem frontier_base_gap : gapOf v=1/2048 := by
  have h : hmax (Theorem6.S 2) = hmax (2:ℚ)+1 := hmax_succ Band.two_limit'.1
  rw [Theorem6.LemmaT.S_two,Theorem6.LemmaT.hmax_two] at h
  unfold gapOf
  rw [h]
  norm_num

/-- Every perturbation by less than 1/4096 stays in the first strip
based at the successor of 2. -/
theorem frontier_first_strip {q : ℚ} (low : P≤q) (high : q<P+1/4096) :
    InIv v (S v) q 0 := by
  apply iv_of frontier_window.1 <;> rw [frontier_base_gap] <;> norm_num [P,v] at *
  · exact low
  · exact high

/-- The extended interval is contained in the first strip. -/
theorem frontier_shifted_window {q : ℚ} (low : P≤q) (high : q≤FrontierLimitCutoff) :
    InIv v (S v) q 0 := by
  have n : 14≤hmax (6145/2048:ℚ)+1 := by have := first_ref_height_lower; omega
  have sm : gapOf (6145/2048:ℚ)≤bit 14 := Theorem6.bit_le n
  change gapOf (6145/2048:ℚ)≤1/16384 at sm
  apply frontier_first_strip low
  change q≤(3073/1024:ℚ)+2*gapOf (6145/2048) at high
  change q < (3073/1024:ℚ)+1/4096
  linarith

/-- The reference changes by twice the perturbation on the entire strip. -/
theorem frontier_first_strip_affine (q : ℚ) : ref q v 0 = R+2*(q-P) := by
  calc
    _ = ref P v 0+2*(q-P) := by unfold ref partner; ring
    _ = _ := by rw [frontier_reference]

/-- Non-HIGH splits retain their exact reference bound throughout the first
strip, subject only to the induction hypothesis below the new parent. -/
theorem frontier_first_strip_nonHigh {q F G : ℚ} (s : Split q F G)
    (low : P≤q) (high : q<P+1/4096) (ih : IH q) (outside : F<1025/512) :
    max (hmax F) (hmax G) ≤ hmax (R+2*(q-P)) := by
  have iv := frontier_first_strip low high
  have hq := s.value ▸ IsFusible.fuse _ _ s.left s.right s.valid
  have zz : z q = 1025/512 := by
    unfold z
    rw [(Barrier.spec iv).1,frontier_base_gap]
    norm_num [v]
  have pr := nonHighBounds hq ih ((show (21/8:ℚ)≤P by norm_num [P]).trans low) s
    (zz.symm ▸ outside)
  rw [T_eq iv] at pr
  change hmax F ≤ hmax (ref q v 0) ∧ hmax G ≤ hmax (ref q v 0) at pr
  rw [frontier_first_strip_affine q] at pr
  exact max_le pr.1 pr.2

/-- The fixed-window affine partner map sends the entire limit sequence
starting at P0 to that starting at R0. -/
theorem frontier_limit_iterate_reference (h : hmax P=hmax R+1) (j : ℕ) :
    ref (frontierLimitAt P j) v 0 = frontierLimitAt R j := by
  rw [frontier_first_strip_affine]
  unfold frontierLimitAt
  rw [SE1.gap_two h.symm]
  ring

/-- Height credit remains exactly one at every limit reached by finite
iteration of the first-later-limit operation. -/
theorem frontier_limit_iterate_height (h : hmax P=hmax R+1) (j : ℕ) :
    hmax (frontierLimitAt P j) = hmax (T (frontierLimitAt P j))+1 := by
  have lo : P≤frontierLimitAt P j := by
    unfold frontierLimitAt
    have le := div_le_self (show 0≤4*gapOf P by linarith [gapOf_pos P])
      (show (1:ℚ)≤2^j from one_le_pow₀ (by norm_num))
    linarith
  have hi : frontierLimitAt P j ≤ FrontierLimitCutoff := by
    rw [frontier_limit_cutoff_eq h]
    exact (frontier_limit_at_lt P j).le
  have e : T (frontierLimitAt P j) = ref (frontierLimitAt P j) v 0 := T_eq (frontier_shifted_window lo hi)
  rw [e,frontier_limit_iterate_reference h,(frontier_limit_iterate frontier_endpoint_limit j).2,
    (frontier_limit_iterate frontier_ref_limit j).2,h]
  omega

private theorem frontier_limit_accumulation {x : ℚ} (lim : Limit x) : Limit (x+4*gapOf x) :=
  ⟨SE1.chain_top_fus lim.1 lim.2.1 lim.2.2,by linarith [lim.2.1,gapOf_pos x],
    SE1.chain_top_ns lim.1 lim.2.1 lim.2.2⟩

/-- The larger accumulation point is occupied and is a limit. -/
theorem frontier_limit_cutoff_limit (h : hmax P=hmax R+1) : Limit FrontierLimitCutoff := by
  rw [frontier_limit_cutoff_eq h]
  exact frontier_limit_accumulation frontier_endpoint_limit

private theorem frontier_limit_cutoff_window :
    InIv v (S v) FrontierLimitCutoff 0 :=
  frontier_shifted_window (by unfold FrontierLimitCutoff; linarith [gapOf_pos R]) le_rfl

/-- At the larger cutoff, the reference is the accumulation point of the
corresponding limit sequence starting at R0. -/
theorem frontier_limit_cutoff_reference :
    T FrontierLimitCutoff=R+4*gapOf R := by
  rw [T_eq frontier_limit_cutoff_window]
  change ref FrontierLimitCutoff v 0 = _
  rw [frontier_first_strip_affine]
  unfold FrontierLimitCutoff
  ring

/-- The exact height identity still needed at the larger cutoff. Its
reference is fusible independently of the endpoint height. -/
theorem frontier_limit_cutoff_good_iff :
    Good FrontierLimitCutoff ↔ hmax FrontierLimitCutoff=hmax (R+4*gapOf R)+1 := by
  constructor
  · intro good
    have inst := (good _ _ _ frontier_limit_cutoff_window).2
    rw [← T_eq frontier_limit_cutoff_window,frontier_limit_cutoff_reference] at inst
    exact inst
  · intro eq x y n iv
    rw [← T_eq iv, frontier_limit_cutoff_reference]
    exact ⟨(frontier_limit_accumulation frontier_ref_limit).1,eq⟩

/-- The next limit has the expected height identity. -/
theorem frontier_next_limit_height (height : hmax P=hmax R+1) :
    hmax EndpointRunCutoff = hmax (R+2*gapOf R)+1 := by
  have h := frontier_limit_iterate_height height 1
  have rp := frontier_limit_iterate_reference height 1
  have vp : frontierLimitAt P 1=EndpointRunCutoff := by
    unfold frontierLimitAt EndpointRunCutoff
    rw [SE1.gap_two height.symm]
    ring
  have vr : frontierLimitAt R 1=R+2*gapOf R := by unfold frontierLimitAt; ring
  have lo : P≤frontierLimitAt P 1 := by rw [vp]; unfold EndpointRunCutoff; linarith [gapOf_pos R]
  have hi : frontierLimitAt P 1≤FrontierLimitCutoff := by
    rw [frontier_limit_cutoff_eq height]
    exact (frontier_limit_at_lt P 1).le
  have et : T (frontierLimitAt P 1)=ref (frontierLimitAt P 1) v 0 :=
    T_eq (frontier_shifted_window lo hi)
  rwa [et,rp,vp,vr] at h

/-- Canonical fusion gives a lower bound at the accumulation point. The
general second-limit upper bound caps the possible height increase. -/
theorem frontier_limit_cutoff_height_bounds (height : hmax P=hmax R+1) :
    hmax (R+4*gapOf R)+1 ≤ hmax FrontierLimitCutoff ∧
      hmax FrontierLimitCutoff ≤ hmax P+2 := by
  have lim := frontier_endpoint_limit
  have upper := R2.r2w P lim.1 lim.2.1 lim.2.2
  have rlim := frontier_limit_accumulation frontier_ref_limit
  have tr : T FrontierLimitCutoff=ref FrontierLimitCutoff v 0 := T_eq frontier_limit_cutoff_window
  have r : IsFusible (ref FrontierLimitCutoff v 0) := by
    rw [← tr,frontier_limit_cutoff_reference]
    exact rlim.1
  have lb : hmax (R+4*gapOf R)+1 ≤ hmax FrontierLimitCutoff := by
    have iv := frontier_limit_cutoff_window
    have eqCanon : hmax (ref FrontierLimitCutoff v 0)+1 ≤ hmax FrontierLimitCutoff := by
      have vlo : Theorem6.edge v 0 ≤ FrontierLimitCutoff := by
        simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.1
      have vhi : FrontierLimitCutoff < Theorem6.edge v (0+1) := by
        simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.2
      obtain ⟨leg,eqFuse⟩ := Theorem6.window_fusion vlo vhi
      exact (Splits.fuse_lb (Splits.sj_fus iv.1 1).1 r leg eqFuse.symm).2.2
    rw [← tr,frontier_limit_cutoff_reference] at eqCanon
    exact eqCanon
  rw [← frontier_limit_cutoff_eq height] at upper
  exact ⟨lb, upper⟩

/-- Both sequences have the same limit and successor indices under the
affine partner map. This proves Good everywhere short of the accumulation. -/
theorem good_below_frontier_limit_cutoff (height : hmax P=hmax R+1) :
    ∀ q : ℚ, IsFusible q → q < FrontierLimitCutoff → Good q := by
  intro q fq hi
  by_cases below : q<P
  · exact good_first_band ⟨q,fq⟩ below
  have low : P≤q := le_of_not_gt below
  have hi' : q<P+4*gapOf P := (frontier_limit_cutoff_eq height) ▸ hi
  have p := frontier_endpoint_limit
  obtain ⟨i,j,e,hq⟩ := SE1.chain_mem p.1 p.2.1 p.2.2 fq low hi'
  change q=frontierLimitAt P i+2*(gapOf P/2^i)*(1-1/2^j) at e
  have rh := frontier_limit_iterate frontier_ref_limit i
  have rf := Splits.sj_fus rh.1.1 j
  have eL : R+2*(frontierLimitAt P i-P)=frontierLimitAt R i := by
    rw [← frontier_first_strip_affine,frontier_limit_iterate_reference height]
  have value : ref q v 0 = Splits.sj (frontierLimitAt R i) j := by
    rw [frontier_first_strip_affine,e,Splits.sj_eq,← Splits.two_gap,SE1.gap_pow i rh.2,← eL,
      SE1.gap_two height.symm]
    ring
  intro x y n iv
  rw [← T_eq iv,T_eq (frontier_shifted_window low hi.le)]
  change IsFusible (ref q v 0) ∧ hmax q = hmax (ref q v 0)+1
  rw [value,rf.2,rh.2,hq,height]
  exact ⟨rf.1,by omega⟩

/-- Catalog membership extends inclusively to the larger accumulation point. -/
theorem conj_7_1_through_frontier_limit_cutoff (height : hmax P=hmax R+1)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (fq : IsFusible q)
    (qbound : q ≤ FrontierLimitCutoff) : IsFusible (partner x y q n) := by
  exact membership fq iv fun t ft lt => good_below_frontier_limit_cutoff height t ft (lt.trans_le qbound)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_iterate_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_frontier_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_through_frontier_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_first_strip_nonHigh
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_good_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_next_limit_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_height_bounds
