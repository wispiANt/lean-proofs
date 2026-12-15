module

public import Fusible.FrontierShift

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

abbrev firstParent : ℚ := 3073/1024
abbrev firstReference : ℚ := 6145/2048
private def chainTop (x : ℚ) : ℚ := x+4*gapOf x

private theorem pure_height_at_least_two {y : ℚ} (fy : IsFusible y) (y1 : 1≤y) : 2≤hmax y := by
  by_contra! bad
  obtain ⟨a,b,i,j,fa,fb,_,eq,hh⟩ := fusH_inv (fusH_hmax fy) (by linarith)
  have za := FusH.eq_zero ((show i=0 by omega) ▸ fa)
  have zb := FusH.eq_zero ((show j=0 by omega) ▸ fb)
  linarith

private theorem pure_cell_top_gain_step {y : ℚ} (fy : IsFusible y) (y1 : 1≤y) (n : ℕ)
    (hi : chainTop (cellR y n)<firstParent) :
    let x := cellR y n
    hmax (chainTop x)+hmax (T x)=hmax x+hmax (chainTop (T x)) ∧ chainTop (T x)<chainTop x := by
  intro x
  let k := hmax y+n+1
  have kt : gapOf y/2^n=bit k := by
    unfold k gapOf bit
    rw [show hmax y+n+1=hmax y+1+n by omega,pow_add]
    ring
  have xpos : 1 ≤ x := by
    dsimp only [x,cellR]
    linarith [div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ)≤2) : 1≤(2:ℚ)^n)]
  have lh : Limit x := Theorem6.edge_limit fy (by linarith) n
  have lht : IsFusible (chainTop x) := SE1.chain_top_fus lh.1 lh.2.1 lh.2.2
  have gi : InIv y (S y) x n := by
    apply iv_of fy n le_rfl
    rw [show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring]
    linarith [div_pos (gapOf_pos y) (show (0:ℚ)<2^n by positivity)]
  have xhi : x<firstParent := by dsimp only [x,chainTop] at *; linarith [gapOf_pos (cellR y n)]
  have hg := (good_first_band ⟨x,lh.1⟩ xhi _ _ _ gi).2
  rw [← T_eq gi] at hg
  change hmax x=hmax (T x)+1 at hg
  have hr : hmax y+k ≤ hmax (T x) := by
    have th : T x=y+1-bit k := by rw [T_cellR fy,kt]
    rw [th]
    exact le_hmax (GapA2.fusH_window (fusH_hmax fy) k)
  have size : k+1<hmax x-1 := by
    have := pure_height_at_least_two fy y1
    dsimp [k] at *
    omega
  have width : 4*gapOf x<gapOf y/2^(n+1) := by
    have q : 4*gapOf x=bit (hmax x-1) := by
      unfold gapOf bit
      rw [show hmax x+1=(hmax x-1)+2 by omega,pow_add]
      field_simp
      ring
    rw [q,show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring,kt,← Theorem6.bit_succ]
    exact Theorem6.bit_lt size
  have gu : InIv y (S y) (chainTop x) n := by
    apply iv_of fy
    · change x ≤ chainTop x
      unfold chainTop
      linarith [gapOf_pos x]
    · rw [show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring] at width ⊢
      change x+4*gapOf x < y+gapOf y+1-gapOf y/2^n/2
      linarith [show x=y+gapOf y+1-gapOf y/2^n from rfl]
  have hu := (good_first_band ⟨chainTop x,lht⟩ hi _ _ _ gu).2
  rw [← T_eq gu] at hu
  change hmax (chainTop x)=hmax (T (chainTop x))+1 at hu
  have et : T (chainTop x)=chainTop (T x) := by
    rw [T_of gu,T_of gi]
    have gap := SE1.gap_two hg.symm
    rw [T_of gi] at gap
    unfold chainTop
    rw [gap]
    ring
  rw [et] at hu
  exact ⟨by omega,et ▸ T_lt (by unfold chainTop; linarith [gapOf_pos x])⟩

private theorem pure_level_one_top_gain (m : ℕ) (pos : 0<m) :
    hmax (chainTop (Dp 2 m)) = hmax (Dp 2 m)+1 := by
  let x := Dp 2 m
  have hm : hmax x=2*m+2 := lemmaH_pow m
  have f := dp_fusible (C := 2) (by decide) m
  have bit_le : bit m≤1 := (Theorem6.bit_le (Nat.zero_le m)).trans (by norm_num [bit])
  have g : EnxLimit.Grid x m := gSub (gUp (n := 0) ⟨2,by norm_num⟩ (Nat.zero_le m)) (gPow m m le_rfl)
  have l : Limit x := ⟨f,by change 0<(2:ℚ)-bit m; linarith,
    RunLow32.not_succ_of_grid (q := hmax x-1) (by omega) (gUp g (by omega))⟩
  have fc : IsFusible (chainTop x) := SE1.chain_top_fus l.1 l.2.1 l.2.2
  let M := 2^m
  let N := 2^(m+1)-1
  have Mone : 1≤M := Nat.one_le_two_pow
  have Mtwo : 2≤M := by
    change (2:ℕ)^1 ≤ 2^m
    exact Nat.pow_le_pow_right (by decide) pos
  have eN : N=2*M-1 := by unfold N M; rw [pow_succ]; omega
  have power : (2:ℚ)^(2*m+1) = (2:ℚ)^m*(2:ℚ)^(m+1) := by
    rw [show 2*m+1=m+(m+1) by omega,pow_add]
  have d : 4*gapOf x=bit (2*m+1) := by
    unfold gapOf bit
    rw [hm,show 2*m+2+1=2*m+1+2 by omega,pow_add]
    field_simp
    ring
  have rep : 2-chainTop x = (N:ℚ)/2^(2*m+1) := by
    unfold chainTop
    rw [d]
    change 2-((2:ℚ)-bit m+bit (2*m+1))=(N:ℚ)/2^(2*m+1)
    unfold bit N
    rw [Nat.cast_sub Nat.one_le_two_pow, power]
    push_cast
    field_simp
    ring
  have bound := lemmaH fc (2*m+1) N (by omega) (by omega) rep
  have cnt : pc N=m+1 := pc_pow_sub_one (m+1)
  have lg : Nat.log 2 N=m := log_eq m N (by omega) (by omega)
  change hmax (chainTop x)=hmax x+1
  omega

private theorem pure_itinerary_top_gain {y : ℚ} {n d j l : ℕ} (w : CellItinerary 2 y n d j l) :
    chainTop (cellR y n)<firstParent → hmax (chainTop (cellR y n))=hmax (cellR y n)+1 := by
  intro bound
  induction w with
  | gate n =>
    norm_num at bound ⊢
    have h := pure_cell_top_gain_step R2.one_fus le_rfl n bound
    dsimp only at h
    have ep : T (cellR 1 n)=Dp 2 (hmax (1:ℚ)+1+n) := by
      rw [T_cellR R2.one_fus]; unfold Dp gapOf; rw [pow_add]; norm_num; ring
    rw [ep] at h
    have g := pure_level_one_top_gain (hmax (1:ℚ)+1+n) (by omega)
    have h := h.1
    omega
  | @succ b n d j l fb lo _ rec =>
    norm_num at lo
    have fs : IsFusible (S b) := (succ_eq fb).1
    have h := pure_cell_top_gain_step fs (show 1≤S b by unfold S; linarith [gapOf_pos b]) n bound
    dsimp only at h
    have et : T (cellR (S b) n)=cellR b (n+1) := by
      have ht : hmax (S b)=hmax b+1 := hmax_succ fb
      rw [T_cellR fs,SE1.gap_half ht]
      unfold S cellR
      ring
    rw [et] at h
    have gain := rec (h.2.trans bound)
    have h := h.1
    omega
  | @lim y n d j l fy ns lo _ rec =>
    rw [show ((2:ℕ):ℚ)-1=1 by norm_num] at lo
    have h := pure_cell_top_gain_step fy (show 1≤y by linarith [Theorem6.bit_pos (hmax y+n+1)]) n bound
    dsimp only at h
    have et : T (cellR y n)=cellR (y-bit (hmax y+n+1)) 0 := by
      rw [T_cellR fy]
      unfold cellR bit gapOf
      ring
    rw [et] at h
    have gain := rec (h.2.trans bound)
    have h := h.1
    omega

/-- The reference gains one height level at the accumulation point of its
limit sequence. This uses its pure itinerary to a one-bit deficit below 2. -/
theorem frontier_reference_top_gain :
    hmax (firstReference+4*gapOf firstReference)=hmax firstReference+1 := by
  have er : cellR (2:ℚ) 1=firstReference := by
    unfold cellR gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [firstReference]
  obtain ⟨d,j,l,it⟩ := counted_itinerary (C := 2) (by decide) Band.two_limit'.1 (by norm_num) 1
  rw [← er]
  apply pure_itinerary_top_gain it
  rw [er]
  have ns : 14≤hmax (6145/2048:ℚ)+1 := by have := first_ref_height_lower; omega
  have sm : gapOf (6145/2048:ℚ)≤bit 14 := Theorem6.bit_le ns
  change gapOf (6145/2048:ℚ)≤1/16384 at sm
  change (6145/2048:ℚ)+4*gapOf (6145/2048)<3073/1024
  linarith

/-- The next accumulation point leaves one possible extra height level. -/
theorem frontier_limit_cutoff_two_heights
    (height : hmax firstParent=hmax firstReference+1) :
    hmax FrontierLimitCutoff=hmax firstReference+2 ∨
      hmax FrontierLimitCutoff=hmax firstReference+3 := by
  have ⟨low,high⟩ := frontier_limit_cutoff_height_bounds height
  change hmax (firstReference+4*gapOf firstReference)+1 ≤ hmax FrontierLimitCutoff at low
  change hmax FrontierLimitCutoff ≤ hmax firstParent+2 at high
  rw [frontier_reference_top_gain] at low
  omega

/-- The point at the new accumulation either satisfies Good, or its height
exceeds its canonical reference height by exactly two. -/
theorem frontier_limit_cutoff_good_iff_height :
    Good FrontierLimitCutoff ↔ hmax FrontierLimitCutoff=hmax firstReference+2 := by
  rw [frontier_limit_cutoff_good_iff]
  change (_ = hmax (firstReference+4*gapOf firstReference)+1) ↔ _
  rw [frontier_reference_top_gain]

/-- The successor of the new accumulation stays in its first strip. -/
theorem frontier_limit_cutoff_successor_window (height : hmax firstParent=hmax firstReference+1) :
    InIv (2049/1024) (S (2049/1024)) (S FrontierLimitCutoff) 0 := by
  have ⟨rg,up⟩ := frontier_limit_cutoff_height_bounds height
  rw [frontier_reference_top_gain] at rg
  have hlb : hmax (6145/2048:ℚ)+2 ≤ hmax FrontierLimitCutoff := rg
  have hrn : 14≤hmax (6145/2048:ℚ)+1 := by have := first_ref_height_lower; omega
  have hqn : 14≤hmax FrontierLimitCutoff+1 := by omega
  have gr : gapOf (6145/2048:ℚ)≤bit 14 := Theorem6.bit_le hrn
  have gq : gapOf FrontierLimitCutoff≤bit 14 := Theorem6.bit_le hqn
  change gapOf (6145/2048:ℚ)≤1/16384 at gr
  change gapOf FrontierLimitCutoff≤1/16384 at gq
  apply frontier_first_strip
  · unfold S FrontierLimitCutoff
    change firstParent ≤ firstParent+2*gapOf firstReference+gapOf FrontierLimitCutoff
    linarith [gapOf_pos firstReference,gapOf_pos FrontierLimitCutoff]
  · unfold S
    change FrontierLimitCutoff+gapOf FrontierLimitCutoff < firstParent+1/4096
    unfold FrontierLimitCutoff
    change (3073/1024:ℚ)+2*gapOf (6145/2048)+gapOf FrontierLimitCutoff <
      (3073/1024:ℚ)+1/4096
    linarith

/-- At the next successor, the catalog membership question detects exactly
the unresolved extra level in the height of the new accumulation point. -/
theorem frontier_limit_cutoff_successor_membership_iff
    (height : hmax firstParent=hmax firstReference+1) :
    IsFusible (partner (2049/1024) (S (2049/1024)) (S FrontierLimitCutoff) 0) ↔
      hmax FrontierLimitCutoff=hmax firstReference+2 := by
  let r : ℚ := firstReference+4*gapOf firstReference
  have er : T FrontierLimitCutoff=r := frontier_limit_cutoff_reference
  have low : firstParent ≤ FrontierLimitCutoff := by
    unfold FrontierLimitCutoff
    change firstParent ≤ firstParent+2*gapOf firstReference
    linarith [gapOf_pos firstReference]
  have iv := frontier_shifted_window low le_rfl
  have rf := conj_7_1_through_frontier_limit_cutoff height iv
    (frontier_limit_cutoff_limit height).1 le_rfl
  rw [← T_eq iv,er] at rf
  have rp : partner (2049/1024) (S (2049/1024)) (S FrontierLimitCutoff) 0 =
      r+2*gapOf FrontierLimitCutoff := by
    change ref (S FrontierLimitCutoff) (2049/1024) 0 = _
    rw [frontier_first_strip_affine]
    unfold r S FrontierLimitCutoff
    ring
  rw [rp]
  constructor
  · intro f
    rcases frontier_limit_cutoff_two_heights height with exactHeight|tooHigh
    · exact exactHeight
    · have g : 2*gapOf FrontierLimitCutoff<gapOf r := by
        rw [Splits.two_gap]
        change bit (hmax FrontierLimitCutoff)<bit (hmax r+1)
        rw [show hmax r=hmax firstReference+1 from frontier_reference_top_gain]
        exact Theorem6.bit_lt (by omega)
      exact ((succ_eq rf).2 _ f ⟨by linarith [gapOf_pos FrontierLimitCutoff],
        by change r+2*gapOf FrontierLimitCutoff<r+gapOf r; linarith⟩).elim
  · intro exactHeight
    have g := SE1.gap_two (y := FrontierLimitCutoff) (z := r) (by
      rw [show hmax r=hmax firstReference+1 from frontier_reference_top_gain,exactHeight])
    rw [← g]
    exact (succ_eq rf).1

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_reference_top_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_two_heights
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_good_iff_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_successor_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_limit_cutoff_successor_membership_iff
