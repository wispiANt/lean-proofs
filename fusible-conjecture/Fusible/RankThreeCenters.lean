module

public import Fusible.AffineCanonicalHeight
public import Fusible.GlobalReflectStrip

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

abbrev D10 : ℚ := 3071/1024
private abbrev D11 : ℚ := 6143/2048
private abbrev H : ℕ := hmax R

/-- The displacement of the rank-three test point from the original parent. -/
def rankThreeTestShift : ℚ := 4*gapOf R+gapOf R/8

theorem rank_three_test_shift_positive : 0<rankThreeTestShift := by
  unfold rankThreeTestShift
  linarith [gapOf_pos R]

theorem rank_three_test_shift_bound : 2*rankThreeTestShift<bit 23 := by
  have h : 28≤H+1 := by have h : 715≤H := first_ref_height_lower; omega
  have small : gapOf R≤bit 28 := Theorem6.bit_le h
  unfold rankThreeTestShift
  norm_num [bit] at *
  linarith

private theorem reference_small_gap : 16*gapOf R=bit (H-3) := by
  have h : 3≤H := by have h : 715≤H := first_ref_height_lower; omega
  unfold gapOf bit
  rw [show H+1=(H-3)+4 by omega,pow_add]
  field_simp
  ring

private theorem rank_three_small_shift_no_fusible {W δ : ℚ} (nonneg : 0≤W)
    (gw : EnxLimit.Grid W 23) (dpos : 0<δ) (du : δ≤2*rankThreeTestShift)
    (price : IsFusible W → hmax W+4≤H) : ¬IsFusible (W+δ) := by
  intro occ
  have gridRoom := rank_three_test_shift_bound
  have f : IsFusible W := Shape.rounded occ gw nonneg
    (by change W-bit 23<W+δ; linarith [bit_pos 23])
    (by change W+δ<W+bit 23; linarith)
  have gap : 16*gapOf R≤gapOf W := by
    rw [reference_small_gap]
    exact Theorem6.bit_le (by have := price f; omega)
  unfold rankThreeTestShift at du
  exact (succ_eq f).2 _ occ ⟨by linarith,by change W+δ<W+gapOf W; linarith [gapOf_pos R]⟩

/-- Any positive displacement at most twice the test displacement leaves
an occupied grid point at or below 3 − 2⁻¹⁰ in its immediate gap. -/
theorem rank_three_early_center_vacant {W δ : ℚ}
    (lo : 2≤W) (hi : W≤D10) (gw : EnxLimit.Grid W 23)
    (dpos : 0<δ) (du : δ≤2*rankThreeTestShift) :
    ¬IsFusible (W+δ) := by
  apply rank_three_small_shift_no_fusible (by linarith) gw dpos du
  intro f
  have pay := frontier_grid_price_23 f lo hi gw
  change hmax W+156≤H at pay
  omega

/-- Three also has enough separate height credit for the same gap test. -/
theorem rank_three_three_vacant {δ : ℚ} (dpos : 0<δ) (du : δ≤2*rankThreeTestShift) :
    ¬IsFusible (3+δ) := by
  apply rank_three_small_shift_no_fusible (by norm_num) ⟨25165824,by norm_num⟩ dpos du
  intro _
  have pt := frontier_price_three
  change hmax (3:ℚ)+155≤H at pt
  omega

private theorem before_three_height : hmax D11+1=H := by
  change hmax D11+1=hmax (6145/2048:ℚ)
  rw [first_ref_height, show D11=Dp 3 11 by norm_num [D11,Dp,bit]]

private theorem before_three_gap : gapOf D11=2*gapOf R :=
  SE1.gap_two before_three_height

private theorem before_three_limit : Limit D11 := by
  have f : IsFusible D11 := by
    convert dp_fusible (C := 3) (by decide) 11 using 1
    norm_num [D11,Dp,bit]
  have h : 715≤hmax R := first_ref_height_lower
  have grid : EnxLimit.Grid D11 11 := ⟨6143,by norm_num [D11]⟩
  exact ⟨f,by norm_num [D11],RunLow32.not_succ_of_grid (q := hmax D11-1) (by
    have ht := before_three_height
    change hmax D11+1=hmax R at ht
    omega) (gUp grid (by have ht := before_three_height; change hmax D11+1=hmax R at ht; omega))⟩

private theorem reference_limit : Limit R := by
  have h := Theorem6.edge_limit Band.two_limit'.1 (by norm_num : (0:ℚ)<2) 1
  have e : Theorem6.edge (2:ℚ) 1=R := by
    unfold Theorem6.edge Theorem6.S gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [R]
  rwa [e] at h

private theorem rank_three_before_three_vacant :
    ¬IsFusible (D11+rankThreeTestShift) := by
  have h := SE1.lim_full before_three_limit.1 before_three_limit.2.1 before_three_limit.2.2
  have f := (SE1.runlim_ns before_three_limit.1).1
  have gap : gapOf (D11+2*gapOf D11)=gapOf R := by
    rw [SE1.gap_half h]
    rw [before_three_gap]
    ring
  intro occ
  apply (succ_eq f).2 _ occ
  unfold rankThreeTestShift
  refine ⟨by rw [before_three_gap]; linarith [gapOf_pos R],?_⟩
  change D11+(4*gapOf R+gapOf R/8)<D11+2*gapOf D11+gapOf (D11+2*gapOf D11)
  rw [gap,before_three_gap]
  linarith [gapOf_pos R]

private theorem rank_three_reference_center_vacant :
    ¬IsFusible (R+rankThreeTestShift) := by
  have h := frontier_reference_top_gain
  change hmax (R+4*gapOf R)=H+1 at h
  have f := SE1.chain_top_fus reference_limit.1 reference_limit.2.1 reference_limit.2.2
  have gap := SE1.gap_half h
  intro occ
  apply (succ_eq f).2 _ occ
  unfold rankThreeTestShift
  refine ⟨by linarith [gapOf_pos R],?_⟩
  change R+(4*gapOf R+gapOf R/8)<R+4*gapOf R+gapOf (R+4*gapOf R)
  rw [gap]
  linarith [gapOf_pos R]

/-- All word centers of the first endpoint table are vacant at the test
displacement. The exceptional 11-grid points use their exact successor gaps. -/
theorem rank_three_word_center_vacant {W : ℚ} (lo : 2≤W) (hi : W≤R)
    (gw : EnxLimit.Grid W 11) : ¬IsFusible (W+rankThreeTestShift) := by
  have tpos := rank_three_test_shift_positive
  by_cases low : W≤D10
  · exact rank_three_early_center_vacant lo low (gUp gw (by decide)) tpos (by linarith)
  obtain ⟨j,hj⟩ := gw
  norm_num at hj
  have jl : 6143≤j := by
    have b : (6142:ℚ)<(j:ℚ) := by change ¬ W≤(3071/1024:ℚ) at low; linarith
    have c : (6142:ℤ)<j := by exact_mod_cast b
    omega
  have ju : j≤6145 := by
    exact_mod_cast (show (j:ℚ)≤6145 by change W≤(6145/2048:ℚ) at hi; linarith)
  interval_cases j
  · rw [show W=D11 by norm_num [D11] at hj ⊢; linarith]
    exact rank_three_before_three_vacant
  · rw [show W=3 by linarith]
    exact rank_three_three_vacant tpos (by linarith)
  · rw [show W=R by norm_num [R] at hj ⊢; linarith]
    exact rank_three_reference_center_vacant

/-- Two occupants immediately above an early coarse complementary pair
cannot account for the positive total test displacement. -/
theorem rank_three_early_coarse_pair_vacant {X Y a b : ℚ}
    (xl : 2≤X) (yl : 2≤Y) (xu : X≤D10) (yu : Y≤D10)
    (gx : EnxLimit.Grid X 23) (gy : EnxLimit.Grid Y 23)
    (al : 0≤a) (bl : 0≤b) (sum : a+b=2*rankThreeTestShift)
    (fx : IsFusible (X+a)) (fy : IsFusible (Y+b)) : False := by
  by_cases aa : 0<a
  · exact rank_three_early_center_vacant xl xu gx aa (by linarith) fx
  · have tpos := rank_three_test_shift_positive
    exact rank_three_early_center_vacant yl yu gy (by linarith) (by linarith) fy


private theorem before_three_top_height : hmax (D11+4*gapOf D11)=H := by
  have g2 : gapOf (2:ℚ)=1/1024 := by
    unfold gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num
  have i : InIv 2 (S 2) R 1 := by
    apply iv_of Band.two_limit'.1 <;> rw [g2] <;> norm_num [R]
  have size : 20≤H+1 := by have h : 715≤H := first_ref_height_lower; omega
  have small : gapOf R≤bit 20 := Theorem6.bit_le size
  norm_num [bit] at small
  have r4 : gapDisplacement 4 R<P := by
    change (6145/2048:ℚ)+4*gapOf R<3073/1024
    linarith
  have j : InIv 2 (S 2) (gapDisplacement 4 R) 1 := by
    apply iv_of Band.two_limit'.1 <;> rw [g2] <;> norm_num [gapDisplacement,R]
    · linarith [gapOf_pos R]
    · linarith
  have tr : T R=D11 := by
    rw [T_of i,g2]; norm_num [R,D11]
  have ht := (good_first_band ⟨R,reference_limit.1⟩ (by norm_num [P,R]) _ _ _ i).2
  rw [←T_eq i] at ht
  have eq := gap_displacement_commutes i j ht
  have f4 : IsFusible (gapDisplacement 4 R) :=
    SE1.chain_top_fus reference_limit.1 reference_limit.2.1 reference_limit.2.2
  have hh := (good_first_band ⟨_,f4⟩ r4 _ _ _ j).2
  rw [←T_eq j,eq,tr] at hh
  change hmax (R+4*gapOf R)=hmax (D11+4*gapOf D11)+1 at hh
  rw [frontier_reference_top_gain] at hh
  change H+1=hmax (D11+4*gapOf D11)+1 at hh
  omega

private theorem rank_three_before_three_double_vacant :
    ¬IsFusible (D11+2*rankThreeTestShift) := by
  have f := SE1.chain_top_fus before_three_limit.1 before_three_limit.2.1 before_three_limit.2.2
  have gap := SE1.gap_eq' before_three_top_height
  intro occ
  apply (succ_eq f).2 _ occ
  unfold rankThreeTestShift
  rw [before_three_gap]
  refine ⟨by linarith [gapOf_pos R],?_⟩
  change D11+2*(4*gapOf R+gapOf R/8)<D11+4*(2*gapOf R)+gapOf (D11+4*(2*gapOf R))
  rw [←before_three_gap,gap,before_three_gap]
  linarith [gapOf_pos R]

/-- At a complementary 11-grid floor pair, at least one floor is early
enough to prohibit any rightward move. The mate receives the entire shift. -/
theorem rank_three_top_coarse_pair_vacant {X Y a b : ℚ}
    (xl : 2≤X) (yl : 2≤Y) (xu : X≤3) (yu : Y≤3)
    (gx : EnxLimit.Grid X 11) (gy : EnxLimit.Grid Y 11)
    (balance : X+Y=2*P-1)
    (al : 0≤a) (bl : 0≤b) (sum : a+b=2*rankThreeTestShift)
    (fx : IsFusible (X+a)) (fy : IsFusible (Y+b)) : False := by
  have positive := rank_three_test_shift_positive
  have check {W : ℚ} (grid : EnxLimit.Grid W 11) (lower : 2≤W) (upper : W≤3)
      (fw : IsFusible (W+2*rankThreeTestShift)) : False := by
    by_cases early : W≤D10
    · exact rank_three_early_center_vacant lower early (gUp grid (by decide)) (by linarith) le_rfl fw
    obtain ⟨j,hj⟩ := grid
    norm_num at hj
    have jl : 6143≤j := by
      have b : (6142:ℚ)<(j:ℚ) := by change ¬ W≤(3071/1024:ℚ) at early; linarith
      have c : (6142:ℤ)<j := by exact_mod_cast b
      omega
    have ju : j≤6144 := by exact_mod_cast (show (j:ℚ)≤6144 by linarith)
    interval_cases j
    · rw [show W=D11 by norm_num [D11] at hj ⊢; linarith] at fw
      exact rank_three_before_three_double_vacant fw
    · rw [show W=3 by linarith] at fw
      exact rank_three_three_vacant (by linarith) le_rfl fw
  by_cases xearly : X≤D10
  · have az : a=0 := by
      by_contra! nz
      exact rank_three_early_center_vacant xl xearly (gUp gx (by decide))
        (lt_of_le_of_ne al (Ne.symm nz)) (by linarith) fx
    have be : b=2*rankThreeTestShift := by linarith
    exact check gy yl yu (be ▸ fy)
  · have yearly : Y≤D10 := by
      change ¬ X≤(3071/1024:ℚ) at xearly
      change Y≤(3071/1024:ℚ)
      norm_num [P] at balance
      linarith
    have bz : b=0 := by
      by_contra! nz
      exact rank_three_early_center_vacant yl yearly (gUp gy (by decide))
        (lt_of_le_of_ne bl (Ne.symm nz)) (by linarith) fy
    have ae : a=2*rankThreeTestShift := by linarith
    exact check gx xl xu (ae ▸ fx)

private theorem key_right_base : IsFusible (961/512:ℚ) ∧ gapOf (961/512)=1/1024 := by
  have dg : Theorem6.Digits [4,5,6,7,8,9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have data := Theorem6.level_one_height dg
  have eq : Theorem6.Point 1 [4,5,6,7,8,9]=961/512 := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  have f := data.1.mpr (by decide)
  have ht := data.2.2 f
  rw [eq] at f ht
  norm_num [Theorem6.endBit] at ht
  exact ⟨f,by unfold gapOf; rw [ht]; norm_num⟩

private theorem key_reflection_limit : Limit (4095/2048 : ℚ) := by
  have h := (Theorem6.level_one_height (a := 11) (r := [])
    (by norm_num [Theorem6.Digits,Theorem6.Ordered])).2.1.mpr (by decide)
  rwa [show Theorem6.Point 1 [11]=4095/2048 by norm_num [Theorem6.Point,Theorem6.value,bit]] at h

/-- The variable canonical bit in the cell below 17/8 can be reflected out
of a shifted operand pair, leaving its fixed center shifted by the same amount. -/
theorem frontier_key_reflected_occupied {F G δ : ℚ}
    (tp : 0<δ) (td : 2*δ<1/4096) (fF : IsFusible F) (fG : IsFusible G)
    (sum : F+G=2*(P+δ)-1)
    (lo : 17/8-1/4096≤F) (hi : F<17/8) : IsFusible ((95/32:ℚ)+δ) := by
  have gl : 1473/512<G := by norm_num [P] at sum; linarith
  have gu : G≤1473/512+1/4096+2*δ := by norm_num [P] at sum; linarith
  have iv := strip_spec (v := F) (by linarith)
  have bc := base_spec (v := F) (by linarith)
  have be : base F=1 := by
    apply le_antisymm _ (bc.2.2 1 R2.one_fus (by linarith))
    by_contra! bad
    exact (succ_eq R2.one_fus).2 _ bc.1 ⟨bad,by
      change base F<1+gapOf 1
      rw [R2.gapOf_one]
      linarith [bc.2.1]⟩
  rw [be] at iv
  let n := idx F
  let u := bit (n+4)
  have shift : gapOf 1/2^n=2*u := by
    rw [R2.gapOf_one]; dsimp [u,bit]; rw [pow_add]; ring
  have up : 0<u := bit_pos _
  have uc : u<1/4096 := by
    have upper := iv.2.2.2.2.2
    change F<1+gapOf 1+1-(1+gapOf 1-1)/2^(n+1) at upper
    rw [add_sub_cancel_left,pow_succ,div_mul_eq_div_mul_one_div,shift,R2.gapOf_one] at upper
    linarith
  have ig : InIv (961/512) (S (961/512)) G 0 := by
    apply iv_of key_right_base.1 <;> rw [key_right_base.2] <;> norm_num <;> linarith
  have left := good_first_band ⟨F,fF⟩ (by change F<(3073/1024:ℚ); linarith) 1 (S 1) n iv
  have right := good_first_band ⟨G,fG⟩ (by change G<(3073/1024:ℚ); linarith) _ _ _ ig
  let ff := ref F 1 n
  let gg := ref G (961/512) 0
  have ffv : ff=2*F-1-5/4+2*u := by
    dsimp only [ff,ref,partner,S]; rw [add_sub_cancel_left]
    rw [R2.gapOf_one] at shift ⊢; linear_combination shift
  have ggv : gg=2*G-1-1923/1024 := by dsimp [gg,ref,partner,S]; rw [key_right_base.2]; ring
  have legal : |ff-gg|<1 := by rw [abs_lt]; constructor <;> linarith
  have center : (6017/2048:ℚ)+u+2*δ=(ff+gg+1)/2 := by norm_num [P] at sum; linarith
  have pay := Splits.fuse_lb (show IsFusible ff from left.1) (show IsFusible gg from right.1) legal center
  have gu : 11≤n+4 := by
    by_contra! neg
    have le : bit 11≤u := Theorem6.bit_le neg.le
    norm_num [bit] at le
    linarith
  have reflect := limit_sub_grid key_reflection_limit.1 key_reflection_limit.2.1
    key_reflection_limit.2.2 (gUp (n := 11) ⟨4095,by norm_num⟩ gu)
  have m : |(6017/2048:ℚ)+u+2*δ-((4095/2048:ℚ)-u)|<1 := by
    rw [abs_lt]; constructor <;> linarith
  have value : (95/32:ℚ)+δ =
      ((6017/2048:ℚ)+u+2*δ+((4095/2048:ℚ)-u)+1)/2 := by ring
  exact (Splits.fuse_lb pay.1 reflect m value).1

theorem rank_three_key_pair_vacant {F G : ℚ}
    (fF : IsFusible F) (fG : IsFusible G)
    (sum : F+G=2*(P+rankThreeTestShift)-1)
    (lo : 17/8-1/4096≤F) (hi : F<17/8) : False := by
  have td := rank_three_test_shift_bound
  have tp := rank_three_test_shift_positive
  have occ := frontier_key_reflected_occupied tp (by norm_num [bit] at td; linarith) fF fG sum lo hi
  exact rank_three_early_center_vacant (by norm_num) (by norm_num [D10])
    (show EnxLimit.Grid (95/32:ℚ) 23 from ⟨24903680,by norm_num⟩) tp (by linarith) occ

/-- The canonical maps double the test displacement, leaving the
transformed point in the first gap of its early center. -/
theorem rank_three_fixed_box_vacant {k : ℕ} {A B c e W : ℚ}
    (left : FixedWindowMap A (bit k) c) (right : FixedWindowMap B (bit k) e)
    (leg₁ : (2*A-1-c)-(2*B-1-e)+2*bit k≤1)
    (leg₂ : (2*B-1-e)-(2*A-1-c)+2*bit k≤1)
    (val : W=((2*A-1-c)+(2*B-1-e)-2*bit k+1)/2)
    (lo : 2≤W) (hi : W≤D10) (gw : EnxLimit.Grid W 23) :
    OpenBoxVacant A B (bit k) rankThreeTestShift :=
  .descend left right (.center val leg₁ leg₂ (rank_three_early_center_vacant lo hi gw
    (by linarith [rank_three_test_shift_positive]) le_rfl))

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_early_center_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_word_center_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_top_coarse_pair_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_key_pair_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_fixed_box_vacant
