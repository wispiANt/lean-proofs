module

public import Fusible.ParentGrid

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- A whole family of sums immediately to the right of one fixed center is
bounded by reflecting the variable bit at a dyadic limit. -/
theorem reflect_right_bit {X A V : ℚ} {k : ℕ} (lim : Limit A) (grid : EnxLimit.Grid A k)
    (fw : IsFusible (X+bit k)) (legal : |X+bit k-(A-bit k)|<1)
    (val : V=(X+A+1)/2) : hmax (X+bit k)+1 ≤ hmax V := by
  have fa := limit_sub_grid lim.1 lim.2.1 lim.2.2 grid
  exact (Splits.fuse_lb fw fa legal (by linarith)).2.1

private theorem bbase : IsFusible (961/512:ℚ) ∧ gapOf (961/512)=1/1024 := by
  have dg : Theorem6.Digits [4,5,6,7,8,9] := by norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have info := Theorem6.level_one_height dg
  have eq : Theorem6.Point 1 [4,5,6,7,8,9]=961/512 := by norm_num [Theorem6.Point,Theorem6.value,bit]
  have f := info.1.mpr (by decide)
  have ht := info.2.2 f
  rw [eq] at f ht
  norm_num [Theorem6.endBit] at ht
  exact ⟨f,by unfold gapOf; rw [ht]; norm_num⟩

private theorem reflecting_limit : Limit (4095/2048 : ℚ) := by
  have h := (Theorem6.level_one_height (a := 11) (r := []) (by norm_num [Theorem6.Digits,Theorem6.Ordered])).2.1.mpr (by decide)
  rw [show Theorem6.Point 1 [11]=4095/2048 by norm_num [Theorem6.Point,Theorem6.value,bit]] at h
  exact h

/-- In every split of the first frontier whose one operand lies immediately
to the left of 17/8, both heights are strictly below the canonical reference.
This includes all denominators in the stated half-open interval. -/
theorem frontier_key_neighborhood {F G : ℚ} (s : Split (3073/1024) F G)
    (lo : 17/8-1/4096 ≤ F) (hi : F<17/8) :
    max (hmax F) (hmax G) < hmax (6145/2048:ℚ) := by
  have sum : F+G=2*(3073/1024)-1 := by linarith [s.value]
  have bl : 1473/512 < G := by linarith
  have bu : G ≤ 1473/512+1/4096 := by linarith
  have f1 : IsFusible 1 := by simpa using natCast_fusible 1
  have iv := strip_spec (v := F) (by linarith)
  have bc := base_spec (v := F) (by linarith)
  have be : base F=1 := by
    apply le_antisymm _ (bc.2.2 1 f1 (by linarith))
    by_contra! bad
    exact (succ_eq f1).2 _ bc.1 ⟨bad,by change base F<1+gapOf 1; rw [R2.gapOf_one]; linarith [bc.2.1]⟩
  rw [be] at iv
  let n := idx F
  let u := bit (n+4)
  have shift : gapOf 1 / 2^n = 2*u := by rw [R2.gapOf_one]; dsimp [u,bit]; rw [pow_add]; ring
  have half : 0<u := bit_pos _
  have cutoff : u < 1/4096 := by
    have upper := iv.2.2.2.2.2
    change F < 1+gapOf 1+1-(1+gapOf 1-1)/2^(n+1) at upper
    rw [add_sub_cancel_left,pow_succ,div_mul_eq_div_mul_one_div,shift,R2.gapOf_one] at upper
    linarith
  have ib : InIv (961/512) (S (961/512)) G 0 := by
    apply iv_of bbase.1 <;> rw [bbase.2] <;> norm_num <;> linarith
  have left := good_first_band ⟨F,s.left⟩ (by linarith) 1 (S 1) n iv
  have right := good_first_band ⟨G,s.right⟩ (by linarith) _ _ _ ib
  let ff := ref F 1 n
  let gg := ref G (961/512) 0
  have ffv : ff=2*F-1-5/4+2*u := by
    dsimp only [ff,ref,partner,S]; rw [add_sub_cancel_left]
    rw [R2.gapOf_one] at shift ⊢; linear_combination shift
  have ggv : gg=2*G-1-1923/1024 := by dsimp [gg,ref,partner,S]; rw [bbase.2]; ring
  have legal : |ff-gg|<1 := by rw [abs_lt]; constructor <;> linarith
  have center : (6017/2048:ℚ)+u=(ff+gg+1)/2 := by linarith
  have pay := Splits.fuse_lb (show IsFusible ff from left.1) (show IsFusible gg from right.1) legal center
  have gu : 11 ≤ n+4 := by
    by_contra! neg
    have le : bit 11 ≤ u := Theorem6.bit_le neg.le
    norm_num [bit] at le; linarith
  have bound := reflect_right_bit (V := (95/32:ℚ)) reflecting_limit
    (gUp (n := 11) ⟨4095,by norm_num⟩ gu) pay.1
    (by change |6017/2048+u-(4095/2048-u)|<1; rw [abs_lt]; constructor <;> linarith) (by norm_num)
  have fv : IsFusible (95/32:ℚ) := by
    apply coarse_above_two_succ (by norm_num); exact ⟨6080,by norm_num⟩
  have fj : IsFusible (2081/1024:ℚ) := by
    apply coarse_above_two_succ (by norm_num); exact ⟨4162,by norm_num⟩
  have refPrice := (Splits.fuse_lb fv fj (by norm_num) (v := (6145/2048:ℚ)) (by norm_num)).2.1
  have hF : hmax F=hmax ff+1 := left.2
  have hG : hmax G=hmax gg+1 := right.2
  change hmax ((6017/2048:ℚ)+u)+1 ≤ hmax (95/32:ℚ) at bound
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.reflect_right_bit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_key_neighborhood
