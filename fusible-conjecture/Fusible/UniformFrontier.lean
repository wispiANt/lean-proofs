module

public import Fusible.FrontierCoarse
public import Fusible.FrontierGeometry
public import Fusible.RankThreeWords
public import Fusible.FrontierResults
public import Fusible.UniformFrontierCenters

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

private abbrev V : ℚ := 2049/1024

/-- The right neighborhood on which the displaced finite cover will be used. -/
def UniformFrontierCutoff : ℚ := P+256*gapOf R

abbrev UniformFrontierCell (u : ℚ) (k : ℕ) (A B : ℚ) :=
  OpenBoxHeightBound A B (bit k) u (hmax (R+2*u))

def UniformFrontierChecks (u : ℚ) : Prop := ∀ j : ℕ, 4101≤j → j≤5122 →
  j≠4101 → j≠4105 → j≠4113 → j≠4129 →
  UniformFrontierCell u 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048)

theorem uniform_cell_of_vacant {k : ℕ} {u A B : ℚ}
    (vacant : OpenBoxVacant A B (bit k) u) : UniformFrontierCell u k A B := by
  intro x y xl xh yl yh bal fx fy
  exact (vacant x y xl xh yl yh bal fx fy).elim

theorem uniform_frontier_cell_halves {u : ℚ} (up : 0<u) (small : u<256*gapOf R)
    {k : ℕ} {A B : ℚ} (left : UniformFrontierCell u (k+1) (A-bit (k+1)) B)
    (right : UniformFrontierCell u (k+1) A (B-bit (k+1)))
    (amin : 2≤A-bit (k+1)) (bmin : 2≤B-bit (k+1))
    (amax : A-bit (k+1)≤3071/1024) (bmax : B-bit (k+1)≤3071/1024)
    (ga : EnxLimit.Grid (A-bit (k+1)) 15) (gb : EnxLimit.Grid (B-bit (k+1)) 15) :
    UniformFrontierCell u k A B := by
  intro x y xl xh yl yh sum fx fy
  have half := Theorem6.bit_succ k
  by_cases smallX : x < A-bit (k+1)
  · exact left x y (by linarith) smallX (by linarith) yh (by linarith) fx fy
  by_cases smallY : y < B-bit (k+1)
  · exact right x y (by linarith) xh (by linarith) smallY (by linarith) fx fy
  have ea : A-bit (k+1)+(x-(A-bit (k+1)))=x := by ring
  have eb : B-bit (k+1)+(y-(B-bit (k+1)))=y := by ring
  exact (frontier_uniform_early_pair_vacant amin bmin amax bmax (gUp ga (by decide)) (gUp gb (by decide))
    up small (by linarith : 0≤x-(A-bit (k+1))) (by linarith : 0≤y-(B-bit (k+1)))
    (by linarith) (ea.symm ▸ fx) (eb.symm ▸ fy)).elim

private theorem small_cutoff : 256*gapOf R < 1/4096 := by
  have h := first_ref_height_lower
  have g : gapOf R≤bit 21 := Theorem6.bit_le (by change 21≤hmax (6145/2048:ℚ)+1; omega)
  norm_num [bit] at g
  linarith

/-- A single reference doubling inequality and the indexed bounds imply
the exact canonical identity for a displaced parent at any precision. -/
theorem good_of_uniform_frontier_checks {u : ℚ} (up : 0<u) (small : u<256*gapOf R)
    (fp : IsFusible (P+u)) (ih : IH (P+u)) (checks : UniformFrontierChecks u)
    (doubling : IsFusible (R+u) → hmax (R+u)≤hmax (R+2*u)) : Good (P+u) := by
  have tiny : u < 1/4096 := small.trans small_cutoff
  have iv := frontier_first_strip (show P≤P+u by linarith) (show P+u<P+1/4096 by linarith)
  have fr : IsFusible (ref (P+u) V 0) := membership fp iv ih
  have image : ref (P+u) V 0 = R+2*u := by rw [frontier_first_strip_affine]; ring
  obtain ⟨a,b,s,ab,att⟩ := tallest' fp (by change (0:ℚ)<3073/1024+u; linarith)
  have ub : max (hmax a) (hmax b) ≤ hmax (R+2*u) := by
    by_cases low : a<Z0
    · have price := frontier_first_strip_nonHigh s (by linarith) (by linarith) ih low
      rwa [show P+u-P=u by ring] at price
    have high : Z0≤a := le_of_not_gt low
    rcases shifted_frontier_split_cases up (by change 2*u<(1:ℚ)/2048; linarith) s ab high (high.trans ab)
        with floors | rect
    · obtain ⟨x,y,xl,yl,_,_,gx,gy,balance,xa,yb,_⟩ := floors
      exact max_le_iff.mpr (frontier_complementary_floor_heights s up small ih doubling gx gy xl yl balance xa yb)
    · obtain ⟨A,B,r,a1,a2,b1,b2,bal⟩ := rect
      obtain ⟨j,lo,hi,c1,c2,c3,c4,hA,hB⟩ := endpoint_rectangle_index r
      have localBound := checks j lo hi c1 c2 c3 c4
      rw [← hA,← hB] at localBound
      exact localBound a b a1 a2 b1 b2 bal s.left s.right
  obtain ⟨legal,eq⟩ := Theorem6.window_fusion (v := V) (q := P+u) (n := 0)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.2)
  have lb := (Splits.fuse_lb (Splits.sj_fus iv.1 1).1 fr legal eq.symm).2.2
  change hmax (ref (P+u) V 0)+1 ≤ hmax (P+u) at lb
  rw [image] at lb
  intro a' b' j other
  rw [← T_eq other,T_eq iv]
  change IsFusible (ref (P+u) V 0) ∧ hmax (P+u)=hmax (ref (P+u) V 0)+1
  exact ⟨fr, by rw [image]; omega⟩

/-- Well-founded induction uses only strictly earlier parents in the entire
right neighborhood, including at accumulation points of arbitrary rank. -/
theorem uniform_frontier_induction
    (prices : ∀ u : ℚ, 0<u → u<256*gapOf R → IsFusible (P+u) → IH (P+u) → Good (P+u)) :
    IH UniformFrontierCutoff := by
  have all : ∀ t : {q : ℚ // IsFusible q}, t.1<UniformFrontierCutoff → Good t.1 := by
    intro t
    induction t using wellFounded_lt.induction with
    | h t prev =>
      intro bound
      obtain ⟨q,fq⟩ := t
      change q<UniformFrontierCutoff at bound
      by_cases earlier : q≤P
      · have inside : P<FrontierRankThreeCutoff := by
          change P<P+4*gapOf R
          linarith [gapOf_pos R]
        exact good_below_third_limit_cutoff q fq (earlier.trans_lt inside)
      have e : P+(q-P)=q := by ring
      change Good q
      rw [← e]
      apply prices (q-P) (by linarith)
      · change q<P+256*gapOf R at bound
        linarith
      · rwa [e]
      · rw [e]
        intro v fv vq
        exact prev ⟨v,fv⟩ vq (vq.trans bound)
  exact fun q fq b => all ⟨q,fq⟩ b

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.uniform_frontier_cell_halves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_uniform_frontier_checks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.uniform_frontier_induction
