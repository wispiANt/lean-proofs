module

public import Fusible.FrontierRankThree

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Finite left rank, phrased using rational thresholds. A point at rank
at least n+1 has cofinally many predecessors at rank at least n. -/
def HasLeftRank : ℕ → ℚ → Prop
  | 0, x => IsFusible x
  | n+1, x => IsFusible x ∧ ∀ a<x, ∃ b, a<b ∧ b<x ∧ HasLeftRank n b

theorem HasLeftRank.fusible {n : ℕ} {x : ℚ} (h : HasLeftRank n x) : IsFusible x := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem HasLeftRank.pred {n : ℕ} {x : ℚ} (h : HasLeftRank (n+1) x) : HasLeftRank n x := by
  induction n generalizing x with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1,?_⟩
    intro a ax
    obtain ⟨b,ab,bx,hb⟩ := h.2 a ax
    exact ⟨b,ab,bx,ih hb⟩

theorem HasLeftRank.no_succ {x : ℚ} (r : HasLeftRank 1 x) : ¬ IsSucc x := by
  rintro ⟨p,fp,ep⟩
  obtain ⟨b,lo,hi,fb⟩ := r.2 p (by linarith [gapOf_pos p])
  refine (succ_eq fp).2 b fb ⟨lo,?_⟩
  change b<p+gapOf p
  rwa [← ep]

theorem Limit.hasLeftRank {x : ℚ} (lim : Limit x) : HasLeftRank 1 x := by
  have ll := leftLim_of_lim lim.1 lim.2.1 lim.2.2
  refine ⟨lim.1,?_⟩
  intro a ax
  have ap : (0:ℝ)<(x:ℝ)-(a:ℝ) := by exact_mod_cast sub_pos.mpr ax
  obtain ⟨b,fb,lo,hi⟩ := ll _ ap
  have lb : (a:ℝ)<(b:ℝ) := by linarith
  exact ⟨b,by exact_mod_cast lb,by exact_mod_cast hi,fb⟩

private theorem rank_fuse_left {a b : ℚ} (hf : IsFusible b) (leg : |a-b|<1)
    {i : ℕ} (ra : HasLeftRank i a) : HasLeftRank i ((a+b+1)/2) := by
  induction i generalizing a with
  | zero => exact IsFusible.fuse _ _ ra hf leg
  | succ i ih =>
    refine ⟨IsFusible.fuse _ _ ra.1 hf leg,?_⟩
    intro u hu
    have bounds := abs_lt.mp leg
    obtain ⟨x,lo,hi,rx⟩ := ra.2 (max (b-1) (2*u-b-1))
      (max_lt (by linarith) (by linarith))
    have l := (le_max_left (b-1) (2*u-b-1)).trans_lt lo
    have r := (le_max_right (b-1) (2*u-b-1)).trans_lt lo
    have good : |x-b|<1 := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_,by linarith,by linarith,ih good rx⟩

/-- Left ranks add under a strict fusion. -/
theorem HasLeftRank.fuse {a b : ℚ} {i j : ℕ} (ra : HasLeftRank i a)
    (rb : HasLeftRank j b) (leg : |a-b|<1) : HasLeftRank (i+j) ((a+b+1)/2) := by
  induction i generalizing a with
  | zero =>
    rw [Nat.zero_add,add_comm a b]
    exact rank_fuse_left ra (by rwa [abs_sub_comm]) rb
  | succ i ih =>
    rw [Nat.succ_add]
    refine ⟨IsFusible.fuse _ _ ra.1 rb.fusible leg,?_⟩
    intro u hu
    have bounds := abs_lt.mp leg
    obtain ⟨x,lo,hi,rx⟩ := ra.2 (max (b-1) (2*u-b-1))
      (max_lt (by linarith) (by linarith))
    have l := (le_max_left (b-1) (2*u-b-1)).trans_lt lo
    have r := (le_max_right (b-1) (2*u-b-1)).trans_lt lo
    have good : |x-b|<1 := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_,by linarith,by linarith,ih rx good⟩

/-- A run endpoint has no sequence of limit predecessors converging to it. -/
theorem run_top_not_left_rank_two {x : ℚ} (fx : IsFusible x) :
    ¬ HasLeftRank 2 (x+2*gapOf x) := by
  intro rank
  obtain ⟨b,lo,hi,rb⟩ := rank.2 x (by linarith [gapOf_pos x])
  rw [Splits.two_gap] at hi
  obtain ⟨j,eq,_⟩ := run_char fx rb.fusible lo.le hi
  change b=Splits.sj x j at eq
  cases j with
  | zero => rw [RunWords.sj_zero] at eq; linarith
  | succ j => exact rb.no_succ (eq ▸ Theorem6.run_point_succ' fx j)

private theorem open_rank_two_chain_not_left_rank_two {x q : ℚ} (lx : Limit x)
    (fq : IsFusible q) (lo : x<q) (hi : q<x+4*gapOf x) : ¬ HasLeftRank 2 q := by
  obtain ⟨i,j,e,h⟩ := SE1.chain_mem lx.1 lx.2.1 lx.2.2 fq lo.le hi
  let b := x+4*gapOf x-4*gapOf x/2^i
  obtain ⟨fb,_,_,hb⟩ := SE1.chain_pts lx.1 lx.2.1 lx.2.2 i
  change IsFusible b at fb
  change hmax b=hmax x+i at hb
  change q=b+2*(gapOf x/2^i)*(1-1/2^j) at e
  have er : q=Splits.sj b j := by
    rw [e,Splits.sj_eq,← Splits.two_gap,SE1.gap_pow i hb]
    ring
  cases j with
  | succ j => exact fun h => h.pred.no_succ (er ▸ Theorem6.run_point_succ' fb j)
  | zero =>
    simp only [RunWords.sj_zero] at er
    cases i with
    | zero => dsimp [b] at er; norm_num at er; linarith
    | succ i =>
      let a := x+4*gapOf x-4*gapOf x/2^i
      obtain ⟨fa,_,_,ha⟩ := SE1.chain_pts lx.1 lx.2.1 lx.2.2 i
      change IsFusible a at fa
      change hmax a=hmax x+i at ha
      have step : b=a+2*gapOf a := by
        rw [SE1.gap_pow i ha]
        dsimp [a,b]
        rw [pow_succ]
        ring
      rw [er,step]
      exact run_top_not_left_rank_two fa

/-- The right endpoint of a rank-two chain has no cofinal sequence of
rank-two predecessors. -/
theorem rank_two_top_not_left_rank_three {x : ℚ} (lx : Limit x) :
    ¬ HasLeftRank 3 (x+4*gapOf x) := by
  intro rank
  obtain ⟨a,lo,hi,ra⟩ := rank.2 x (by linarith [gapOf_pos x])
  exact open_rank_two_chain_not_left_rank_two lx ra.fusible lo hi ra

/-- Covering a left neighborhood by successive rank-two chains excludes
rank four at its accumulation point. The left endpoint of the chain must
be strictly earlier, so points at joins are covered from the left. -/
theorem rank_four_excluded_of_chain_cover {X Y : ℚ} (xy : X<Y)
    (cover : ∀ q, X<q → q<Y → ∃ a, Limit a ∧ a<q ∧ q≤a+4*gapOf a) :
    ¬ HasLeftRank 4 Y := by
  intro rank
  obtain ⟨q,lo,hi,rq⟩ := rank.2 X xy
  obtain ⟨a,fa,aq,upper⟩ := cover q lo hi
  obtain ⟨b,ab,bq,rb⟩ := rq.2 a aq
  exact open_rank_two_chain_not_left_rank_two fa rb.fusible ab (bq.trans_le upper) rb

/-- The new frontier accumulation has no fourth left derivative. -/
theorem frontier_rank_three_not_rank_four
    (height : hmax (3073/1024:ℚ)=hmax (6145/2048:ℚ)+1) :
    ¬ HasLeftRank 4 FrontierRankThreeCutoff := by
  apply rank_four_excluded_of_chain_cover
  · unfold FrontierRankThreeCutoff
    change (3073/1024:ℚ)<(3073/1024:ℚ)+4*gapOf (6145/2048)
    linarith [gapOf_pos (6145/2048)]
  · exact fun q lo hi => frontier_rank_three_left_phase height lo hi

private theorem grid_midpoint_fusible {x : ℚ} {k : ℕ} (fx : IsFusible x)
    (gx : EnxLimit.Grid x k) (price : k≤hmax x) : IsFusible (x+bit (k+1)) := by
  have gg := gAdd (gUp gx (Nat.le_succ _)) (gPow (k+1) (k+1) le_rfl)
  have cap : gapOf x≤bit (k+1) := Theorem6.bit_le (by omega : k+1≤hmax x+1)
  apply Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg,bit_pos (k+1)])
  · change x+bit (k+1)-bit (k+1)<x+gapOf x
    linarith [gapOf_pos x]
  · change x+gapOf x<x+bit (k+1)+bit (k+1)
    linarith [bit_pos (k+1)]

private def rightGridPoint (x : ℚ) (k j : ℕ) : ℚ := x+bit k-bit (k+j)

private theorem rightGridPoint_eq (x : ℚ) (k j : ℕ) :
    rightGridPoint x k (j+1)=rightGridPoint x k j+bit (k+j+1) := by
  unfold rightGridPoint
  rw [show k+(j+1)=k+j+1 by omega,Theorem6.bit_succ]
  ring

private theorem rightGridPoint_lt (x : ℚ) (k j : ℕ) :
    rightGridPoint x k j<x+bit k := by
  unfold rightGridPoint
  linarith [bit_pos (k+j)]

private theorem rightGridPoint_approach (x : ℚ) (k : ℕ) {q : ℚ} (hi : q<x+bit k) :
    ∃ j, q<rightGridPoint x k j := by
  have p := bit_pos k
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0<x+bit k-q by linarith) p) (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at hj
  have bound := (lt_div_iff₀ p).mp hj
  refine ⟨j,?_⟩
  unfold rightGridPoint
  have eq : bit (k+j)=(1/(2:ℚ)^j)*bit k := by unfold bit; rw [pow_add]; field_simp
  linarith

private theorem rightGridPoint_height {P x : ℚ} {k i : ℕ} (ih : IH P) (x1 : 1≤x)
    (fx : IsFusible x) (gx : EnxLimit.Grid x k) (top : x+bit k≤P) (price : k+i≤hmax x) (j : ℕ) :
    IsFusible (rightGridPoint x k j) ∧ EnxLimit.Grid (rightGridPoint x k j) (k+j) ∧
      k+i+j≤hmax (rightGridPoint x k j) ∧ 1≤rightGridPoint x k j := by
  induction j with
  | zero => simpa [rightGridPoint] using And.intro fx (And.intro gx (And.intro price x1))
  | succ j rec =>
    obtain ⟨f,g,h,one⟩ := rec
    have eq := rightGridPoint_eq x k j
    have gf := grid_midpoint_fusible f g (by omega)
    have next : IsFusible (rightGridPoint x k (j+1)) := eq.symm ▸ gf
    have gg : EnxLimit.Grid (rightGridPoint x k (j+1)) (k+j+1) :=
      eq.symm ▸ gAdd (gUp g (Nat.le_succ _)) (gPow _ _ le_rfl)
    have strictly : rightGridPoint x k j<rightGridPoint x k (j+1) := by
      rw [eq]
      linarith [bit_pos (k+j+1)]
    have gain := right_grid_gain ih one g next strictly
      (by
        rw [eq]
        have b : bit (k+j+1)<bit (k+j) := Theorem6.bit_lt (Nat.lt_succ_self _)
        linarith)
      ((rightGridPoint_lt x k (j+1)).trans_le top)
    exact ⟨next,by simpa only [Nat.add_assoc] using gg,by omega,one.trans strictly.le⟩

/-- Under smaller Good, a height surplus of i above the grid exponent
forces left rank at least i+1 at the right endpoint of that cell. -/
theorem right_grid_endpoint_left_rank {P x : ℚ} {k i : ℕ} (ih : IH P) (x1 : 1≤x)
    (fx : IsFusible x) (gx : EnxLimit.Grid x k) (top : x+bit k≤P)
    (roof : IsFusible (x+bit k)) (price : k+i≤hmax x) : HasLeftRank (i+1) (x+bit k) := by
  induction i generalizing x k with
  | zero =>
    refine ⟨roof,?_⟩
    intro a ax
    obtain ⟨j,jp⟩ := rightGridPoint_approach x k ax
    exact ⟨_,jp,rightGridPoint_lt x k j,(rightGridPoint_height ih x1 fx gx top price j).1⟩
  | succ i rec =>
    refine ⟨roof,?_⟩
    intro a ax
    obtain ⟨j,jp⟩ := rightGridPoint_approach x k ax
    let y := rightGridPoint x k j
    have eq := rightGridPoint_eq x k j
    have ⟨fy,gy,hy,yy⟩ := rightGridPoint_height ih x1 fx gx top price j
    have fnext := (rightGridPoint_height ih x1 fx gx top price (j+1)).1
    have next : HasLeftRank (i+1) (y+bit (k+j+1)) := by
      apply rec yy fy (gUp gy (Nat.le_succ _))
      · rw [← eq]
        exact (rightGridPoint_lt x k (j+1)).le.trans top
      · exact eq ▸ fnext
      · omega
    have later : a<rightGridPoint x k (j+1) := by
      rw [eq]
      linarith [bit_pos (k+j+1)]
    exact ⟨_,later,rightGridPoint_lt x k (j+1),eq.symm ▸ next⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_four_excluded_of_chain_cover
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.right_grid_endpoint_left_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_not_rank_four
