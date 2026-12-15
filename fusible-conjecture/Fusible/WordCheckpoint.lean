module

public import Fusible.WordPrice
public import Fusible.MatchedPrice

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6.GridCredit
noncomputable section

/-- The two prefixes end in one unit band. Their finite deficit word
comparison pays the excess time spent by the operand. -/
def WordCheckpoint (r F : ℚ) : Prop :=
  ∃ (a b : ℕ) (x y : ℚ) (N k c : ℕ), CellTrace 1 r a y ∧ CellTrace 1 F b x ∧
    1 ≤ N ∧ (N:ℚ) ≤ x ∧ x ≤ y ∧ y < (N:ℚ)+1 ∧ PrefixCredit N x y k c ∧ b ≤ a+c

theorem scalar_of_word_checkpoint {P r F : ℚ} (ih : IH P) (fr : IsFusible r) (rp : r < P)
    (ff : IsFusible F) (fp : F < P) (cert : WordCheckpoint r F) : hmax F ≤ hmax r := by
  obtain ⟨a,b,x,y,N,k,c,rpath,fpath,n1,nx,xy,yt,credit,time⟩ := cert
  obtain ⟨fy,yp,refEq⟩ := CellTrace.price_below ih fr rp rpath
  obtain ⟨fx,_,opEq⟩ := CellTrace.price_below ih ff fp fpath
  rcases xy.eq_or_lt with eq | lt
  · subst y
    have slack := credit.2.2.2
    change GapA2.cnt ((N:ℚ)+1-x) (-(k:ℤ))+c ≤ GapA2.cnt ((N:ℚ)+1-x) (-(k:ℤ)) at slack
    omega
  · have sy : x+gapOf x ≤ y := by
      by_contra! bad
      exact (succ_eq fx).2 _ fy ⟨lt,bad⟩
    have price := prefix_height_credit ih n1 fx fy nx (nx.trans lt.le) (lt.trans yt) yt
      (sy.trans_lt yp) credit
    omega

/-- An earlier seed already landing at the required pure grade pays the
current row if its first image compares with the reference by finite words. -/
theorem graded_of_seed_word {C : ℕ} {P v F g L V : ℚ} {n K d j : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (fv : IsFusible V) (cv : (C:ℚ) ≤ V) (vp : V < P)
    (path : DropC C V d (Dp C j)) (grade : opIdx C L K run ≤ j)
    (word : WordCheckpoint (ref P v n) (T V)) : Graded C P L K run := by
  have c3 := row.C3
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have v1 := c1.trans cv
  have ft := membership fv (strip_spec v1) (fun z fz lt => row.ih z fz (lt.trans vp))
  have tp := (T_lt v1).trans vp
  obtain ⟨e,_,tail⟩ := dropC_step_inv path cv
  have price := (priceC c1 tail row.ih ft tp).2
  have compare := scalar_of_word_checkpoint row.ih (membership row.input.lim.1 row.input.iv row.ih)
    (descent_value row.input.iv).2.2.2.2 ft tp word
  change hmax (T V) ≤ hmax (ref P v n) at compare
  have mono := pureMono_holds C c3 _ _ grade
  exact graded_of_reference_floor row (by omega)

/-- If an earlier seed and the parent use the same affine window and
differ by the next aligned bit, their first images satisfy the needed
height comparison at every integer cut. -/
theorem graded_of_aligned_seed {C : ℕ} {P v F g L V : ℚ} {n K d j k : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (fv : IsFusible V) (cv : (C:ℚ) ≤ V)
    (iv : InIv v (S v) V n) (half : P = V+Theorem6.bit (k+2))
    (grid : EnxLimit.Grid (T V) k) (path : DropC C V d (Dp C j)) (grade : opIdx C L K run ≤ j) :
    Graded C P L K run := by
  have c3 := row.C3
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have v1 := c1.trans cv
  have vp : V < P := by rw [half]; linarith [Theorem6.bit_pos (k+2)]
  have ft := membership fv (strip_spec v1) (fun z fz lt => row.ih z fz (lt.trans vp))
  have fr : IsFusible (ref P v n) := membership row.input.lim.1 row.input.iv row.ih
  have rp := (descent_value row.input.iv).2.2.2.2
  have shift : ref P v n = T V+Theorem6.bit (k+1) := by
    rw [T_eq iv,half]
    unfold ref partner Theorem6.bit
    ring
  have image1 : 1 ≤ T V := by
    by_cases lo : T V < C
    · have lower := land_ge (by omega : 1 ≤ C) cv lo
      have gp := gap_le_quarter (predC_fusible (by omega : 1 ≤ C)) (show 0 < (C:ℚ)-1 by exact_mod_cast (show 0 < (C:ℤ)-1 by omega))
      have c3' : (3:ℚ) ≤ C := by exact_mod_cast c3
      linarith
    · linarith
  have cmp := aligned_height_gain row.ih ft image1 k grid (shift ▸ fr) (shift ▸ rp)
  change hmax (T V)+1 ≤ hmax (T V+Theorem6.bit (k+1)) at cmp
  rw [← shift] at cmp
  obtain ⟨e,_,tail⟩ := dropC_step_inv path cv
  have price := (priceC c1 tail row.ih ft ((T_lt v1).trans vp)).2
  have mono := pureMono_holds C c3 _ _ grade
  exact graded_of_reference_floor row (by omega)

/-- Every admitted row has F strictly below the reference. Both comparison
centers, the reference and its successor, lie strictly within unit distance
above F. -/
theorem reference_bracket {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) : F < ref P v n ∧ S (ref P v n) < P ∧ P < F+1 := by
  let r := ref P v n
  let c := Splits.sj v (n+1)
  have window := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using row.iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using row.iv.2.2.2.2.2)
  have value : (c+r+1)/2 = P := window.2
  have cz : c < Z v := by
    change Splits.sj v (n+1) < v+2*gapOf v
    rw [Splits.sj_c]
    linarith [show (0:ℚ)<1/2^(hmax v+(n+1)) by positivity]
  have fg := row.split.value
  have fr : IsFusible r := membership row.lim.1 row.iv ih
  have rp : r < P := (descent_value row.iv).2.2.2.2
  have sP : S r < P := by
    by_contra! bad
    rcases bad.eq_or_lt with eq | lt
    · exact row.lim.2.2 ⟨r,fr,eq⟩
    · exact (succ_eq fr).2 _ row.lim.1 ⟨rp,lt⟩
  have legal := (abs_lt.mp row.split.valid).1
  exact ⟨by change F < r; linarith [row.high.2],sP,by linarith⟩

/-- A single occupied reflection across either center gives a scalar
price, allowing equality when using the successor of the reference. -/
theorem scalar_of_reflection {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (occupied : IsFusible (2*ref P v n-1-F) ∨ IsFusible (2*S (ref P v n)-1-F)) :
    hmax F ≤ hmax (ref P v n) := by
  let r := ref P v n
  have fr : IsFusible r := membership row.lim.1 row.iv ih
  obtain ⟨fl,sp,pf⟩ := reference_bracket row ih
  change F < r at fl
  change S r < P at sp
  have sr : r < S r := by unfold S; linarith [gapOf_pos r]
  have pay (w : ℚ) (lo : F < w) (hi : w < F+1) (occ : IsFusible (2*w-1-F)) :
      hmax F+1 ≤ hmax w := by
    have leg : |F-(2*w-1-F)|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (Splits.fuse_lb row.split.left occ leg (by ring : w = (F+(2*w-1-F)+1)/2)).2.1
  rcases occupied with low | high
  · exact (Nat.le_succ _).trans (pay r fl ((sr.trans sp).trans pf) low)
  · have h := pay (S r) (fl.trans sr) (sp.trans pf) high
    have next : hmax (S r) = hmax r+1 := hmax_succ fr
    change hmax F ≤ hmax r
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.scalar_of_word_checkpoint

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_seed_word
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_aligned_seed

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.scalar_of_reflection
