module

public import DebSokal.Certificate.Positivity
public import DebSokal.OrderFour.Seed

/-!
# Identifying the constant form with the determinant

Expand the reduced determinant into the signed form `st` evaluated on the root list. This
equality connects the algebraic row updates to the common positivity certificate.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o T)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

lemma decode (X : Frame) : eval X st =
    det (X 0) (X 4 + X 5) (X 4 + (X 8 + (3:ℝ) • X 9 + (2:ℝ) • X 10))
      (((-2:ℝ) • X 4) + ((5:ℝ) • X 8 + (4:ℝ) • X 9) +
        (X 12 + (7:ℝ) • X 13 + (12:ℝ) • X 14 + (6:ℝ) • X 15)) := by
  simp only [st,eval,wedge,dadd1,dadd2,dadd3,dmul2,dmul3,deq1,deq2,
    dswap12 _ (X 4) (X 5) _, dswap23 _ _ (X 4) (X 8),dswap23 _ _ (X 4) (X 9),
    dswap23 _ _ (X 4) (X 10),dswap23 _ _ (X 8) (X 9),
    dswap23 _ _ (X 8) (X 10),dswap23 _ _ (X 9) (X 10)]
  funext i j k l
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.zero_apply]
  push_cast
  ring

lemma seed_certificate (l : List ℝ) :
    let n := l.length
    let f := Three.seed l
    let g := f + T n f
    let h := g + T (n+1) g
    let t := h + T (n+2) h
    det f g h t = eval (frame l) st := by
  refine (seed_det l).trans ?_
  rw [decode]
  have h0 : frame l 0 = G l 0 := by
    funext i; norm_num [frame,S]
  have h4 : frame l 4 = S (G l 0) := by
    funext i; norm_num [frame,S]
  have h5 : frame l 5 = S (G l 1) := by
    funext i; norm_num [frame,S]
  have h8 : frame l 8 = S (S (G l 0)) := by
    funext i; norm_num [frame,S,sub_sub]
  have h9 : frame l 9 = S (S (G l 1)) := by
    funext i; norm_num [frame,S,sub_sub]
  have h10 : frame l 10 = S (S (G l 2)) := by
    funext i; norm_num [frame,S,sub_sub]
  have h12 : frame l 12 = S (S (S (G l 0))) := by
    funext i; norm_num [frame,S,sub_sub]
  have h13 : frame l 13 = S (S (S (G l 1))) := by
    funext i; norm_num [frame,S,sub_sub]
  have h14 : frame l 14 = S (S (S (G l 2))) := by
    funext i; norm_num [frame,S,sub_sub]
  have h15 : frame l 15 = S (S (S (G l 3))) := by
    funext i; norm_num [frame,S,sub_sub]
  simp only [Three.shift_add,Three.shift_mul,h0,h4,h5,h8,h9,h10,h12,h13,h14,h15]

end DebSokal.Four
