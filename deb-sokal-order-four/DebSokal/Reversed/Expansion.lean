module

public import DebSokal.Certificate.Action
public import DebSokal.Reversed.Forms

/-!
# Expanding the reduced reversal determinant

Use multilinearity to express the parameter-dependent determinant in the shifted root
vectors. Its difference from the unit-weight case is the sum of the four signed forms
weighted by their offset and increment monomials.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (S)

set_option maxHeartbeats 3000000 in
private lemma affine_frame (X : Frame) (A t : ℝ) :
    det (X 0) (X 4 + X 5)
      (A • X 4 + (X 8 + (3:ℝ) • X 9 + (2:ℝ) • X 10))
      ((A*(t-2)) • X 4 + ((4*A+1+t) • X 8 + (3*A+1+t) • X 9) +
        (X 12 + (7:ℝ) • X 13 + (12:ℝ) • X 14 + (6:ℝ) • X 15)) =
    det (X 0) (X 4 + X 5)
      (X 4 + (X 8 + (3:ℝ) • X 9 + (2:ℝ) • X 10))
      (((-2:ℝ) • X 4) + ((5:ℝ) • X 8 + (4:ℝ) • X 9) +
        (X 12 + (7:ℝ) • X 13 + (12:ℝ) • X 14 + (6:ℝ) • X 15)) +
      t • eval X D01 + (A-1) • (eval X D10 + t • eval X D11) +
      (A-1)^2 • eval X D20 := by
  simp only [dadd1,dadd2,dadd3,dmul2,dmul3,deq1,deq2,
    dswap12 (X 0) (X 4) (X 5),
    dswap23 (X 0) _ (X 4) (X 8),dswap23 (X 0) _ (X 4) (X 9),
    dswap23 (X 0) _ (X 4) (X 10),dswap23 (X 0) _ (X 8) (X 9),
    dswap23 (X 0) _ (X 8) (X 10),dswap23 (X 0) _ (X 9) (X 10),
    D01,D10,D11,D20,eval,wedge,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  funext i j k m
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
  ring

theorem affine_seed (l : List ℝ) (A t : ℝ) :
    det (G l 0) (S (G l 0 + G l 1))
      (A • S (G l 0) + S (S (G l 0 + (3:ℝ) • G l 1 + (2:ℝ) • G l 2)))
      ((A*(t-2)) • S (G l 0) + S (S ((4*A+1+t) • G l 0 + (3*A+1+t) • G l 1)) +
        S (S (S (G l 0 + (7:ℝ) • G l 1 + (12:ℝ) • G l 2 + (6:ℝ) • G l 3)))) =
    det (G l 0) (S (G l 0 + G l 1))
      (S (G l 0) + S (S (G l 0 + (3:ℝ) • G l 1 + (2:ℝ) • G l 2)))
      (((-2:ℝ) • S (G l 0)) + S (S ((5:ℝ) • G l 0 + (4:ℝ) • G l 1)) +
        S (S (S (G l 0 + (7:ℝ) • G l 1 + (12:ℝ) • G l 2 + (6:ℝ) • G l 3)))) +
      t • eval (frame l) D01 + (A-1) • (eval (frame l) D10 + t • eval (frame l) D11) +
      (A-1)^2 • eval (frame l) D20 := by
  have x0 : frame l 0 = G l 0 := by funext k; norm_num [frame,S,sub_sub]
  have x4 : frame l 4 = S (G l 0) := by funext k; norm_num [frame,S,sub_sub]
  have x5 : frame l 5 = S (G l 1) := by funext k; norm_num [frame,S,sub_sub]
  have x8 : frame l 8 = S (S (G l 0)) := by funext k; norm_num [frame,S,sub_sub]
  have x9 : frame l 9 = S (S (G l 1)) := by funext k; norm_num [frame,S,sub_sub]
  have x10 : frame l 10 = S (S (G l 2)) := by funext k; norm_num [frame,S,sub_sub]
  have x12 : frame l 12 = S (S (S (G l 0))) := by funext k; norm_num [frame,S,sub_sub]
  have x13 : frame l 13 = S (S (S (G l 1))) := by funext k; norm_num [frame,S,sub_sub]
  have x14 : frame l 14 = S (S (S (G l 2))) := by funext k; norm_num [frame,S,sub_sub]
  have x15 : frame l 15 = S (S (S (G l 3))) := by funext k; norm_num [frame,S,sub_sub]
  simpa only [x0,x4,x5,x8,x9,x10,x12,x13,x14,x15,Three.shift_add,Three.shift_mul] using
    affine_frame (frame l) A t

end DebSokal.Four
