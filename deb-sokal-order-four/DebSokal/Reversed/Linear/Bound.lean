module

public import DebSokal.Reversed.Linear.Lift

/-!
# Combining the two linear terms

Apply the marked lift estimate to the residual, then add back the nonnegative square
contribution. For any positive root list of length `n`, this bounds the evaluation of `(n
+ 1) D10 + D01` from below by zero on ordered columns.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.MarkTen

lemma bound (a : ℝ) (ha : 0 < a) :
    Pos (liftF a (run (rest tab10 pay1) []) - (1+a) • run cost []) := by
  intro i j k l
  have r := (spare_pos i j k l).lifted ha.le
  have c : Positive (lift a (run reserve [] i j k l) - (1+a) • run cost [] i j k l) := by
    by_cases u : takeAt i j k l
    · simp only [run,reserve,cost,ite_eq_left u]; exact pay_point ha.le
    simp only [run,reserve,cost,ite_eq_right u,eval,lift_zero,smul_zero,sub_zero]
    exact Positive.zero
  have e : ∀ B C : Quad, lift a (B-C) = lift a B - lift a C := by
    intro B C
    rw [sub_eq_add_neg,← neg_one_smul ℝ C,lift_add,lift_mul,neg_one_smul,sub_eq_add_neg]
  simp only [Pi.sub_apply,e] at r
  simp only [Pi.sub_apply,liftF,Pi.smul_apply]
  simpa only [sub_add_sub_cancel] using r.add c

lemma paid_iter (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive (((l.length:ℝ)+1) • iter l (run tab10 []) 0 0 0 0 +
      iter l (run tab01 []) 0 0 0 0) := by
  obtain ⟨p,q⟩ := certify short10 tiny1 pass10
  have t := marked p bound l hl
  have u := covered_pos.iterating l hl 0 0 0 0
  rw [iter_add] at u
  rw [decompose tab10 pay1,iter_add]
  simp only [Pi.add_apply] at u ⊢
  have v := (square_sum q l hl).mul (show 0 ≤ (l.length:ℝ)+1 by positivity)
  have w := ((t.add u).add (p.iterating l hl 0 0 0 0)).add v
  rw [smul_add,add_smul,one_smul]
  convert w using 1
  abel

end DebSokal.Four.MarkTen

namespace DebSokal.Four
theorem paid10_from (h01 : Propagates tab01) (h10 : Propagates tab10)
    (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive ((((l.length:ℝ)+1) • eval (frame l) D10) + eval (frame l) D01) := by
  change Positive (((l.length:ℝ)+1) • run tab10 l 0 0 0 0 + run tab01 l 0 0 0 0)
  rw [h10 l,h01 l,← List.length_reverse (as:=l)]
  exact MarkTen.paid_iter l.reverse (by simpa only [List.mem_reverse] using hl)

end DebSokal.Four
