module

public import Duchi.Rational

@[expose] public section

noncomputable section
namespace Duchi
open Template
variable {n : ℕ}

lemma gapTest (B : Bounds) (x : ℝ) (hx : 4 ≤ x)
    (e : 0 < (6*x^2-11*x+6)*B.d - (x-1)*(x-2)*R B - (x-1)*P B - 1) :
    x^4 * B.d > scale x * ((x-3)*B.d + R B + α x * P B + γ x) := by
  have a : 0 < x-1 := by linarith
  have b : 0 < x-2 := by linarith
  have p : 0 < x := by linarith
  apply sub_pos.mp
  convert mul_pos p e using 1
  unfold scale α γ
  field_simp
  ring

theorem negativeP (hn : 8 ≤ n) :
    (∀ i, Proj (family n linesP (fun _ => 1) i)) ∧
    equalRank (family n linesP (fun _ => 1)) ∧
    ¬ comparison (first (by omega : 4 ≤ n)) (score (family n linesP (fun _ => 1))) := by
  refine ⟨projBlocks _ _ (fun _ => checkP.unit _) (fun i => ?_), rankBlocks _ _,
    checkP.violates _ ?_⟩
  · unfold pad; split <;> simp
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  apply gapTest _ _ (by linarith)
  norm_num [P,R,certP]
  linarith [sq_nonneg ((n:ℝ)-8)]

theorem negativeW (hn : 5 ≤ n) :
    (∀ i, PSD (family n linesW weightsW i)) ∧
    ¬ comparison (first (by omega : 4 ≤ n)) (score (family n linesW weightsW)) := by
  refine ⟨psdBlocks _ _ checkW.wp,checkW.violates _ ?_⟩
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  apply gapTest _ _ (by linarith)
  norm_num [P,R,certW]
  linarith [sq_nonneg ((n:ℝ)-5)]
end Duchi
