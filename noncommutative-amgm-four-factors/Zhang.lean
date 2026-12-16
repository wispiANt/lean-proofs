module

public import Zhang.Dimension
public import Zhang.Counterexample
public import Zhang.ScalarExtension

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

variable {A B C D : Mat n K}

/-- The operator norm extremizers for sums bounded by the identity. -/
theorem norm_classification (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    ‖block A B C D‖ = f r / 4 ↔
      ∃ x y z, LowerFrame (A+D) (A-D) (B+C) (B-C) r x y z := by
  rw [← (inputs ha hb hc hd hs).norm_iff hr, expansion,norm_real]
  norm_num
  constructor <;> intro h <;> linarith

/-- Sharpness on the upper side means that the upper endpoint is an eigenvalue. -/
theorem upper_classification (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    c / 4 ∈ spectrum ℝ (block A B C D) ↔
      ∃ x y z w, UpperFrame (A+D) (A-D) (B+C) (B-C) x y z w := by
  rw [← (inputs ha hb hc hd hs).upper_spectrum,expansion,mem_iff,mem_iff]
  apply exists_congr
  intro v
  rw [smul_mulVec]
  apply and_congr_right
  intro _
  rw [← smul_right_inj (by norm_num : (4:ℝ) ≠ 0) (m₁ := block A B C D *ᵥ v)
    (m₂ := (c/4) • v),smul_smul,show (4:ℝ)*(c/4) = c by ring]

theorem norm_minimum (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : ‖block A B C D‖ = f r / 4) : 3 ≤ Fintype.card n := by
  obtain ⟨_,_,_,a⟩ := (norm_classification hr ha hb hc hd hs).mp h
  exact a.minimum (inputs ha hb hc hd hs) hr

theorem upper_minimum (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : c / 4 ∈ spectrum ℝ (block A B C D)) :
    4 ≤ Fintype.card n ∧ A+B+C+D ≠ 1 := by
  obtain ⟨_,_,_,_,a⟩ := (upper_classification ha hb hc hd hs).mp h
  have d := inputs ha hb hc hd hs
  exact ⟨a.minimum d,fun e => a.has_slack d (by rw [← e]; abel)⟩

end
end Zhang
