module

public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- The zero-mark case of §31.4a. The fixed-size completion is a
uniform sample on the whole population. -/
theorem designation_unmarked_mgf {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k ≤ M.card) (w z : α → ℝ) (L s : ℝ)
    (hz : ∑ x ∈ M, z x = 0) (hbound : ∀ x ∈ M, |z x| ≤ L) :
    wmean M w 0 (fun A => Real.exp (s * ∑ x ∈ A, z x) *
      smean (M \ A) k (fun B => Real.exp (s * ∑ x ∈ B, z x))) ≤
      Real.exp (s ^ 2 * ((k : ℝ) / M.card * ∑ x ∈ M, z x ^ 2) * Real.exp (|s| * L)) := by
  simpa [wmean] using smean_exp_linear hk hz hbound s

end
end Window.Pairs
