module

public import Joined.Location.EndProjectionBounds
public import Joined.Location.ExtremeCell

@[expose] public section

namespace Location

open Finset LastTools

/-- The extreme-cell comparison, with the rank law feeding the
independent-copy lower bound and the slice feeding the sixth moment. -/
theorem extreme_rank_payment {α : Type*} [DecidableEq α] (M : Finset α) (d : ℕ)
    (hd : d ≤ M.card) (J : Finset α → ℕ) (S : Finset ℕ) (p W R : ℕ → ℝ)
    (μ T Y e : ℝ) (h0 : 0 ∈ S) (hp : ∀ j ∈ S, 0 ≤ p j)
    (hMass : ∑ j ∈ S,p j = 1) (hp0 : 0 < p 0) (he : 0 < e) (hY : 0 ≤ Y)
    (hLaw : ∀ a : ℕ → ℝ, smean M d (fun X => a (J X)) = ∑ j ∈ S,p j*a j)
    (hμ : smean M d (fun X => (J X:ℝ)) = μ)
    (hW : Monotone W) (hW₀ : ∀ j, 0 ≤ W j ∧ W j ≤ 1) (hR : Monotone R)
    (hJump : ∀ j ∈ S, 0 < j → e ≤ R j-R 0)
    (hSix : smean M d (fun X => |(J X:ℝ)-μ|^(6:ℝ)) ≤ T)
    (hCov : rankCov S p W R ≤ Y) :
    |smean M d (fun X => W (J X)*((J X:ℝ)-μ))| ≤
      (Y/(p 0*e))^(5/6:ℝ)*T^(1/6:ℝ) := by
  have h := rankPairSum_atom_gain S p W R e h0 hp hW hR hJump
  rw [rankPairSum_eq_covariance S p W R hMass] at h
  change _ ≤ 2*rankCov S p W R at h
  refine extreme_cell_projection M d hd J W μ (p 0*e) Y T hμ hW hW₀ hSix
    (mul_pos hp0 he) hY ?_
  rw [hLaw (fun j => W j-W 0)]
  have hh := h.trans (mul_le_mul_of_nonneg_left hCov (by norm_num : (0:ℝ) ≤ 2))
  linarith only [hh]

end Location
