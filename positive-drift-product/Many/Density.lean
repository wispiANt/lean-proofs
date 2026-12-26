module

-- Extracted from Many.Sampling and Many.ThreeDraw (Apache-2.0) for the unequal-bias theorem.
public import Many.Layers

@[expose] public section

open Finset EMC
namespace ThreeWise
noncomputable section
variable {n : ℕ}
def missing (F : Family n) (k : ℕ) : ℝ := 1 - (count F k : ℝ) / n.choose k

theorem missing_nonneg (F : Family n) (hk : k ≤ n) : 0 ≤ missing F k :=
  sub_nonneg.mpr ((div_le_one (by exact_mod_cast Nat.choose_pos hk :
    (0:ℝ) < n.choose k)).mpr (count_le F k))
end
end ThreeWise
namespace ThreeWise.General
open Finset
variable {n r : ℕ}
noncomputable def others (G : Fin r → Family n) (K : Fin r → ℕ) (i : Fin r) :=
  ∑ j ∈ univ.erase i, missing (G j) (K j)
end ThreeWise.General
