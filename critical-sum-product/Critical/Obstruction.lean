module
public import Critical.BlockUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

/-- Proposition 23. The error estimate is uniform over the way the extra rows split ε. -/
theorem blocks (r : ℕ) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε →
    |(1/4-bestBlock p)/√ε-1/(6*√π)| ≤ η ∧ G p ≤ bestBlock p ∧ bestBlock p < M p 1 := by
  have a : (0:ℝ) < 1/3 := by norm_num
  have u : (1:ℝ)/3 ≤ 1/2 := by norm_num
  have c := coeff_pos
  filter_upwards [block_lower v,block_upper r v,block_upper r (half_pos c),baseline a u zero_lt_one,
    small_eventually a,beta_log.eventually (gt_mem_nhds (show 0 < coeff/4 by positivity))]
    with ε l h b d s g
  intro p i j hp ne x y
  have e := s.pos
  have w := sqrt_pos.mpr e
  refine ⟨?_,gaussian_block hp,?_⟩
  · change |(1/4-bestBlock p)/√ε-coeff| ≤ η
    rw [abs_le,le_sub_iff_add_le,le_div_iff₀ w,sub_le_iff_le_add,div_le_iff₀ w]
    constructor <;> linarith only [l hp ne x y,h hp ne x y]
  have L : 1 ≤ scale ε := by linarith [s.low]
  have q : √ε ≤ β ε := sqrt_le_sqrt (le_mul_of_one_le_right e.le L)
  have z := mul_le_mul_of_nonneg_right q (by linarith : 0 ≤ scale ε)
  have f : 1-p i ∈ Set.Icc (1/3:ℝ) (1/2) := by rw [x]; exact Set.left_mem_Icc.mpr u
  linarith only [b hp ne x y,d r p hp i j ne f y,
    mul_le_mul_of_nonneg_left (length_bounds (hp.omit i) f.2 e L).2.1 e.le,
    mul_lt_mul_of_pos_left (z.trans_lt g) w,congrArg (fun r => r*scale ε) (sq_sqrt e.le),
    mul_pos c w]
end Critical.Obstruction
