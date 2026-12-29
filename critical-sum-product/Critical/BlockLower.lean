module
public import Critical.BlockSup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def choice (ε : ℝ) := ⌊(2*coeff/3)/√ε⌋₊

theorem sqrt_zero' : Tendsto (fun ε => √ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using eps_zero.sqrt

theorem choice_top : Tendsto choice (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro k
  have a := coeff_pos
  filter_upwards [self_mem_nhdsWithin,(sqrt_zero'.const_mul (k:ℝ)).eventually
    (gt_mem_nhds (show (k:ℝ)*0 < 2*coeff/3 by rw [mul_zero]; positivity))] with ε e g
  exact Nat.le_floor ((le_div_iff₀ (sqrt_pos.mpr (show 0 < ε from e))).mpr g.le)

theorem choice_scale :
    Tendsto (fun ε => (3*(choice ε:ℝ)+2)*√ε) (𝓝[>] 0) (𝓝 (2*coeff)) := by
  have a : Tendsto (fun ε => 2*coeff-√ε) (𝓝[>] (0:ℝ)) (𝓝 (2*coeff)) := by
    simpa using sqrt_zero'.const_sub (2*coeff)
  have b : Tendsto (fun ε => 2*coeff+2*√ε) (𝓝[>] (0:ℝ)) (𝓝 (2*coeff)) := by
    simpa using (sqrt_zero'.const_mul 2).const_add (2*coeff)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε e
    have g := (div_lt_iff₀ (sqrt_pos.mpr (show 0 < ε from e))).mp
      (Nat.lt_floor_add_one ((2*coeff/3)/√ε))
    unfold choice; linarith
  filter_upwards [self_mem_nhdsWithin] with ε e
  have w := sqrt_pos.mpr (show 0 < ε from e)
  have := coeff_pos
  have g := (le_div_iff₀ w).mp (Nat.floor_le (show 0 ≤ (2*coeff/3)/√ε by positivity))
  unfold choice; linarith

theorem block_lower (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {r : ℕ} {p : Fin r → ℝ} {i j : Fin r},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε →
    1/4-(coeff+η)*√ε ≤ bestBlock p := by
  have h := (line_limit 2 0).comp choice_top
  have a := coeff_pos
  norm_num at h
  have t := ((h.pow 2).div choice_scale (by positivity)).add (choice_scale.div_const 4)
  rw [show (-coeff)^2/(2*coeff)+2*coeff/4 = coeff by field_simp; ring] at t
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds (lt_add_of_pos_right coeff v))]
    with ε e l
  intro r p i j hp ne x y
  let k := choice ε
  have w := sqrt_pos.mpr (show 0 < ε from e)
  have f : lineMass 2 0 k = cdf (3*k+2) (1/3) k := by simp [lineMass,cutoff_eq,cdf]
  change (√(3*(k:ℝ)+2)*(lineMass 2 0 k-1/2))^2/((3*(k:ℝ)+2)*√ε)+
    (3*(k:ℝ)+2)*√ε/4 < coeff+η at l
  rw [f,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 3*k+2)] at l
  rw [mul_div_mul_left _ _ (by positivity : 3*(k:ℝ)+2 ≠ 0)] at l
  apply le_trans _ (test_block hp ne y x k)
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ w] at l
  linarith only [l,congrArg (fun z => (3*(k:ℝ)+2)*z) (sq_sqrt (show 0 ≤ ε from le_of_lt e)) ]
end Critical.Obstruction
