module

public import Joined.Recover.LocalRankEventBound
public import Joined.Recover.PrefixGrid

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- The short-increment tail at the grid scale. A nonzero gap of length
at most `ς r / v²` gives a bound independent of the family parameters. -/
theorem grid_probability_scale {v ε ς : ℝ} {r Y : ℕ}
    (hv : 0 < v) (hε : 0 < ε) (hς : 0 < ς) (hr : 0 < r) (hY : 0 < Y)
    (hGap : (Y : ℝ) ≤ ς*(r : ℝ)/v^2) (hScale : ε*v ≤ 4*ς) :
    2*Real.exp (-(1/216 : ℝ)*(ε/(2*v))*min 1 ((ε/(2*v))*r/(2*Y))) ≤
      2*Real.exp (-(ε^2/(1728*ς))) := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hSmall : ε*v/(4*ς) ≤ 1 := (div_le_one (by positivity)).mpr hScale
  have hMin : ε*v/(4*ς) ≤ min 1 ((ε/(2*v))*r/(2*Y)) := by
    refine le_min hSmall ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := (le_div_iff₀ (sq_pos_of_pos hv)).mp hGap
    have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ ε/v by positivity)
    have he₁ : ε/v*((Y : ℝ)*v^2)=ε*v*Y := by field_simp [hv.ne']
    have he₂ : ε/v*(ς*(r : ℝ))*2=ε/(2*v)*r*(4*ς) := by ring
    rw [he₁] at hp
    nlinarith only [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ 2 by norm_num),he₂]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h := mul_le_mul_of_nonneg_left hMin (show 0 ≤ (1/216 : ℝ)*(ε/(2*v)) by positivity)
  have he : (1/216 : ℝ)*(ε/(2*v))*(ε*v/(4*ς)) = ε^2/(1728*ς) := by
    field_simp [hv.ne',hς.ne']
    ring
  rw [he] at h
  linarith only [h]

set_option maxHeartbeats 850000 in
/-- Uniform per-gap counts give a single loss bound for the grid. -/
theorem grid_bad_rows {a : Parameters} {D : Family a.n} (G : Finset ℕ)
    (P : ℕ → Row a.n → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hLocal : ∀ j ∈ G, ((D.filter (P j)).card : ℝ) ≤ B) :
    ((D.filter (fun X => ∃ j ∈ G, P j X)).card : ℝ) ≤ (G.card : ℝ)*B := by
  classical
  let R : ℕ → Family a.n := fun j => D.filter (P j)
  have hS : D.filter (fun X => ∃ j ∈ G, P j X) ⊆ G.biUnion R := by
    intro X hX
    obtain ⟨hXD,j,hG,hP⟩ := mem_filter.mp hX
    exact mem_biUnion.mpr ⟨j,hG,mem_filter.mpr ⟨hXD,hP⟩⟩
  have h : (D.filter (fun X => ∃ j ∈ G, P j X)).card ≤ ∑ j ∈ G, (R j).card :=
    (card_le_card hS).trans card_biUnion_le
  have hh : ((D.filter (fun X => ∃ j ∈ G, P j X)).card : ℝ) ≤ ∑ j ∈ G, ((R j).card : ℝ) :=
    by exact_mod_cast h
  exact hh.trans ((sum_le_sum hLocal).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end Window.Recover
