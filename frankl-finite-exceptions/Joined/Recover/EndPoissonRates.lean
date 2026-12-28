module

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Joined.Recover.SectionGrid

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Window.Recover

/-- A fixed grid cell has asymptotic length r/B. -/
theorem endCell_rate_limit (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) {B : ℕ}
    (hB : 0 < B) (j : ℕ) :
    Tendsto (fun i => ((endCut (r i) B (j+1)-endCut (r i) B j : ℕ) : ℝ)/(r i : ℝ))
      atTop (𝓝 (1/(B : ℝ))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hR : Tendsto (fun i => (r i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hInv := hR.inv_tendsto_atTop
  change Tendsto (fun i => (r i : ℝ)⁻¹) atTop (𝓝 0) at hInv
  have hLo : Tendsto (fun i => 1/(B : ℝ)-(r i : ℝ)⁻¹) atTop (𝓝 (1/(B : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  have hHi : Tendsto (fun i => 1/(B : ℝ)+(r i : ℝ)⁻¹) atTop (𝓝 (1/(B : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
  all_goals
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with i hi
    have hi' : (0 : ℝ) < r i := by exact_mod_cast hi
    have hMono := Nat.div_le_div_right (Nat.mul_le_mul_right (r i) (Nat.le_succ j)) (c := B)
    rw [Nat.cast_sub (show endCut (r i) B j ≤ endCut (r i) B (j+1) from hMono)]
    have hCut (k : ℕ) : (endCut (r i) B k : ℝ) ≤ (k : ℝ)*r i/B ∧
        (k : ℝ)*r i/B < (endCut (r i) B k : ℝ)+1 := by
      rw [endCut_floor]
      exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
    have he : ((↑(j+1) : ℝ)*(r i : ℝ)/B)-j*(r i : ℝ)/B = (r i : ℝ)/B := by
      push_cast
      ring
  · rw [le_div_iff₀ hi',sub_mul,inv_mul_cancel₀ hi'.ne',div_mul_eq_mul_div,one_mul]
    linarith only [he,(hCut j).1,(hCut (j+1)).2]
  · rw [div_le_iff₀ hi',add_mul,inv_mul_cancel₀ hi'.ne',div_mul_eq_mul_div,one_mul]
    linarith only [he,(hCut j).2,(hCut (j+1)).1]

theorem choose_div_pow_limit (m r : ℕ → ℕ) (hm : Tendsto m atTop atTop) {v : ℝ}
    (hRate : Tendsto (fun i => (m i : ℝ)/r i) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun i => ((m i).choose k : ℝ)/(r i : ℝ)^k) atTop (𝓝 (v^k/k.factorial)) := by
  have he := ((isEquivalent_choose k).comp_tendsto hm).mul
    (IsEquivalent.refl (l := atTop) (u := fun i => ((r i : ℝ)^k)⁻¹))
  have h := (hRate.pow k).div_const (k.factorial : ℝ)
  have h' : Tendsto (fun i => ((m i : ℝ)^k/(k.factorial : ℝ))*((r i : ℝ)^k)⁻¹)
      atTop (𝓝 (v^k/k.factorial)) := by
    apply h.congr
    intro i
    rw [div_pow]
    ring
  refine (he.tendsto_nhds_iff.mpr h').congr ?_
  intro i
  exact (div_eq_mul_inv _ _).symm

end Window.Recover
