module
public import Critical.Rate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Filter Topology Real
namespace Critical
variable {r : ℕ} {p : Fin r → ℝ}

theorem error_rate (hp : Parameters p) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → error p k ≤ B / √k := by
  let j : Fin r := ⟨0,by have := hp.rows; omega⟩
  have h := hp.omit j
  have l := h.1
  have u := sub_pos.mpr h.2
  have hr : 0 < r-1 := by have := hp.rows; omega
  refine ⟨((r-1 : ℕ) : ℝ)*(1/((1-p j)*(1-(1-p j)))),by positivity,fun k hk => ?_⟩
  exact le_trans (ciInf_le (f := fun i : Fin r => window (r-1) k (1-p i))
    ⟨0,by rintro _ ⟨i,rfl⟩; exact window_nonneg (hp.omit i) _ _⟩ j)
    (window_bound h hk (r-1))

theorem L_limit (hp : Parameters p) (t : ℕ) : Tendsto (L p t) atTop (𝓝 (M p t)) := by
  obtain ⟨B,_,e⟩ := error_rate hp
  have h := (tendsto_const_nhds (x := M p t)).sub
    ((tendsto_const_nhds (x := B)).div_atTop root_top)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds _
    (Eventually.of_forall (L_le_M hp t))
  filter_upwards [eventually_gt_atTop 0] with k hk
  linarith [M_le_L_error hp t k,e k hk]

theorem all : All := by
  intro r t p hp ht
  exact ⟨Mn_limit hp t,L_zero hp ht,L_mono hp t,L_limit hp t,error_rate hp,
    fun k => ⟨L_le_M hp t k,M_le_L_error hp t k,L_realized hp t k,
      fun C h => ⟨lift_cross hp h,lift_row hp t C,lift_limit hp t C⟩⟩⟩
end Critical
