module

public import Joined.NodePriceLimit

@[expose] public section

open Window
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_comparison_limit {ι : Type*} (f : Filter ι) (P S W : ι → ℝ)
    (D L₀ C C₀ C₁ C₂ C₃ C₄ B : ℝ) (hp : Tendsto P f atTop)
    (hs : Tendsto (fun i => S i/P i) f (𝓝 0)) (hw : ∀ᶠ i in f, 0 ≤ W i ∧ W i ≤ P i) :
    Tendsto (fun i =>
      let K := P i^2
      let ε := 2*W i/K
      let E₀ := 4*C₂*(S i/K+(ε+1/K)*S i/P i)*S i
      let ρ := D*(ε+1/K)
      2*(8*S i*(C₃*(S i/P i^2+ρ*S i/P i)) + P i*(C₄*S i/P i^2)) +
      128*L₀*(C₂+64*C)*(S i^2/K + ε*S i^2/P i + S i^3/(K*P i)) +
      (64*C*S i^2/K + (C₀+C₁)*64^2*S i^2/K +
        2*B*64*S i^2/K + 2*B*64^2*S i^3/(K*P i) + E₀)) f (𝓝 0) := by
  have hu := hp.inv_tendsto_atTop
  have ht := hs.pow 2
  have hw' : Tendsto (fun i => W i/P i*(S i/P i)^2) f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht : Tendsto (fun i => (S i/P i)^2) f (𝓝 0)) ?_ ?_
    · filter_upwards [hw,hp.eventually (eventually_gt_atTop 0)] with i hi hp'
      exact mul_nonneg (div_nonneg hi.1 hp'.le) (sq_nonneg _)
    · filter_upwards [hw,hp.eventually (eventually_gt_atTop 0)] with i hi hp'
      exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hp').mpr hi.2)
  let F (x y z : ℝ) := 2*(8*C₃*(x^2+D*(2*y+z*x^2))+C₄*x) +
    128*L₀*(C₂+64*C)*(x^2+2*y+x^3) +
    (64*C*x^2+(C₀+C₁)*64^2*x^2+2*B*64*x^2+2*B*64^2*x^3+4*C₂*(x^2+2*y+z*x^2))
  have he : Tendsto (fun i => F (S i/P i) (W i/P i*(S i/P i)^2) (P i)⁻¹) f (𝓝 (F 0 0 0)) := by
    have hcont : Continuous (fun t : ℝ × ℝ × ℝ => F t.1 t.2.1 t.2.2) := by unfold F; fun_prop
    have hprod := hs.prodMk_nhds (hw'.prodMk_nhds hu)
    have res := (hcont.tendsto (0,0,0)).comp hprod
    simp only [Function.comp_def] at res
    exact res
  rw [show F 0 0 0 = 0 by simp [F]] at he
  refine he.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with i hi
  dsimp only [F]
  field_simp
  ring

end Window.Pairs
