module

public import Joined.Location.LocationBenchmarkMean
public import Joined.Location.LocationEndChoice

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

/-- The relative missing-label width is quadratic in the first
benchmark scale, uniformly in both location regimes. -/
theorem benchmark_mesh_error_sq {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    ∀ᶠ i in atTop, (s.params i).θ ≤ 400*(s.params i).locationZ^2 := by
  filter_upwards [location_lam_eventually_above_two_thirds hCase,
    (parameter_growth hs).2.eventually_gt_atTop 0,
    hs.2.2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hLam hd hθ
  let a := s.params i
  change 0 < a.d at hd
  have hR : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hD : (0:ℝ) < a.d := by exact_mod_cast hd
  have ht : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
  have hN : (0:ℝ) < a.N₀ := by
    exact_mod_cast (show 0 < a.N₀ by unfold Parameters.N₀; omega)
  have hu : 0 ≤ a.u := (hs.1 i).2.2.1
  have hU : 0 ≤ a.U := div_nonneg (by exact_mod_cast hu) hR.le
  have hM : (a.N₀:ℝ)*(1+a.θ) = (a.r:ℝ)*a.d := by
    have he : ((a.N₀:ℕ):ℝ) = (a.n:ℝ)-a.t := Nat.cast_sub (by omega : a.t ≤ a.n)
    unfold Parameters.θ Parameters.u
    push_cast
    field_simp
    linarith only [he]
  have hn : (a.r:ℝ)*a.d ≤ 2*a.N₀ := by
    rw [← hM]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hθ] : 1+a.θ ≤ 2) hN.le).trans_eq (by ring)
  have hθ' : a.θ*a.N₀ = (a.lam+a.U)*a.r := by
    unfold Parameters.θ Parameters.lam Parameters.U
    push_cast
    field_simp
  have hNhw : a.θ*a.d ≤ 2*(a.lam+a.U) := by
    have hp := mul_le_mul_of_nonneg_left hn (Sequence.theta_pos hs i).le
    rw [show a.θ*(2*(a.N₀:ℝ)) = 2*(a.θ*a.N₀) by ring,hθ'] at hp
    apply le_of_mul_le_mul_right _ hR
    convert hp using 1 <;> ring
  have hA : (1/300:ℝ) ≤ a.locationA := by unfold Parameters.locationA; linarith only [hLam]
  have hB : (a.lam+a.U)/2 ≤ a.locationB := by unfold Parameters.locationB; linarith only [hLam,hU]
  have hAB : 0 ≤ a.locationA*a.locationB := by
    exact mul_nonneg (by linarith only [hA]) (by linarith only [hB,hLam,hU])
  have hB' : 0 ≤ (a.lam+a.U)/2 := by linarith only [hLam,hU]
  have hP := mul_le_mul hA hB hB' (by linarith only [hA] : 0 ≤ a.locationA)
  change a.θ ≤ 400*(2*√(a.locationA*a.locationB/(a.d:ℝ)))^2
  rw [mul_pow,Real.sq_sqrt (div_nonneg hAB hD.le),← mul_div_assoc,← mul_div_assoc]
  apply (le_div_iff₀ hD).2
  norm_num
  linarith only [hNhw,hP,hLam,hU]

/-- The relative width error is negligible even at the benchmark scale. -/
theorem benchmark_mesh_error_little_o {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    LittleO (fun i => (s.params i).θ) (fun i => (s.params i).locationZ) := by
  intro δ hδ
  obtain ⟨hz,hz₀⟩ := location_benchmark_scale_limit hs hCase
  have hSmall := hz.eventually (gt_mem_nhds (div_pos hδ (show (0:ℝ) < 400 by norm_num)))
  filter_upwards [benchmark_mesh_error_sq hs hCase, hz₀, hSmall] with i h iZ hsmall
  rw [abs_of_pos (Sequence.theta_pos hs i),abs_of_pos iZ]
  have hp := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 400)).1 hsmall.le) iZ.le
  exact h.trans (by nlinarith only [hp])

end Window.Location
