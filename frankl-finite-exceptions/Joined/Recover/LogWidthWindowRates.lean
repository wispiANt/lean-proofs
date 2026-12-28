module

public import Joined.Recover.LogWidthAsymptotics

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

theorem log_width_edge_and_score (s : Sequence) (hs : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (hBig : BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam)) :
    ∀ᶠ i in atTop, let a := s.params i
      0 < a.Z ∧ a.Z ≤ Real.log a.W ∧
        (Real.sqrt a.W)⁻¹ ≤ Real.log a.W/a.lam ∧
        Real.log a.W/Real.sqrt a.W ≤ (Real.log a.W/a.lam)*a.Z := by
  obtain ⟨C,hC,hBig⟩ := hBig
  obtain ⟨hGeom,hW⟩ := eventually_log_width_geometry s hs hLam
  filter_upwards [hGeom,hBig,eventually_bridge_scale s hs,
    hLam.eventually (eventually_ge_atTop (Real.exp (max C 1))),
    hW.eventually (eventually_ge_atTop 1)] with i hGeom hBig hBridge hL hW
  let a := s.params i
  have hLam : 0 < a.lam := (Real.exp_pos _).trans_le hL
  have hW' : 0 < a.W := zero_lt_one.trans_le hW
  have hGeo₀ : 0 < a.ϑ := hGeom.1
  have hLW : a.lam ≤ a.W := le_div_self hLam.le hGeo₀ hGeom.2.1
  have hLog : max C 1 ≤ Real.log a.lam := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hLog' : Real.log a.lam ≤ Real.log a.W := Real.log_le_log hLam hLW
  have hLogPos : 0 ≤ Real.log a.lam := zero_le_one.trans ((le_max_right _ _).trans hLog)
  have hZsq : 0 < a.Zsq := by
    have h := (sq_pos_of_pos hLam).trans_le hBridge.2.2.2.2.1
    exact pos_of_mul_pos_right h hW'.le
  have hZ : 0 < a.Z := Real.sqrt_pos.mpr hZsq
  have hZeq : a.Z^2=a.Zsq := Real.sq_sqrt hZsq.le
  change |a.Zsq| ≤ C*|Real.log a.lam| at hBig
  rw [abs_of_pos hZsq,abs_of_nonneg hLogPos] at hBig
  have hZLog : a.Z ≤ Real.log a.lam := by
    apply le_of_sq_le_sq _ hLogPos
    rw [hZeq]
    exact hBig.trans ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hLog) hLogPos).trans_eq
      (pow_two _).symm)
  have hZL := hZLog.trans hLog'
  have hSqrt : 0 < Real.sqrt a.W := Real.sqrt_pos.mpr hW'
  have hRatio : a.lam ≤ Real.sqrt a.W*a.Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hW'.le,hZeq]
    exact hBridge.2.2.2.2.1
  have hEdge : (Real.sqrt a.W)⁻¹ ≤ a.Z/a.lam := by
    apply (le_div_iff₀ hLam).mpr
    apply le_of_mul_le_mul_left _ hSqrt
    rw [← mul_assoc,mul_inv_cancel₀ hSqrt.ne',one_mul]
    exact hRatio
  refine ⟨hZ,hZL,hEdge.trans (div_le_div_of_nonneg_right hZL hLam.le),?_⟩
  have h := mul_le_mul_of_nonneg_left hEdge (hLogPos.trans hLog')
  exact (show Real.log a.W/Real.sqrt a.W = Real.log a.W*(Real.sqrt a.W)⁻¹ from div_eq_mul_inv _ _).le.trans
    (h.trans_eq (by ring))

end Window.Recover
