module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.G4BenchmarkGeometry
public import Joined.G4WindowSetup

@[expose] public section

/-! The standardized benchmark threshold and the coupling error both
vanish in the diverging diffuse regime. -/

open Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Diffuse

def g4BenchmarkScale (a : Window.Parameters) (m : ℕ) : ℝ :=
  g4Sigma a * ‖prefixVec a.n m‖

theorem G4_benchmark_limits (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ,
      (∀ᶠ i in atTop, let a := s.params i; let m := Window.width a (K i)
        0 < m ∧ m < a.n ∧ 0 < g4BenchmarkScale a m) ∧
      Tendsto (fun i => let a := s.params i; let m := Window.width a (K i)
        ((K i:ℝ)-a.p*m)/g4BenchmarkScale a m) atTop (𝓝 0) ∧
      Tendsto (fun i => let a := s.params i; let m := Window.width a (K i)
        C*(Real.log (2+a.W)+bridgeEdgeLog a.n a.r m)/g4BenchmarkScale a m) atTop (𝓝 0) := by
  have hW := Window.Sequence.width_tendsto hs
  have hϑ : ∀ᶠ i in atTop, (s.params i).ϑ ≤ 1 := by
    filter_upwards [hs.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
    have h := Window.width_parameters (hs.1 i).1 (hs.1 i).2.2.1
    linarith only [hi,h.2.2.2.1]
  have hK : ∀ᶠ i in atTop, ∃ K : ℕ, let a := s.params i
      (Window.width a K : ℝ) ≤ a.w ∧ a.w < Window.width a K+a.r ∧
      Window.width a K < a.n := by
    filter_upwards [hϑ] with i hi
    exact G4_pure_width_geometry (s.params i) (hs.1 i).1 (hs.1 i).2.2.1 hi
  classical
  let Q (i k : ℕ) : Prop := let a := s.params i
    (Window.width a k : ℝ) ≤ a.w ∧ a.w < Window.width a k+a.r ∧ Window.width a k < a.n
  let K (i : ℕ) := if h : ∃ k, Q i k then Classical.choose h else 0
  have hK' : ∀ᶠ i in atTop, Q i (K i) := by
    filter_upwards [hK] with i hi
    have h : ∃ k, Q i k := hi
    simpa only [K,dite_eq_left h] using Classical.choose_spec h
  let scale (i : ℕ) := g4BenchmarkScale (s.params i) (Window.width (s.params i) (K i))
  have hgeo : ∀ᶠ i in atTop, let a := s.params i; let m := Window.width a (K i)
      0 < m ∧ m < a.n ∧ 0 < scale i ∧ a.W/8 ≤ (scale i)^2 ∧
      (a.p*m-(K i:ℝ))^2 ≤ 8*a.Zsq*(scale i)^2 ∧
      bridgeEdgeLog a.n a.r m ≤ Real.log (2+a.W) := by
    filter_upwards [hW.eventually_ge_atTop 2,hK',G4_sigma_bounds s hs] with i hWi hKi hσ
    let a := s.params i
    let m := Window.width a (K i)
    have ha : a.Valid := (hs.1 i).1
    have hu := (hs.1 i).2.2.1
    have hMi : m < a.n := hKi.2.2
    have hm₀ : 0 < m := by unfold m Window.width; have := ha.2.1; omega
    obtain ⟨⟨hm₁,hm₂,hm₃⟩,hcut⟩ := G4_cut_mean_geometry a ha hu hWi (K i) hKi.1 hKi.2.1
    have hn : 0 < a.n := hm₀.trans hMi
    have hr : 0 < a.r := lt_of_lt_of_le (by norm_num) ha.1
    have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
    have hn' : (0:ℝ) < a.n := by exact_mod_cast hn
    have hnorm : a.w/4 ≤ ‖prefixVec a.n m‖^2 := by
      rw [← real_inner_self_eq_norm_sq,prefixVec_covariance hn le_rfl hMi.le]
      have h : (m:ℝ)/a.n ≤ 1/2 := (div_le_iff₀ hn').mpr (by linarith)
      nlinarith only [hm₁,mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (Nat.cast_nonneg (α := ℝ) m)]
    have hsq : a.W/8 ≤ (scale i)^2 := by
      change _ ≤ (g4Sigma a * ‖prefixVec a.n m‖)^2
      rw [mul_pow]
      have hwp : 0 ≤ a.w/4 := by
        change 0 ≤ (a.r:ℝ)*a.W/4
        exact div_nonneg (mul_nonneg hr'.le (by linarith only [hWi])) (by norm_num)
      have h := mul_le_mul hσ.2.1 hnorm hwp (sq_nonneg (g4Sigma a))
      have he : 1/(2*(a.r:ℝ))*(a.w/4) = a.W/8 := by unfold Window.Parameters.w; field_simp; ring
      rwa [he] at h
    have hpos : 0 < scale i := by
      change 0 < g4Sigma a * ‖prefixVec a.n m‖
      have hnormpos : 0 < ‖prefixVec a.n m‖ := by
        have hposW : 0 < a.w := mul_pos hr' (by linarith only [hWi])
        have hposSq : 0 < ‖prefixVec a.n m‖^2 := (div_pos hposW (by norm_num)).trans_le hnorm
        exact (norm_nonneg _).lt_of_ne' fun h => by simp [h] at hposSq
      exact mul_pos hσ.1 hnormpos
    refine ⟨hm₀,hMi,hpos,hsq,hcut,?_⟩
    unfold bridgeEdgeLog
    apply Real.log_le_log (by positivity)
    refine add_le_add le_rfl ((div_le_iff₀ hr').mpr ?_)
    change ((min m (a.n-m):ℕ):ℝ) ≤ a.W*a.r
    exact (show ((min m (a.n-m):ℕ):ℝ) ≤ m by exact_mod_cast min_le_left m (a.n-m)).trans
      (hm₂.trans_eq (mul_comm _ _))
  refine ⟨K,hgeo.mono (fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩),?_,?_⟩
  · let cutoff (i : ℕ) : ℝ :=
      let a := s.params i
      ((K i:ℝ)-a.p*Window.width a (K i))/scale i
    change Tendsto cutoff atTop (𝓝 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have htop := hZ.const_mul (Real.sqrt 8)
    rw [mul_zero] at htop
    refine tendsto_const_nhds.squeeze' htop (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hgeo] with i hi
    let a := s.params i
    have hpos := hi.2.2.1
    have hsq := hi.2.2.2.2.1
    have hZq := Window.Sequence.Zsq_nonneg hs i
    rw [abs_div,abs_of_nonneg hpos.le]
    apply (div_le_iff₀ hpos).mpr
    apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hpos.le)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),
      Real.sq_sqrt hZq]
    have he : ((K i:ℝ) - a.p*Window.width a (K i))^2 = (a.p*Window.width a (K i)-(K i:ℝ))^2 := by ring
    rw [he]
    exact hsq
  · let Err (i : ℕ) : ℝ :=
      let a := s.params i
      C*(Real.log (2+a.W)+bridgeEdgeLog a.n a.r (Window.width a (K i)))/scale i
    change Tendsto Err atTop (𝓝 0)
    have hlog : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    have hW' : Tendsto (fun i => 2+(s.params i).W) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_left (by norm_num)) hW
    have hlim := (hlog.comp hW').const_mul (8*C)
    rw [mul_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim ?_ ?_
    · filter_upwards [hgeo,hW.eventually_ge_atTop 2] with i hi hWi
      have hx : 0 ≤ Real.log (2+(s.params i).W) := Real.log_nonneg (by linarith)
      exact div_nonneg (mul_nonneg hC (add_nonneg hx
        (Real.log_nonneg (le_trans (by norm_num) (le_add_of_nonneg_right (by positivity)))))) hi.2.2.1.le
    · filter_upwards [hgeo,hW.eventually_ge_atTop 2] with i hi hWi
      let a := s.params i
      let m := Window.width a (K i)
      have hpos := hi.2.2.1
      have hl := hi.2.2.2.2.2
      have hroot₀ : 0 < Real.sqrt (2+a.W) := Real.sqrt_pos.mpr (by linarith)
      have hD : Real.sqrt (2+a.W) ≤ 4*scale i := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [Real.sq_sqrt (by linarith),mul_pow]
        nlinarith only [hi.2.2.2.1,hWi]
      have hLog : 0 ≤ Real.log (2+a.W) := Real.log_nonneg (by linarith)
      change C*(Real.log (2+a.W)+bridgeEdgeLog a.n a.r m)/scale i ≤
        (8*C)*(Real.log (2+a.W)/Real.sqrt (2+a.W))
      rw [← mul_div_assoc,div_le_div_iff₀ hpos hroot₀]
      have h := mul_le_mul_of_nonneg_right hD (mul_nonneg (by linarith : 0 ≤ 2*C) hLog)
      have hEdge : Real.log (2+a.W)+bridgeEdgeLog a.n a.r m ≤ 2*Real.log (2+a.W) := by
        dsimp [a,m] at *
        linarith only [hl]
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEdge hC) hroot₀.le
      nlinarith only [h,h']

end Diffuse
