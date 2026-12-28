module

public import Chord.MatchedKernelCurvature
public import Chord.RatioHalfJ

@[expose] public section

/-! The positive endpoint matched to a negative endpoint is concave
in the absolute value of the negative endpoint. -/

open Set Real

namespace Chord

open AnalyticKernel

theorem positiveEndpointAtDistance_eq {m s σ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hσ : 0 < σ) (heq : g m s = g m (-σ)) :
    positiveEndpointAtDistance m (s+σ) = s := by
  let t := s+σ
  let U := exp (m*t)
  let W := exp ((1-m)*t)
  have ht : 0 < t := add_pos hs hσ
  have hU : 1 < U := one_lt_exp_iff.mpr (mul_pos hm.1 ht)
  have hW : 1 < W := one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hm.2) ht)
  have hU₀ : 0 < U := Real.exp_pos _
  have hE : exp t = U*W := by
    rw [show t = m*t+(1-m)*t by ring, Real.exp_add]
  have h := equal_kernel_exp_relation hm.1.ne' hm.2.ne heq
  rw [sub_neg_eq_add] at h
  change m*exp s*(exp t-U) = (1-m)*(U-1)*exp t at h
  rw [hE] at h
  have hrel : m*exp s*(W-1) = (1-m)*(U-1)*W := by
    apply (mul_right_inj' hU₀.ne').mp
    linear_combination h
  have hC : 0 < (1-m)/m := div_pos (sub_pos.mpr hm.2) hm.1
  have hx : exp s = ((1-m)/m)*(U-1)*W/(W-1) := by
    field_simp [hm.1.ne',(sub_pos.mpr hW).ne']
    linear_combination hrel
  have hlog := congrArg log hx
  rw [log_exp,log_div (mul_pos (mul_pos hC (sub_pos.mpr hU)) (Real.exp_pos _)).ne'
      (sub_pos.mpr hW).ne',
    log_mul (mul_pos hC (sub_pos.mpr hU)).ne' (Real.exp_pos _).ne',
    log_mul hC.ne' (sub_pos.mpr hU).ne'] at hlog
  change s = log ((1-m)/m)+log (U-1)+log W-log (W-1) at hlog
  rw [show log W=(1-m)*t by exact log_exp _] at hlog
  unfold positiveEndpointAtDistance logExpGap
  change log ((1-m)/m)+log (U-1)-log (W-1)+(1-m)*t = s
  linarith only [hlog]

noncomputable def matchedPositiveEndpoint {m : ℝ} (hm : m < 1) (σ : ℝ) : ℝ :=
  halfKernelInverse (sub_pos.mpr hm) (halfKernel m σ)

theorem matchedPositiveEndpoint_concave {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1/2) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (matchedPositiveEndpoint (show m < 1 by linarith only [hm₁])) := by
  have hm' : m < 1 := by linarith only [hm₁]
  let P := matchedPositiveEndpoint hm'
  let S (σ : ℝ) := σ+P σ
  have hpos (x : ℝ) (hx : 0 < x) : 0 < P x :=
    (halfKernelInverse_spec (sub_pos.mpr hm') (halfKernel_pos m hx)).1
  have hmatch (x : ℝ) (hx : 0 < x) : g m (P x) = g m (-x) := by
    rw [← halfKernel_eq_g_pos,← halfKernel_eq_g_neg]
    exact (halfKernelInverse_spec (sub_pos.mpr hm') (halfKernel_pos m hx)).2
  have hF (x : ℝ) (hx : 0 < x) : positiveEndpointAtDistance m (S x) = P x := by
    have h := positiveEndpointAtDistance_eq ⟨hm,hm'⟩ (hpos x hx) hx (hmatch x hx)
    simpa only [S,add_comm x] using h
  have hPmono : StrictMonoOn P (Ioi 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := hx
    have hy₀ : 0 < y := hy
    have hx' : x ∈ Ici (0 : ℝ) := hx₀.le
    have hy' : y ∈ Ici (0 : ℝ) := hy₀.le
    exact halfKernelInverse_strictMonoOn (sub_pos.mpr hm')
      (halfKernel_pos m hx₀) (halfKernel_pos m hy₀) (halfKernel_strictMonoOn m hx' hy' hxy)
  have hSmono : MonotoneOn S (Ioi 0) := fun x hx y hy hxy =>
    add_le_add hxy (hPmono.monotoneOn hx hy hxy)
  have hPcont : ContinuousOn P (Ioi 0) := by
    have hC : Continuous (halfKernel m) := continuous_iff_continuousAt.mpr
      fun t => (hasDerivAt_halfKernelSlope_input m t).continuousAt
    exact (continuousOn_halfKernelInverse (sub_pos.mpr hm')).comp hC.continuousOn
      (fun x hx => halfKernel_pos m hx)
  have hScont : ContinuousOn S (Ioi 0) := continuous_id.continuousOn.add hPcont
  have hconc := positiveEndpointAtDistance_concave hm hm₁
  change ConcaveOn ℝ _ P
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  let w := a*x+b*y
  let v := a*S x+b*S y
  have hmin : 0 < min x y := lt_min hx hy
  have hsub : Icc (min x y) (max x y) ⊆ Ioi 0 :=
    fun _ h => hmin.trans_le h.1
  have hxx : x ∈ Icc (min x y) (max x y) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hyy : y ∈ Icc (min x y) (max x y) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hle₁ := mul_le_mul_of_nonneg_left (hSmono hmin hx hxx.1) ha
  have hle₂ := mul_le_mul_of_nonneg_left (hSmono hmin hy hyy.1) hb
  have hge₁ := mul_le_mul_of_nonneg_left (hSmono hx (hsub ⟨min_le_max,le_rfl⟩) hxx.2) ha
  have hge₂ := mul_le_mul_of_nonneg_left (hSmono hy (hsub ⟨min_le_max,le_rfl⟩) hyy.2) hb
  have hV : v ∈ Icc (S (min x y)) (S (max x y)) :=
    ⟨by change S (min x y) ≤ a*S x+b*S y
        calc
          _ = a*S (min x y)+b*S (min x y) := by rw [← add_mul,hab,one_mul]
          _ ≤ _ := add_le_add hle₁ hle₂,
      by change a*S x+b*S y ≤ S (max x y)
         calc
           _ ≤ a*S (max x y)+b*S (max x y) := add_le_add hge₁ hge₂
           _ = _ := by rw [← add_mul,hab,one_mul]⟩
  obtain ⟨z,hz,hSv⟩ := intermediate_value_Icc min_le_max (hScont.mono hsub) hV
  have hz₀ : z ∈ Ioi (0 : ℝ) := hsub hz
  have hSx : S x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (add_pos (mem_Ioi.mp hx) (hpos x hx))
  have hSy : S y ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (add_pos (mem_Ioi.mp hy) (hpos y hy))
  have hJ := hconc.2 hSx hSy ha hb hab
  change a*positiveEndpointAtDistance m (S x)+b*positiveEndpointAtDistance m (S y) ≤
    positiveEndpointAtDistance m v at hJ
  rw [hF x hx,hF y hy,← hSv,hF z hz₀] at hJ
  have hzw : z ≤ w := by
    dsimp [S,v,w] at hSv ⊢
    nlinarith only [hSv,hJ]
  have hw₀ : w ∈ Ioi (0 : ℝ) := mem_Ioi.mpr ((mem_Ioi.mp hz₀).trans_le hzw)
  exact hJ.trans (hPmono.monotoneOn hz₀ hw₀ hzw)

end Chord
