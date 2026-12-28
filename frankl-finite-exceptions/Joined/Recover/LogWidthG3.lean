module

public import Joined.Recover.LogWidthCenterBudget
public import Joined.Recover.LogWidthCutBudget
public import Joined.Recover.LogWidthError
public import Joined.Recover.LogWidthExceptional
public import Joined.Recover.LogWidthFinite

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal Pointwise

namespace Window.Recover

/-- Quantifier order in §9: the recovery constant may depend on the common
constant in the two logarithmic bounds. -/
def Stmt_G3_with_log_bound : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ s : Sequence, s.Base →
    Tendsto (fun i => (s.params i).lam) atTop atTop →
    (∀ᶠ i in atTop, (s.params i).Zsq ≤ A*Real.log (s.params i).lam) →
    (∀ᶠ i in atTop, Real.log (s.params i).W ≤ A*Real.log (s.params i).lam) →
    ∀ K : ℕ → ℕ, (∀ᶠ i in atTop, NearestWidth (s.params i) (K i) (s.params i).w) →
      ∀ᶠ i in atTop,
        (relDistance (s.family i) (block (s.params i) (K i)) : ℝ) ≤
          C * (Real.log (s.params i).W/(s.params i).lam)^(((1 : ℕ) : ℝ)/((4 : ℕ) : ℝ)) *
            (1+(s.params i).Z)*(block (s.params i) (K i)).card

set_option maxHeartbeats 2800000 in
theorem log_width_g3_with_log_bound (hCouple : RecursiveCoupling) : Stmt_G3_with_log_bound := by
  intro A hA
  obtain ⟨C₀,hC₀,hCouple⟩ := hCouple
  let X := A/2+5
  let C := C₀*(X+2)
  let R₀ := C+3+(3/4 : ℝ)*3^(4/3 : ℝ)
  let M := max R₀ (9+2*C)
  let F := 2*Real.exp 3*M
  have hC : 0 < C := by dsimp [C,X]; positivity
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hM : 0 < M := hR₀.trans_le (le_max_left _ _)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨2*(46+44*F),by linarith only [hF],?_⟩
  intro s hs hLam hZbig hWbig K hK
  obtain ⟨hGeo,hW⟩ := eventually_log_width_geometry s hs hLam
  have hZ' : BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam) := by
    refine ⟨A,hA,?_⟩
    filter_upwards [hZbig,eventually_bridge_scale s hs,hLam.eventually (eventually_ge_atTop 1)]
      with i hi hB hL
    have hZsq : 0 ≤ (s.params i).Zsq := by
      have hp := hB.1
      have hp' := hB.2.1
      obtain ⟨ha,_,hu,_,_,_,_⟩ := hs.1 i
      have hu' : (0 : ℝ) ≤ (s.params i).u := by exact_mod_cast hu
      have hq : 0 ≤ 1-(s.params i).p := by linarith only [hp']
      unfold Parameters.Zsq
      positivity
    rwa [abs_of_nonneg hZsq,abs_of_nonneg (Real.log_nonneg hL)]
  have hW' : BigO (fun i => Real.log (s.params i).W) (fun i => Real.log (s.params i).lam) := by
    refine ⟨A,hA,?_⟩
    filter_upwards [hWbig,hW.eventually (eventually_ge_atTop 1),
      hLam.eventually (eventually_ge_atTop 1)] with i hi hw hL
    rwa [abs_of_nonneg (Real.log_nonneg hw),abs_of_nonneg (Real.log_nonneg hL)]
  have hScale := log_width_beta_tendsto s hs hLam hZ' hW'
  have hEdge := log_width_edge_and_score s hs hLam hZ'
  let W₀ := max 16 (max (Real.exp 1) (C₀/(Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹)))
  let ε := min (1/2) (min (1/(2*R₀)) (min (1/M) (1/(2*(1+F)))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [hGeo,eventually_bridge_scale s hs,hEdge,hZbig,hK,
    hs.2.1.eventually (eventually_ge_atTop 8),
    hW.eventually (eventually_ge_atTop W₀),hScale.eventually_lt_const hε]
    with i hGeom hB hEdge hZbig hK hr₈ hW₀ hSmall
  let a := s.params i
  let D := s.family i
  let k := K i
  let m := width a k
  let Z := a.Z
  let W := a.W
  let β := Real.log W/a.lam
  let σ := Real.sqrt (a.p*(1-a.p))
  let error (j : ℕ) := C₀*(X*Real.log W+Real.log (2+(edgeDist a.n j : ℝ)/a.r))
  obtain ⟨ha,_,hu,_,hShift,hAdm,hDom⟩ := hs.1 i
  obtain ⟨hp,hp₁,hpR₀,hpR₁,_,_⟩ := hB
  obtain ⟨hZ,hZLog,hEdge,hEdgeZ⟩ := hEdge
  have hFit : a.d ≤ a.n := (Nat.le_add_left _ _).trans ha.2.2
  have hd : 0 < a.d := by
    have hp' : 0 < (a.d : ℝ)/a.n := hp
    by_contra! h
    have hz : a.d = 0 := by omega
    rw [hz,Nat.cast_zero,zero_div] at hp'
    exact (lt_irrefl 0 hp')
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp (by linarith only [hp₁]))
  obtain ⟨hn,ht,hu',hϑ,hw,_,hwn⟩ := width_center_identities a ha hu hd
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have hW₁₆ : 16 ≤ W := (le_max_left _ _).trans hW₀
  have hWp : 0 < W := by linarith only [hW₁₆]
  have hm : 0 < m := ((by decide : 0 < 1).trans_le ha.2.1).trans_le (Nat.le_add_right _ _)
  have hmn : m < a.n := hK.1
  have hmw : |(m : ℝ)-a.w| ≤ a.r :=
    nearest_width_rounding a ha hGeom.2.2.1 (by linarith only [hwn,hn]) hK
  have hLam' : 0 < a.lam := div_pos ht hr
  have hLog : 1 ≤ Real.log W := by
    have h := ((le_max_left (Real.exp 1) _).trans (le_max_right 16 _)).trans hW₀
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hβ : 0 < β := div_pos (zero_lt_one.trans_le hLog) hLam'
  have hSmall : β*(1+Z)^2 < ε := hSmall
  have hDom := hDom k hmn.le
  have hRadius : β^(3/4 : ℝ)*Z ≤ 1 := by
    have hZ₀ : 0 ≤ Z := hZ.le
    have hβ₁ : β ≤ 1 := by
      have he := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1+Z)^2 by nlinarith only [hZ₀,sq_nonneg Z]) hβ.le
      nlinarith only [he,hSmall,show ε ≤ 1/2 from min_le_left _ _]
    have hPow : β^(3/4 : ℝ) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hβ hβ₁ (by norm_num)
    refine (mul_le_mul_of_nonneg_right hPow hZ.le).trans ?_
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hβ.le,one_pow]
    have he := mul_le_mul_of_nonneg_left (show Z^2 ≤ (1+Z)^2 by nlinarith only [hZ.le]) hβ.le
    linarith only [he,hSmall,show ε ≤ 1/2 from min_le_left _ _]
  have hUpperScale : R₀*β ≤ 1/2 := by
    have hh : β ≤ β*(1+Z)^2 :=
      le_mul_of_one_le_right hβ.le (by nlinarith only [hZ.le,sq_nonneg Z])
    have h : β ≤ 1/(2*R₀) := hh.trans (hSmall.le.trans (by dsimp [ε]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have h' := (le_div_iff₀ (show 0 < 2*R₀ by positivity)).mp h
    nlinarith only [h']
  have hCβ : C*β ≤ 1/2 := by
    have h : C ≤ R₀ := by dsimp [R₀]; linarith only [show 0 ≤ (3/4 : ℝ)*3^(4/3 : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_right h hβ.le).trans hUpperScale
  have hErr (j : ℕ) (_ : 0 < j) (hjn : j < a.n) :
      (a.r : ℝ)*error j ≤ C*β*((a.t : ℝ)+(a.u : ℝ)*j/a.n) := by
    have he : (a.r : ℝ)*W=(a.n : ℝ)*a.t/(2*a.t+(a.u : ℝ)) := by
      change a.w=_
      rw [hw,Parameters.ϑ]
      field_simp [hn.ne',show 2*(a.t : ℝ)+(a.u : ℝ) ≠ 0 by positivity] <;> ring
    have hLogBase : 1 ≤ Real.log (2+4*W) :=
      hLog.trans (Real.log_le_log hWp (by linarith only [hW₁₆]))
    exact log_width_error_budget hn (Nat.cast_nonneg _) (by exact_mod_cast hjn.le) ht hu' hr
      hLogBase (by linarith only [hW₁₆]) he (by dsimp [X]; positivity) hC₀.le
      (Nat.cast_nonneg _) (by exact_mod_cast min_le_left j (a.n-j))
  have hCount₀ : 1 ≤ a.d := hd
  have hRate₀ : 1/(2*(a.r : ℝ)) ≤ a.p := by
    apply (div_le_iff₀ (show 0 < 2*(a.r : ℝ) by positivity)).mpr
    nlinarith only [hpR₀]
  have hRate₁ : a.p ≤ 2/(a.r : ℝ) := (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hpR₁)
  obtain ⟨μ,hμ₁,hμ₂,hBad⟩ := hCouple a.r a.d a.n hr₈ hCount₀ hFit hRate₀ hRate₁
  have hμp : IsProbabilityMeasure μ := ⟨by
    have h := congrArg (fun ν : Measure (Vec a.n) => ν Set.univ) hμ₂
    change (μ.map Prod.snd) Set.univ = (stdGaussian (Vec a.n)) Set.univ at h
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans measure_univ⟩
  have hMap : μ.map Prod.fst = sliceMeasure a := uniform_bridge_slice_marginal a ha _ hμ₁
  have hUnif : μ.real {x | x.1 ∉ Window.slice a.n a.d} = 0 := by
    have h : μ ((Prod.fst ⁻¹' (Window.slice a.n a.d : Set (Row a.n)))) = 1 := by
      rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete]
      exact hμ₁.1
    have hC := measure_compl (μ := μ)
      (MeasurableSet.of_discrete.preimage measurable_fst :
        MeasurableSet (Prod.fst ⁻¹' (Window.slice a.n a.d : Set (Row a.n)))) (by finiteness)
    rw [h,measure_univ,tsub_self] at hC
    exact congrArg ENNReal.toReal hC
  let h := M*β*Z
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hhZ : Z*h ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left (show Z^2 ≤ (1+Z)^2 by nlinarith only [hZ.le]) hβ.le
    have hεM : ε ≤ 1/M := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h' := (le_div_iff₀ hM).mp ((he.trans hSmall.le).trans hεM)
    dsimp [h]
    nlinarith only [h']
  have hCenter : let den := σ*‖prefixVec a.n m‖
      |((k : ℝ)-a.p*m)/den+Z| + error m/den ≤ h := by
    have h := nearest_center_error_budget a ha hu hd hm hmn hW₁₆ hmw hβ hC.le hEdge hZ hσ error (hErr m hm hmn)
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ.le) hZ.le
  have hSmall' : (1+F)*β*Z*(1+Z) ≤ 1/2 := by
    have he := mul_le_mul_of_nonneg_left (show Z*(1+Z) ≤ (1+Z)^2 by nlinarith only [hZ.le]) hβ.le
    have hi := (he.trans hSmall.le).trans
      (show ε ≤ 1/(2*(1+F)) from
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h' := (le_div_iff₀ (show 0 < 2*(1+F) by positivity)).mp hi
    nlinarith only [h']
  have hBad' : μ.real (bridgeBad a σ error) ≤ 1*β*Z*(1+Z)*HalfBound.Phi (-Z) := by
    have hx : 1 ≤ X*Real.log W := by dsimp [X]; nlinarith only [hLog,hA]
    have hb := hBad (X*Real.log W) hx
    have hRate : μ (bridgeBad a σ error) ≤ ENNReal.ofReal (C₀*Real.exp (-(X*Real.log W))) := by
      refine (measure_mono ?_).trans hb
      rintro p ⟨j,hj,he⟩
      refine ⟨j,hj,?_⟩
      rw [Diffuse.bridgeError_eq_inner,Diffuse.countPrefix_eq_window]
      exact he
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRate
    rw [ENNReal.toReal_ofReal (by positivity)] at hReal
    have hLA : A*Real.log a.lam ≤ A*Real.log W := by
      have h := le_div_self hLam'.le hϑ hGeom.2.1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hLam' h) hA.le
    have hWL : 1+Z ≤ W := by linarith only [hZLog,Real.log_le_sub_one_of_pos hWp]
    have hCw : C₀ ≤ (Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹)*W := by
      have h := (le_max_right _ _).trans ((le_max_right _ _).trans hW₀)
      exact ((div_le_iff₀ (show 0 < Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹ by positivity)).mp h)
        |>.trans_eq (mul_comm _ _)
    have hZeq : Z^2 = a.Zsq := Real.sq_sqrt (Real.sqrt_pos.mp hZ).le
    have hFinal := log_width_exceptional_budget (show 1 ≤ W by linarith only [hW₁₆])
      hZ.le (hZeq.trans_le (hZbig.trans hLA)) hWL hCw
    rw [show -(A/2+5)*Real.log W = -(X*Real.log W) by dsimp [X]; ring] at hFinal
    have hP : W^(-3 : ℝ) ≤ (Real.sqrt W)⁻¹ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hWp.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hW₁₆]) (by norm_num)
    have hβZ : (Real.sqrt W)⁻¹ ≤ β*Z := by
      have h := le_mul_of_one_le_left (show 0 ≤ (Real.sqrt W)⁻¹ by positivity) hLog
      rw [← div_eq_mul_inv] at h
      exact h.trans hEdgeZ
    have hβZ' : β*Z ≤ 1*β*Z*(1+Z) := by
      nlinarith only [mul_nonneg hβ.le (sq_nonneg Z)]
    exact hReal.trans (hFinal.trans (mul_le_mul_of_nonneg_right
      ((hP.trans hβZ).trans hβZ') (HalfBound.Phi_pos _).le))
  have hUpper : let E := logWidthCarrier a D σ error
      (stdGaussian (Vec a.n)).real (E+transverseBall (unitPrefix a.n m) (β^(3/4 : ℝ)*Z)) ≤
        HalfBound.Phi (-Z+h) := by
    dsimp only
    let R := Z*(1-R₀*β)
    have hR : 0 < R := mul_pos hZ (by linarith only [hUpperScale])
    have hMass := log_width_enlarged_mass ha hu hShift hAdm hσ error m hR
      (log_width_cut_budget a ha hu hd hm hmn hW₁₆ hmw hβ
        (show β ≤ 1 by
          have h := le_mul_of_one_le_right hβ.le (show 1 ≤ (1+Z)^2 by nlinarith only [hZ.le,sq_nonneg Z])
          linarith only [h,hSmall,show ε ≤ 1/2 from min_le_left _ _])
        hC.le hCβ hEdge hZ hσ error hErr)
    refine hMass.trans (HalfBound.strictMono_Phi.monotone ?_)
    have hs := mul_le_mul_of_nonneg_right (le_max_left R₀ (9+2*C)) (show 0 ≤ β*Z by positivity)
    dsimp [R,h]
    nlinarith only [hs]
  have hFinite := log_width_finite a ha D (fun X hX => mem_slice.mpr (hAdm.1 X hX)) hm hmn hDom
    hσ hβ zero_le_one hF hZ hRadius error μ hMap hμ₂ hUnif hBad' hh hhZ hCenter
    (show 2*Real.exp 3*h ≤ F*β*Z from (show 2*Real.exp 3*h = F*β*Z by dsimp [h,F]; ring).le) hUpper hSmall'
  simpa only [Nat.cast_one,Nat.cast_ofNat,mul_one] using hFinite

/-- Theorem G3 with the common logarithmic bound quantified as in §9. -/
theorem log_width_g3 : Stmt_G3_with_log_bound :=
  log_width_g3_with_log_bound Diffuse.checked_recursive_coupling

end Window.Recover
