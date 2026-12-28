module

public import Joined.Window.DiffuseReduction
public import Joined.Window.LocationWidth
public import Joined.Window.RankCentral

@[expose] public section

open Filter
open scoped Topology

namespace Window

/-- At any location width the rank parameter is comparable with the natural
width, and both sampling rates are comparable with the reference rate. -/
theorem location_rank_comparison {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ i in atTop, let a := s.params i; let b := Split.pure a (K i)
        c * a.W ≤ (K i : ℝ) ∧ (K i : ℝ) ≤ 2 * a.W ∧
        (K i : ℝ) / 3 ≤ b.g ∧
        a.ϑ / 2 ≤ b.α ∧ b.α ≤ C * a.ϑ ∧ a.ϑ / 2 ≤ b.β ∧ b.β ≤ C * a.ϑ := by
  obtain ⟨κ, hκ, hComp⟩ := location_width_comparable hs hCase
  let C := max (2 / κ) 4
  refine ⟨κ / 4, C, by positivity, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  have hNear := hLoc.2.eventually
    (Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3/2 by norm_num))
  have hRate := (theta_width_tendsto hs).eventually (gt_mem_nhds (show 0 < κ / 4 by positivity))
  filter_upwards [hComp, hNear, hRate, hLoc.1] with i hComp hNear hRate hPure
  let a := s.params i
  let b := Split.pure a (K i)
  change (κ / 4) * a.W ≤ (K i : ℝ) ∧ (K i : ℝ) ≤ 2 * a.W ∧
      (K i : ℝ) / 3 ≤ b.g ∧ a.ϑ / 2 ≤ b.α ∧ b.α ≤ C * a.ϑ ∧
      a.ϑ / 2 ≤ b.β ∧ b.β ≤ C * a.ϑ
  have hv := (hs.1 i).1
  have hu := (hs.1 i).2.2.1
  have hr : 0 < (a.r : ℝ) := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
  have hGeom := width_parameters hv hu
  have hϑ := hGeom.2.1
  have hw : 0 < a.w := mul_pos hr (div_pos
    ((by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)) hϑ)
  have hW : 0 < a.W := div_pos
    ((by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)) hϑ
  have hHalf := hGeom.2.2.2.2.2.1
  have hLocPos : 0 < a.locationWidth := (mul_pos hκ hw).trans_le hComp.1
  have hmLow := (lt_div_iff₀ hLocPos).1 hNear.1
  have hmHigh := (div_lt_iff₀ hLocPos).1 hNear.2
  change (1 : ℝ) / 2 * a.locationWidth < (b.m : ℝ) at hmLow
  change (b.m : ℝ) < (3 : ℝ) / 2 * a.locationWidth at hmHigh
  change κ * a.w ≤ a.locationWidth ∧ a.locationWidth ≤ a.w at hComp
  have hbmL : κ * a.w / 2 ≤ (b.m : ℝ) := by linarith only [hmLow, hComp.1]
  have hbmH : (b.m : ℝ) ≤ 3/2 * a.w := by linarith only [hmHigh, hComp.2]
  have hbmPos : 0 < (b.m : ℝ) := (by positivity : 0 < κ * a.w / 2).trans_le hbmL
  have hN : (b.N : ℝ) = (a.n : ℝ) - b.m := Nat.cast_sub hPure.2.le
  have hNpos : 0 < (b.N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hPure.2
  have hLocal := local_width_ratios hv hu (K i) hPure.2 hPure.1
  have hKLow : κ / 4 * a.W ≤ (K i : ℝ) := by
    have hmi : κ / 2 ≤ (b.m : ℝ) / a.w := (le_div_iff₀ hw).mpr (by linarith only [hbmL])
    exact (le_div_iff₀ hW).mp (by linarith only [hmi, hLocal.1, hRate])
  have hKHigh : (K i : ℝ) ≤ 2 * a.W := by
    have hmi := (div_le_iff₀ hw).mpr hbmH
    exact (div_le_iff₀ hW).mp (by linarith only [hmi, hLocal.1, hϑ])
  have hg : (K i : ℝ) / 3 ≤ (b.g : ℝ) := by
    have hu' : ((a.u : ℤ) : ℝ) = ((a.r : ℝ) * a.d - a.n) := by simp [Parameters.u]
    have hu₀ : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
    have hm : (b.m : ℝ) = a.t + (a.r : ℝ) * K i := by simp [b, Split.pure, width]
    have hg : (b.g : ℝ) = (a.d : ℝ) - K i := Nat.cast_sub hPure.1
    apply le_of_mul_le_mul_left _ hr
    rw [hg]
    nlinarith only [hbmH, hHalf, hu', hu₀, hm, Nat.cast_nonneg (α := ℝ) a.t]
  have hAlpha : b.α = (a.w / b.m) * a.ϑ := (div_eq_iff hϑ.ne').mp hLocal.2.1
  have hBeta : b.β = ((a.n - a.w) / b.N) * a.ϑ := by
    apply (div_eq_iff hϑ.ne').mp
    have hβ := hLocal.2.2
    change b.β / a.ϑ = 1 + ((b.m : ℝ) - a.w) / b.N at hβ
    rw [hβ, ← div_self (show (b.N : ℝ) ≠ 0 from hNpos.ne'), ← add_div]
    congr 1
    linarith only [hN]
  rw [hAlpha, hBeta]
  refine ⟨hKLow, hKHigh, hg, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, mul_comm a.ϑ]
    apply mul_le_mul_of_nonneg_right _ hϑ.le
    apply (le_div_iff₀ hbmPos).mpr
    linarith only [hbmH, hw]
  · apply mul_le_mul_of_nonneg_right _ hϑ.le
    apply (div_le_iff₀ hbmPos).mpr
    calc
      a.w = (2 / κ) * (κ * a.w / 2) := by field_simp
      _ ≤ (2 / κ) * b.m := mul_le_mul_of_nonneg_left hbmL (by positivity)
      _ ≤ C * b.m := mul_le_mul_of_nonneg_right (le_max_left _ _) hbmPos.le
  · rw [div_eq_mul_inv, mul_comm a.ϑ]
    apply mul_le_mul_of_nonneg_right _ hϑ.le
    apply (le_div_iff₀ hNpos).mpr
    linarith only [hN, hHalf, hbmPos]
  · apply mul_le_mul_of_nonneg_right _ hϑ.le
    apply (div_le_iff₀ hNpos).mpr
    have hQ : a.n - a.w ≤ 4 * (b.N : ℝ) := by linarith only [hN, hbmH, hHalf, hw]
    exact hQ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hNpos.le)

/-- In the unbounded-λ location case, the location width is asymptotic to
the near-optimal width used in (A). -/
theorem location_width_ratio_delta {s : Sequence} (hs : s.Base) (hΔ : CaseDelta s) :
    Tendsto (fun i => (s.params i).locationWidth / (s.params i).w) atTop (𝓝 1) := by
  let a := s.params
  let L i := (a i).lam
  let D i := 2 * L i + (a i).U
  have hU (i : ℕ) : 0 ≤ (a i).U := by
    have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    exact div_nonneg (by exact_mod_cast (hs.1 i).2.2.1) hr.le
  have hD : Tendsto D atTop atTop := by
    apply tendsto_atTop_mono (fun i => le_add_of_nonneg_right (hU i))
    exact hΔ.1.const_mul_atTop (by norm_num)
  have hNum : Tendsto (fun i => 1 - (2/3 : ℝ) / L i) atTop (𝓝 1) := by
    have h := hΔ.1.inv_tendsto_atTop.const_mul (2/3 : ℝ)
    simpa only [mul_zero, sub_zero, div_eq_mul_inv, Function.comp_apply, Pi.inv_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hDen : Tendsto (fun i => 1 - (D i)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply, Pi.inv_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hD.inv_tendsto_atTop
  have h := hNum.div hDen one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hΔ.1.eventually_gt_atTop 1] with i hLi
  let M := a i
  have hDpos : 1 < D i := by dsimp [D]; linarith [hU i]
  have hLpos : 0 < L i := zero_lt_one.trans hLi
  have hn : 0 < (M.n : ℝ) := by
    have hv := (hs.1 i).1
    have hN : 0 < (s.params i).n := by have := hv.2.1; have := hv.2.2; omega
    exact_mod_cast hN
  have hr : 0 < (M.r : ℝ) := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hW : M.w = L i / D i * M.n := by
    have hDcalc : D i = ((M.t : ℝ) + M.t + M.u) / M.r := by
      dsimp [D, L, Parameters.lam, Parameters.U, M, a]
      rw [add_div]
      ring
    rw [hDcalc]
    change M.w = ((M.t : ℝ) / M.r) / (((M.t : ℝ) + M.t + M.u) / M.r) * M.n
    rw [div_div_div_cancel_right₀ hr.ne',
      (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.2.2.2.1]
    change (M.n : ℝ) * M.t / ((M.t : ℝ) + M.t + M.u) = _
    ring
  have hLoc : M.locationWidth = (L i - 2/3) / (D i - 1) * M.n := by
    unfold Parameters.locationWidth Parameters.locationX Parameters.locationA Parameters.locationB
    dsimp [L, D]
    congr 2
    ring
  change (1 - (2/3 : ℝ) / L i) / (1 - (D i)⁻¹) = M.locationWidth / M.w
  rw [hW, hLoc]
  field_simp [hDpos.ne', (zero_lt_one.trans hDpos).ne', hLpos.ne', hn.ne']

theorem location_width_assumptionA {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {c₁ : ℝ} (hc₁ : c₁ ≤ 1 / 3) :
    AssumptionA s K c₁ := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  obtain ⟨c, C, hc, hC, hComp⟩ := location_rank_comparison hs hCase hLoc
  rcases hCase with ⟨L, hS, hL⟩ | hΔ
  · have hK : Tendsto K atTop atTop := by
      refine tendsto_atTop.mpr fun T => ?_
      have hInf := ((Sequence.width_tendsto hs).const_mul_atTop hc).eventually_ge_atTop (T : ℝ)
      filter_upwards [hInf, hComp] with i hInf hComp
      exact_mod_cast hInf.trans hComp.1
    have hG : ∀ᶠ i in atTop, c₁ * (K i : ℝ) ≤ (b i).g := by
      filter_upwards [hComp] with i hComp
      exact (mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg _)).trans
        (by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hComp.2.2.1)
    have hBounds : ∀ᶠ i in atTop, 0 ≤ (b i).α ∧ 0 ≤ (b i).β ∧
        (b i).α ≤ (2*C) * (b i).β ∧ (b i).β ≤ (2*C) * (b i).α := by
      filter_upwards [hComp] with i h
      have hϑ := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
      obtain ⟨_, _, _, hAl, hAu, hBl, hBu⟩ := h
      refine ⟨(by positivity : 0 ≤ (a i).ϑ / 2).trans hAl,
        (by positivity : 0 ≤ (a i).ϑ / 2).trans hBl, ?_, ?_⟩
      · nlinarith only [hAu, mul_le_mul_of_nonneg_left hBl hC.le]
      · nlinarith only [hBu, mul_le_mul_of_nonneg_left hAl hC.le]
    have hZero : Tendsto (fun i => (b i).α + (b i).β) atTop (𝓝 0) := by
      apply tendsto_const_nhds.squeeze' (by simpa using (theta_width_tendsto hs).const_mul (2*C))
      · exact hBounds.mono fun _ h => add_nonneg h.1 h.2.1
      · filter_upwards [hComp] with i h
        obtain ⟨_, _, _, _, hAu, _, hBu⟩ := h
        linarith only [hAu, hBu]
    refine ⟨hK, hG, hZero, Or.inr ⟨⟨⟨2*C, by positivity, ?_⟩, ⟨2*C, by positivity, ?_⟩⟩,
      ⟨4*C*(L+1), mul_pos (by positivity) (by linarith [hS.1]), ?_⟩⟩⟩
    · exact hBounds.mono fun i h => by
        change |(b i).α| ≤ 2 * C * |(b i).β|
        simpa only [abs_of_nonneg h.1, abs_of_nonneg h.2.1] using h.2.2.1
    · exact hBounds.mono fun i h => by
        change |(b i).β| ≤ 2 * C * |(b i).α|
        simpa only [abs_of_nonneg h.1, abs_of_nonneg h.2.1] using h.2.2.2
    · have hLam := hS.2.eventually (gt_mem_nhds (show L < L+1 by linarith))
      filter_upwards [hLam, hK.eventually_ge_atTop 1, hComp, hBounds] with i hLam hK hComp hB
      have hKp : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
      have hϑ := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
      have hEq : (a i).W * (a i).ϑ = (a i).lam := div_mul_cancel₀ _ hϑ.ne'
      have hϑUp := mul_le_mul_of_nonneg_right hComp.2.1 hϑ.le
      rw [abs_of_nonneg (add_nonneg hB.1 hB.2.1), abs_of_nonneg (by positivity : 0 ≤ 1 / (K i : ℝ)),
        mul_one_div]
      apply (le_div_iff₀ hKp).mpr
      have hBound := mul_le_mul_of_nonneg_right
        (add_le_add hComp.2.2.2.2.1 hComp.2.2.2.2.2.2) hKp.le
      have hCC := mul_le_mul_of_nonneg_left hϑUp hC.le
      have hLL := mul_le_mul_of_nonneg_left hLam.le hC.le
      nlinarith only [hBound, hCC, hLL, hEq, congrArg (fun v : ℝ => C * v) hEq]
  · have h := hLoc.2.mul (location_width_ratio_delta hs hΔ)
    rw [mul_one] at h
    have hNear : Tendsto (fun i => (width (a i) (K i) : ℝ) / (a i).w) atTop (𝓝 1) := by
      apply h.congr'
      obtain ⟨κ, hκ, hLocComp⟩ := location_width_comparable hs (Or.inr hΔ)
      filter_upwards [hLocComp] with i hi
      have hv := (hs.1 i).1
      have hϑ := (width_parameters hv (hs.1 i).2.2.1).2.1
      have hr : 0 < ((a i).r : ℝ) := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
      have hw : 0 < (a i).w := mul_pos hr (div_pos
        ((by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)) hϑ)
      have hLocPos : 0 < (a i).locationWidth :=
        (mul_pos hκ hw).trans_le hi.1
      rw [div_mul_div_cancel₀ hLocPos.ne']
    exact (near_width_A hs hLoc.1 hc₁ hNear).1

/-- The initial transition is sublinear in the central-rank scale. Relative
block closeness already suffices for this qualitative part of §29.2. -/
theorem diffuse_starting_width_of_location {δ₀ : ℝ} (hδ : 0 < δ₀)
    (h19 : Stmt_19_1) : DiffuseStartingWidth δ₀ := by
  intro s hs _ hCase hDiff
  obtain ⟨K, hLoc, hK⟩ := exists_location_width hs hCase
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hc : (0 : ℝ) < 1/3 := by norm_num
  have hT := short_width_scale_small hs hLoc.1 hc hδ hA rank_ratios (h19 s hs hCase hDiff K hLoc)
  have hCenter := (central_scale hs hLoc.1 hA).2
  refine ⟨K, hLoc, hK, ?_⟩
  apply tendsto_const_nhds.squeeze' hT
  · exact Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards [hCenter] with i hi
    let b := Split.pure (s.params i) (K i)
    have hNon : 0 ≤ ShortWidth s δ₀ K i := Nat.cast_nonneg _
    rw [div_eq_mul_inv, ← one_div]
    apply mul_le_mul_of_nonneg_left _ hNon
    exact le_add_of_nonneg_left hi.2.1

/-- The quantitative part of §29.2 that remains after location geometry and
the initial transition estimate have been proved. -/
def DiffusePowerSaving (δ₀ : ℝ) : Prop :=
  ∀ s : Sequence, s.Base → s.Maximum → LocationCase s → s.Diffuse →
    ∀ K : ℕ → ℕ, LocationWidths s K → ∀ q : (i : ℕ) → PrecisionScore (s.params i).n,
    PrecisionBound s K q →
    (∀ᶠ i in atTop, (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99/100 : ℝ)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1/2 - ρ)

theorem reduce_W_to_power_saving
    (hG1 : Stmt_G1) (hG2 : Stmt_G2) (hG3 : Stmt_G3) (hG4 : Stmt_G4)
    (h19 : Stmt_19_1) (h20 : Stmt_20_1)
    {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hδ : 0 < δ₀)
    (hX1 : Stmt_X1 c₁ δ₀) (hX2 : Stmt_X2 δ₀)
    (hSmall : DiffusePowerSaving δ₀) : Stmt_W := by
  apply reduce_W_to_width_estimates hG1 hG2 hG3 hG4 h19 h20 hc₁ hc₁' hδ hX1 hX2
    (diffuse_starting_width_of_location hδ h19)
  intro s hs hMax hCase hDiff K hLoc q hq hWindow
  exact ⟨location_width_assumptionA hs hCase hLoc hc₁',
    hSmall s hs hMax hCase hDiff K hLoc q hq hWindow⟩

end Window
