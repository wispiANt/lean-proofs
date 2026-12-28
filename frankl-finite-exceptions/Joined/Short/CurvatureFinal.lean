module

public import Joined.Short.CurvatureLength
public import Joined.Tree.ClipDiagonal

@[expose] public section

/-! **Proposition 27.1** from 27.1(a): the case `ℓP → 0` of Summary 27.2, with every field of
`ClipEstimates` except `designation`. -/

open Filter Finset Window WindowRanks WindowTree WindowCases
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- The estimates on the clip `[-4qL, L]`, with errors `1/q`. -/
structure ClipReady (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (L : ℕ → ℕ) (F C : ℝ) (i q : ℕ)
    (η : ℝ) :
    Prop where
  moment : expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
    |(familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ)|^12) ≤ F * (S i)^12
  second : expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
    (familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ)^2) ≤ F * (S i)^2
  slope : ((4 * q * L i : ℕ) : ℝ) * (Split.pure (s.params i) (K i)).H ≤ 1 / q
  size : ((4 * q * L i : ℕ) : ℝ) * budgetTwo (Split.pure (s.params i) (K i)) (S i) ≤ 1 / q * (S i)^2
  upper : expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
      (familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ)) +
    mergerGain (familyTests (Split.pure (s.params i) (K i)) (s.family i) (4 * q * L i) (L i)) / 3 ≤
      C / q * budgetTwo (Split.pure (s.params i) (K i)) (S i)
  lower : 0 ≤ expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
      (familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ)) +
    (Split.pure (s.params i) (K i)).α * expectation
      (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
        (familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ)^2) +
      η * budgetTwo (Split.pure (s.params i) (K i)) (S i)

set_option maxHeartbeats 1000000 in
/-- All estimates hold for each fixed `q`, with constants independent of `q`. -/
theorem clip_ready (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₄ : ρ ≤ 1/4) (hsc : CurvatureScales s K (ShortWidth s δ₀ K) ρ) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε ≤ ρ/40) (hcub : CubicEstimate s K (ShortWidth s δ₀ K) ε (ρ/11)) :
    ∃ (L : ℕ → ℕ) (F C C₂ : ℝ), 0 < F ∧ 0 < C ∧ 0 < C₂ ∧ (∀ i, 1 ≤ L i) ∧
      (∀ᶠ i in atTop, ClipRange s K (ShortWidth s δ₀ K) ε (ρ/11) i (L i)) ∧
      (∀ᶠ i in atTop, (L i : ℝ) ≤ ShortWidth s δ₀ K i * (ShortWidth s δ₀ K i /
        budgetTwo (Split.pure (s.params i) (K i)) (ShortWidth s δ₀ K i))^(3*ε)) ∧
      (∀ B : ℝ, ∀ᶠ i in atTop, B * ShortWidth s δ₀ K i < L i) ∧
      (∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
        (L i : ℝ) * b.reject (s.family i) (L i) ≤ C₂ * budgetTwo b (ShortWidth s δ₀ K i)) ∧
      ∀ q : ℕ, 8000 < q → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        ClipReady s K (ShortWidth s δ₀ K) L F C i q η := by
  let S := ShortWidth s δ₀ K
  let b i := Split.pure (s.params i) (K i)
  obtain ⟨L, C₂, hC₂, hL₁, hL, hLu, hrej⟩ := exists_length hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε hερ hcub
  obtain ⟨F, hF, hstep⟩ := curvature_step hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε hcub
  obtain ⟨F₁₂, _, hF₁₂, _, hclip⟩ := curvature_clip hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε
  refine ⟨L, max F F₁₂, 171 + 644 * C₂, C₂, by positivity, by positivity, hC₂, hL₁, hL, hLu,
    (hclip 1 le_rfl L hL).2.1, hrej, fun q hq η' hη' => ?_⟩
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨hLt, _, hMH, hd, _, _, h12⟩ := hclip q (by omega) L hL
  obtain ⟨h2, _, hlow⟩ := hstep 8 q le_rfl (by omega) L hL₁ hL
  have hη : 0 < η' / (1 + 4 * C₂) := by positivity
  have hdec : Tendsto (fun i => 24 * q * S i ^ (-ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hρ).comp hcase.1).const_mul (24 * (q : ℝ))
  filter_upwards [h12, h2, hMH.eventually (gt_mem_nhds (show 0 < 1 / (q : ℝ) by positivity)),
    clip_tree_bound hc₁ hset le_rfl (by omega) hLt hMH hd, hlow _ hη, hrej, hsc, hL,
    hdec.eventually (gt_mem_nhds (show 0 < 1 / (q : ℝ) by positivity))]
    with i h12 h2 hMH htree hlow hrej ⟨hS, hH, _, _, hB, hB'⟩ hL hdec
  have hS₀ : 0 < S i := by change 1 ≤ S i at hS; linarith
  have hB₀ : 0 < budgetTwo (b i) (S i) := lt_of_lt_of_le one_pos hB
  have hδ₁ : treeDelta (b i) (s.family i) 8 q (L i) ≤ 4 * C₂ / q * budgetTwo (b i) (S i) := by
    have e : treeDelta (b i) (s.family i) 8 q (L i) =
        4 / (q : ℝ)^6 * (L i * (b i).reject (s.family i) (L i)) := by
      unfold treeDelta; push_cast; field_simp
    have h₁ : 4 / (q : ℝ)^6 ≤ 4 / q := by
      refine div_le_div_of_nonneg_left (by norm_num) hq₀ ?_
      calc (q : ℝ) = (q : ℝ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hq₁ (by norm_num)
    rw [e]
    have hr : 0 ≤ (L i : ℝ) * (b i).reject (s.family i) (L i) := by
      unfold Split.reject; positivity
    calc _ ≤ 4 / (q : ℝ) * (C₂ * budgetTwo (b i) (S i)) := by gcongr
      _ = _ := by ring
  refine ⟨h12.trans ?_, h2.trans ?_, hMH.le, ?_, htree.trans ?_, hlow.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push_cast
    calc 4 * (q : ℝ) * L i * budgetTwo (b i) (S i) ≤
          4 * q * S i ^ (1 + ρ/11) * (6 * S i ^ (1 - 2 * ρ)) := by
            gcongr
            exact hL.2
      _ = 24 * q * (S i ^ (1 + ρ/11) * S i ^ (1 - 2 * ρ)) := by ring
      _ ≤ 24 * q * (S i ^ (-ρ) * (S i)^2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_add hS₀, ← Real.rpow_natCast (S i) 2, ← Real.rpow_add hS₀]
          exact Real.rpow_le_rpow_of_exponent_le hS (by push_cast; linarith)
      _ = 24 * q * S i ^ (-ρ) * (S i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdec.le (by positivity)
  · have h₁ : ((8 : ℕ) + 163 : ℝ) / q ≤ 171 / q * budgetTwo (b i) (S i) := by
      have : (0 : ℝ) ≤ 171 / q := by positivity
      have := le_mul_of_one_le_right this hB
      refine le_trans (le_of_eq ?_) this
      norm_num
    have h₂ := mul_le_mul_of_nonneg_left hδ₁ (show (0 : ℝ) ≤ 161 by norm_num)
    have e : (171 + 644 * C₂) / q * budgetTwo (b i) (S i) =
      171 / q * budgetTwo (b i) (S i) + 161 * (4 * C₂ / q * budgetTwo (b i) (S i)) := by ring
    change _ ≤ (171 + 644 * C₂) / q * budgetTwo (b i) (S i)
    rw [e]; exact add_le_add h₁ h₂
  · refine add_le_add le_rfl ?_
    have h₁ : 4 * C₂ / q * budgetTwo (b i) (S i) ≤ 4 * C₂ * budgetTwo (b i) (S i) :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hq₁) hB₀.le
    calc _ ≤ η' / (1 + 4 * C₂) * ((1 + 4 * C₂) * budgetTwo (b i) (S i)) := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          change budgetTwo (b i) (S i) + treeDelta (b i) (s.family i) 8 q (L i) ≤ _
          linarith
      _ = _ := by field_simp; rfl

set_option maxHeartbeats 1000000 in
/-- **Proposition 27.1**, from the estimate (a) of the cubic budget. -/
theorem curvature_case_of_cubic (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hcub : ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ → CurvatureCase δ₀ s K →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → CurvatureScales s K (ShortWidth s δ₀ K) ρ →
        CubicEstimate s K (ShortWidth s δ₀ K) (ρ/40) (ρ/11)) :
    CoreEstimates c₁ δ₀ (CurvatureCase δ₀) := by
  intro s K hset hcase
  obtain ⟨ρ, hρ, hρ₄, hsc⟩ := curvature_scales hδ.1 hset hcase
  let S := ShortWidth s δ₀ K
  let b i := Split.pure (s.params i) (K i)
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  have hS (i : ℕ) : 1 ≤ S i := shortWidth_pos s hδ.1.le K i
  obtain ⟨L, F, C, C₂, hF, hC, hC₂, hL₁, _, _, hwide, hrej, hready⟩ :=
    clip_ready hc₁ hδ h22 hset hcase hρ hρ₄ hsc (ε := ρ/40) (by positivity) le_rfl
      (hcub s K hset hcase ρ hρ hρ₄ hsc)
  obtain ⟨q, hq, hqe, hqr⟩ := slow_even_group_choice (fun i q => ClipReady s K S L F C i q (1 / q))
    id 4001 tendsto_id (fun b => hready _ (by omega) _ (by positivity))
  have hq₀ (i : ℕ) : (1 : ℝ) ≤ q i := by
    have := (hqe i).2
    exact_mod_cast (show 1 ≤ q i by omega)
  have hqi : Tendsto (fun i => 1 / (q i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq)
  let M i := 4 * q i * L i
  have hLM (i : ℕ) : L i ≤ M i :=
    Nat.le_mul_of_pos_left _ (by have := (hqe i).2; omega)
  have hM (i : ℕ) : 1 ≤ M i := (hL₁ i).trans (hLM i)
  have hr : ∀ᶠ i in atTop, ClipReady s K S L F C i (q i) (1 / q i) := hqr.mono fun i h => h.1
  have hMH : Tendsto (fun i => (M i : ℝ) * (b i).H) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ (hr.mono fun i h => h.slope) hqi
    filter_upwards [hsc] with i h
    exact mul_nonneg (Nat.cast_nonneg _) h.2.1.le
  have hMP : LittleO (fun i => (M i : ℝ)) fun i => (b i).P :=
    scale_of_slope hs hP hA (fun i => by exact_mod_cast hM i) hMH
  obtain ⟨μ, d, hproj, hμ⟩ := exists_projection (L := L) hs hc₁ hP hA hM
    (Eventually.of_forall hLM) hMP hMH
  have hcurv : Tendsto (fun i => (M i : ℝ)^2 / K i) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun i => ((M i : ℝ) * (b i).H)^2) atTop (𝓝 0) := by
      simpa using hMH.pow 2
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h₀
    filter_upwards [(central_scale hs hP hA).2, hA.1.eventually_ge_atTop 1] with i hsc hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hP₀ : 0 < (b i).P := hsc.2.2.1
    have hP₂ : (b i).P^2 = K i := Real.sq_sqrt hK₀.le
    have h₁ : 1 / (b i).P ≤ (b i).H := le_add_of_nonneg_left hsc.2.1
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow, div_eq_mul_one_div, ← hP₂]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h₂) (sq_nonneg _)
    rw [div_pow, one_pow]
  let B i := budgetTwo (b i) (S i)
  let G i := (cutoffSequence s K M L μ d).gain i
  -- the three basic inequalities
  have hbasic : ∀ᶠ i in atTop, 1 ≤ B i ∧ 0 ≤ (b i).α * (S i)^2 ∧ (b i).α * (S i)^2 + 1 = B i ∧
      μ i + G i / 3 ≤ C / q i * B i ∧ 0 ≤ μ i + F * ((b i).α * (S i)^2) + 1 / q i * B i ∧
      0 ≤ G i ∧ C / q i ≤ C ∧ 1 / (q i : ℝ) ≤ 1 := by
    filter_upwards [hr, hμ, hsc, pure_width_rates_pos hs hP] with i h hm hs' hα
    have hα₀ : 0 ≤ (b i).α := hα.1.le
    have h₂ := mul_le_mul_of_nonneg_left h.second hα₀
    have h₃ := h.lower
    refine ⟨hs'.2.2.2.2.1, by positivity, add_comm _ _, ?_, ?_, gain_nonneg _ _ _ _,
      div_le_self hC.le (hq₀ i), div_le_self zero_le_one (hq₀ i)⟩
    · rw [hm]; exact h.upper
    · rw [hm]
      calc (0 : ℝ) ≤ _ := h₃
        _ ≤ _ := by
          refine add_le_add (add_le_add le_rfl (h₂.trans (le_of_eq ?_))) le_rfl
          ring
  have hBS (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, B i ≤ ε * S i := by
    filter_upwards [(effective_width_top hρ hcase.1 hsc).eventually_ge_atTop (1/ε), hbasic]
      with i h hb
    rw [div_le_div_iff₀ hε (by exact lt_of_lt_of_le one_pos hb.1)] at h
    change 1 * B i ≤ S i * ε at h
    linarith
  refine ⟨M, L, q, μ, d, ⟨hM, Eventually.of_forall hLM, hwide, hMP, hMH, hproj,
    ⟨F, hF, hr.mono fun i h => h.moment⟩, hcurv, ?_, ?_, ?_, ?_⟩, hq, ?_, ⟨C₂, hC₂, hrej⟩⟩
  · -- error
    intro ε hε
    filter_upwards [hbasic, hr, hcurv.eventually (gt_mem_nhds one_pos),
      hqi.eventually (gt_mem_nhds (show 0 < ε / (3 * (C + F + 1) + 1) by positivity))]
      with i ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ h h₉ h₁₀
    have hB₀ : 0 ≤ B i := by linarith
    have a₁ := mul_le_mul_of_nonneg_right h₇ hB₀
    have a₂ := mul_le_mul_of_nonneg_right h₈ hB₀
    have a₃ : F * ((b i).α * (S i)^2) ≤ F * B i := mul_le_mul_of_nonneg_left (by linarith) hF.le
    have hG : G i + (M i : ℝ)^2 / K i ≤ (3 * (C + F + 1) + 1) * B i := by linarith
    have hsz : (M i : ℝ) * B i ≤ 1 / q i * (S i)^2 := h.size
    calc (M i : ℝ) * (G i + (M i : ℝ)^2 / K i) ≤ M i * ((3 * (C + F + 1) + 1) * B i) :=
          mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)
      _ = (3 * (C + F + 1) + 1) * (M i * B i) := by ring
      _ ≤ (3 * (C + F + 1) + 1) * (ε / (3 * (C + F + 1) + 1) * (S i)^2) := by
          refine mul_le_mul_of_nonneg_left (hsz.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right h₁₀.le (sq_nonneg _)
      _ = _ := by field_simp; rfl
  · -- gain_small
    intro ε hε
    refine ⟨min 1 (ε / (6 * F)), by positivity, ?_⟩
    filter_upwards [hbasic, hqi.eventually (gt_mem_nhds (show 0 < ε / (12 * (C + 1)) by positivity))]
      with i ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ h₉ h
    change (b i).α * (S i)^2 ≤ _ at h
    have a₁ := h.trans (min_le_left _ _)
    have a₂ := mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) (show 0 ≤ 3 * F by positivity)
    have e₂ : 3 * F * (ε / (6 * F)) = ε / 2 := by field_simp; ring
    have a₃ : (C + 1) * (1 / (q i : ℝ)) * B i ≤ (C + 1) * (ε / (12 * (C + 1))) * 2 := by
      have : (0 : ℝ) ≤ 1 / q i := by positivity
      gcongr
      linarith
    have e₃ : (C + 1) * (ε / (12 * (C + 1))) * 2 = ε / 6 := by field_simp; ring
    have e₄ : (C + 1) * (1 / (q i : ℝ)) * B i = C / q i * B i + 1 / q i * B i := by ring
    change G i ≤ ε
    linarith
  · -- mean
    intro ε hε
    filter_upwards [hbasic, hBS (ε / (C + F + 1)) (by positivity)]
      with i ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ h₉
    have hB₀ : 0 ≤ B i := by linarith
    have a₁ := mul_le_mul_of_nonneg_right h₇ hB₀
    have a₂ := mul_le_mul_of_nonneg_right h₈ hB₀
    have a₃ : F * ((b i).α * (S i)^2) ≤ F * B i := mul_le_mul_of_nonneg_left (by linarith) hF.le
    have a₄ := mul_le_mul_of_nonneg_left h₉ (show 0 ≤ C + F + 1 by positivity)
    have e : (C + F + 1) * (ε / (C + F + 1) * S i) = ε * S i := by field_simp
    rw [e] at a₄
    have a₅ : 0 ≤ C * B i := by positivity
    have a₆ : 0 ≤ F * B i := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- mean_lower
    intro ε hε
    filter_upwards [hr, hμ, hbasic, hqi.eventually (gt_mem_nhds hε)] with i h hm hb h₁
    intro v
    rw [hm]
    have := mul_le_mul_of_nonneg_right h₁.le (show 0 ≤ B i by linarith [hb.1])
    exact h.lower.trans (add_le_add le_rfl this)
  · exact Eventually.of_forall fun i => ⟨(hqe i).1, rfl⟩

end WindowShort
