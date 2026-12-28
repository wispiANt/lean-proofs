module

public import Joined.Cases.Common
public import Joined.Cases.TreeMean
public import Joined.Tree.ClipDiagonal

@[expose] public section

/-! Case (a) of Summary 27.2: `ℓP ≥ c` and `s → ∞`. -/

open Filter Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators Topology

namespace WindowCases

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- With `ℓP ≥ c` the budget `1 + H s²` is comparable to `1 + α s²`. -/
theorem budgetOne_le {S : ℕ → ℝ} (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ i in atTop,
      c ≤ (Split.pure (s.params i) (K i)).ell * (Split.pure (s.params i) (K i)).P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, budgetOne (Split.pure (s.params i) (K i)) (S i) ≤
      C * budgetTwo (Split.pure (s.params i) (K i)) (S i) := by
  obtain ⟨C, hC, hb⟩ := slope_balance hs hc₁ hP hA hS hSH
  refine ⟨1 + (1 + 1 / c) * (2 * C), by positivity, ?_⟩
  filter_upwards [h, hb 1 one_pos, (central_scale hs hP hA).2, pure_width_rates_pos hs hP,
    (log_odds_rate hs hP hA).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with i h hb hsc hr hl
  let b := Split.pure (s.params i) (K i)
  have hP₀ : 0 < b.P := hsc.2.2.1
  have hα : 0 < b.α := hr.1
  have hβ : 0 < b.β := hr.2
  change c ≤ b.ell * b.P at h
  change b.ell / (b.α + b.β) < 2 at hl
  rw [div_lt_iff₀ (by positivity)] at hl
  have hb₁ : (b.α + b.β) * (S i)^2 ≤ C * budgetTwo b (S i) := hb.1
  have h₁ : 1 / b.P ≤ 1 / c * b.ell := by
    rw [div_le_iff₀ hP₀, mul_assoc, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, one_mul]
    exact h
  have h₂ : b.H ≤ (1 + 1 / c) * (2 * (b.α + b.β)) := by
    have : b.H = b.ell + 1 / b.P := rfl
    have h₃ : (1 + 1 / c) * b.ell ≤ (1 + 1 / c) * (2 * (b.α + b.β)) :=
      mul_le_mul_of_nonneg_left hl.le (by positivity)
    rw [this]; linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (S i))
  have h₄ := mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ (1 + 1 / c) * 2 by positivity)
  have h₅ : 1 ≤ budgetTwo b (S i) := by
    have : 0 ≤ b.α * (S i)^2 := by positivity
    unfold budgetTwo; linarith
  change 1 + b.H * (S i)^2 ≤ _ * budgetTwo b (S i)
  linarith

/-- `1 + α s² ≤ 2 (1 + H s²)`. -/
theorem budgetTwo_le {S : ℕ → ℝ} (hs : s.Base) (hP : PureWidths s K) (hA : AssumptionA s K c₁) :
    ∀ᶠ i in atTop, 1 ≤ budgetTwo (Split.pure (s.params i) (K i)) (S i) ∧
      budgetTwo (Split.pure (s.params i) (K i)) (S i) ≤
        2 * budgetOne (Split.pure (s.params i) (K i)) (S i) := by
  filter_upwards [(central_scale hs hP hA).2, pure_width_rates_pos hs hP,
    (log_odds_rate hs hP hA).eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))]
    with i hsc hr hl
  let b := Split.pure (s.params i) (K i)
  have hP₀ : 0 < b.P := hsc.2.2.1
  have hα : 0 < b.α := hr.1
  have hβ : 0 < b.β := hr.2
  change 1/2 < b.ell / (b.α + b.β) at hl
  rw [lt_div_iff₀ (by positivity)] at hl
  have h₁ : b.α ≤ 2 * b.H := by
    have : b.H = b.ell + 1 / b.P := rfl
    have : 0 < 1 / b.P := by positivity
    linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (S i))
  have h₃ : 0 ≤ b.α * (S i)^2 := by positivity
  constructor
  · change 1 ≤ 1 + b.α * (S i)^2; linarith
  · change 1 + b.α * (S i)^2 ≤ 2 * (1 + b.H * (S i)^2); linarith

set_option maxHeartbeats 1000000 in
/-- **Case (a)**, together with any property `R` that holds eventually for each fixed large even
`q`: the slowly growing `q` is chosen after `R`. -/
theorem large_slope_case_with (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : SlopeCase δ₀ s K) (R : ℕ → ℕ → Prop) (qR : ℕ)
    (hR : ∀ q, qR ≤ q → Even q → ∀ᶠ i in atTop, R i q) :
    ∃ (M L q : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipCore s K (ShortWidth s δ₀ K) M L μ c ∧ ClipShape s K (ShortWidth s δ₀ K) M L q ∧
      ∀ᶠ i in atTop, R i (q i) ∧ L i = clipLength s K δ₀ i := by
  obtain ⟨hw, c, hc, hell⟩ := hcase
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  let S := ShortWidth s δ₀ K
  let v i := Split.pure (s.params i) (K i)
  have hS (i : ℕ) : 1 ≤ S i := shortWidth_pos s hδ.1.le K i
  have hSH := width_slope hc₁ hδ hset
  let B i := budgetOne (v i) (S i)
  let B₂ i := budgetTwo (v i) (S i)
  obtain ⟨C₃, hC₃, hB₁₂⟩ := budgetOne_le hs hc₁ hP hA hS hSH hc hell
  have hB₂₁ := budgetTwo_le (S := S) hs hP hA
  obtain ⟨C, hC, htree⟩ := growing_tree_mean hc₁ hδ h22 hset hw
  let mean (i M L : ℕ) := expectation (univ : Finset (ChainOrders (v i)))
    (fun o => (familyCutoff (v i) (s.family i) M L o : ℝ))
  let gain (i M L : ℕ) := mergerGain (familyTests (v i) (s.family i) M L)
  obtain ⟨q, hq, hqe, hqr⟩ := slow_even_group_choice
    (fun i q => R i q ∧ mean i (4*q*clipLength s K δ₀ i) (clipLength s K δ₀ i) +
      gain i (4*q*clipLength s K δ₀ i) (clipLength s K δ₀ i) / 3 ≤ C / q * B i)
    (clipGroups s K δ₀) (max 4001 qR) (clipGroups_top hc₁ hδ hset hw)
    (fun b => (hR _ (by have := le_max_right 4001 qR; omega) ⟨max 4001 qR + b, by ring⟩).and
      (htree _ (by have := le_max_left 4001 qR; omega)))
  let L i := max 1 (clipLength s K δ₀ i)
  let M i := 4 * q i * L i
  have hq₀ (i : ℕ) : 8002 ≤ q i := by
    have := (hqe i).2; have := le_max_left 4001 qR; omega
  have hM (i : ℕ) : 1 ≤ M i := by
    have h₁ : 1 ≤ L i := le_max_left _ _
    have := hq₀ i
    exact Nat.one_le_iff_ne_zero.mpr (by dsimp only [M]; positivity)
  have hLe : ∀ᶠ i in atTop, L i = clipLength s K δ₀ i := by
    obtain ⟨_, _, _, _, _, ⟨_, hgeo⟩, _⟩ := growing_clip_of c₁ hc₁ δ₀ hδ h22 s K hset hw q
      (clipLength s K δ₀) (hqr.mono fun i h => ⟨by have := hq₀ i; omega, h.2⟩)
      (Eventually.of_forall fun _ => rfl)
    exact hgeo.mono fun i h => max_eq_right h.1
  obtain ⟨hAt, hslope, hcube, hup, ⟨C₄, hC₄, hrej⟩, ⟨_, hgeo⟩, hwide, hMS, F₁₂, hF₁₂, h12⟩ :=
    growing_clip_of c₁ hc₁ δ₀ hδ h22 s K hset hw q L
      (hqr.mono fun i h => ⟨by have := hq₀ i; omega, h.2⟩) hLe
  have hLM : ∀ᶠ i in atTop, L i ≤ M i := hgeo.mono fun i h => h.2.1
  have hMH : Tendsto (fun i => (M i : ℝ) * (v i).H) atTop (𝓝 0) :=
    hslope.congr fun i => mul_comm _ _
  have hMP : LittleO (fun i => (M i : ℝ)) fun i => (v i).P :=
    scale_of_slope hs hP hA (fun i => by exact_mod_cast hM i) hMH
  obtain ⟨μ, d, hproj, hμ⟩ := exists_projection (L := L) hs hc₁ hP hA hM hLM hMP hMH
  have htw : ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
      expectation (univ : Finset (ChainOrders (v i))) (fun o =>
        |(familyCutoff (v i) (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F * (S i)^12 :=
    ⟨F₁₂, hF₁₂, h12⟩
  have h4 : FourthMoment s K S M L := fourth_of_twelfth' hS htw
  have hB₁ : ∀ᶠ i in atTop, 1 ≤ B i := (slope_pos hc₁ hset).mono fun i hi => by
    change 1 ≤ 1 + (v i).H * _
    have : 0 ≤ (v i).H * (S i)^2 := mul_nonneg hi.le (sq_nonneg _)
    linarith
  have hBS (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, B i ≤ ε * S i := by
    filter_upwards [tendsto_atTop.mp hAt (1/ε), hB₁] with i h hb
    change 1/ε ≤ S i / B i at h
    rw [div_le_div_iff₀ hε (by linarith)] at h
    linarith
  have hcub (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, (M i : ℝ)^3 / K i ≤ ε * B i := by
    filter_upwards [hcube.eventually (gt_mem_nhds hε), hB₁] with i h hb
    change (M i : ℝ)^3 / K i / B i < ε at h
    exact ((div_lt_iff₀ (by linarith)).mp h).le
  have hlow := mean_lower_direct hs hc₁ hP hA hS hSH hM hLM hMH h4 (fun ε hε => by
      filter_upwards [hup.eventually (gt_mem_nhds (show 0 < ε / C₃ by positivity)), hB₁, hB₁₂,
        (central_scale hs hP hA).2] with i h hb hb' hsc
      have hW : 0 < (v i).W 0 := hsc.2.2.2.1
      change (v i).upper (s.family i) (L i) / ((v i).W 0 * B i) < ε / C₃ at h
      rw [div_lt_iff₀ (by positivity)] at h
      have h₂ : ε / C₃ * ((v i).W 0 * B i) ≤ ε / C₃ * ((v i).W 0 * (C₃ * B₂ i)) := by
        gcongr
      have e : ε / C₃ * ((v i).W 0 * (C₃ * B₂ i)) = ε * (B₂ i * (v i).W 0) := by field_simp
      rw [e] at h₂
      exact h.le.trans h₂) (fun ε hε => by
      filter_upwards [hcub (ε / C₃) (by positivity), hB₁₂, hwide 1, hLM] with i h hb hl hlm
      have h₁ : S i ≤ M i := by
        have : (L i : ℝ) ≤ M i := by exact_mod_cast hlm
        rw [one_mul] at hl; exact hl.le.trans this
      have h₂ : (S i)^3 / K i ≤ (M i : ℝ)^3 / K i := by
        have : 0 ≤ S i := by linarith [hS i]
        gcongr
      have h₃ : ε / C₃ * B i ≤ ε / C₃ * (C₃ * B₂ i) := by gcongr
      have e : ε / C₃ * (C₃ * B₂ i) = ε * B₂ i := by field_simp
      rw [e] at h₃
      exact h₂.trans (h.trans h₃)) hμ
  obtain ⟨F, hF, hmom⟩ := lower_moments h4 hS
  let G i := (cutoffSequence s K M L μ d).gain i
  have hG₀ : ∀ᶠ i in atTop, 0 ≤ G i := by
    refine Eventually.of_forall fun i => gain_nonneg _ _ _ _
  have hup' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, μ i + G i / 3 ≤ ε * B i := by
    filter_upwards [hqr, hLe, hμ, hB₁, hq.eventually_ge_atTop ⌈C / ε⌉₊] with i h hl hm hb hq'
    have h₁ : μ i + G i / 3 ≤ C / q i * B i := by
      rw [hm]
      change mean i (4*q i*L i) (L i) + gain i (4*q i*L i) (L i) / 3 ≤ _
      rw [hl]; exact h.1.2
    have hq₁ : (0 : ℝ) < q i := by
      have := hq₀ i
      exact_mod_cast (show 0 < q i by omega)
    have h₂ : C / q i ≤ ε := by
      rw [div_le_iff₀ hq₁]
      have : C / ε ≤ q i := (Nat.le_ceil _).trans (by exact_mod_cast hq')
      rw [div_le_iff₀ hε] at this
      linarith
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by linarith))
  have hsq : ∀ᶠ i in atTop, (v i).α * expectation (univ : Finset (ChainOrders (v i))) (fun o =>
      (familyCutoff (v i) (s.family i) (M i) (L i) o : ℝ)^2) ≤ F * ((v i).α * (S i)^2) := by
    filter_upwards [hmom, pure_width_rates_pos hs hP] with i h hr
    have h₂ := h 2 (by norm_num)
    simp only [sq_abs] at h₂
    calc _ ≤ (v i).α * (F * (S i)^2) := mul_le_mul_of_nonneg_left h₂ hr.1.le
      _ = _ := by ring
  have hgain (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      G i ≤ 3 * F * ((v i).α * (S i)^2) + ε * B₂ i := by
    filter_upwards [hup' (ε / (6 * C₃)) (by positivity), hlow (ε / 6) (by positivity), hsq, hB₁₂]
      with i h₁ h₂ h₃ h₄
    have h₅ : ε / (6 * C₃) * B i ≤ ε / (6 * C₃) * (C₃ * B₂ i) := by gcongr
    have e : ε / (6 * C₃) * (C₃ * B₂ i) = ε / 6 * B₂ i := by field_simp
    rw [e] at h₅
    have h₂' : 0 ≤ μ i + (v i).α * expectation (univ : Finset (ChainOrders (v i))) (fun o =>
      (familyCutoff (v i) (s.family i) (M i) (L i) o : ℝ)^2) + ε / 6 * B₂ i := h₂
    linarith
  have hαS : ∀ᶠ i in atTop, 0 ≤ (v i).α * (S i)^2 := (pure_width_rates_pos hs hP).mono
    fun i h => mul_nonneg h.1.le (sq_nonneg _)
  refine ⟨M, L, q, μ, d, ⟨hM, hLM, hwide, hMP, hMH, hproj, htw, ?_, ?_, ?_, ?_, hlow⟩, ⟨hq, ?_, ?_⟩,
    (hqr.and hLe).mono fun i h => ⟨h.1.1.1, h.2⟩⟩
  · -- curvature
    have h₀ : Tendsto (fun i => ((M i : ℝ) * (v i).H)^2) atTop (𝓝 0) := by
      simpa using hMH.pow 2
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h₀
    filter_upwards [(central_scale hs hP hA).2, hA.1.eventually_ge_atTop 1] with i hsc hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hP₀ : 0 < (v i).P := hsc.2.2.1
    have hP₂ : (v i).P^2 = K i := Real.sq_sqrt hK₀.le
    have h₁ : 1 / (v i).P ≤ (v i).H := le_add_of_nonneg_left hsc.2.1
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow, div_eq_mul_one_div, ← hP₂]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h₂) (sq_nonneg _)
    rw [div_pow, one_pow]
  · -- error
    intro ε hε
    have hD : 0 < 3 * F + 1 := by positivity
    filter_upwards [hgain 1 one_pos, hB₂₁, hαS, hB₁, hcub (ε/2) (by positivity), hBS 1 one_pos,
      hMS.eventually (gt_mem_nhds (show 0 < ε / (4 * (3 * F + 1)) by positivity))]
      with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hS₀ : 0 < S i := by linarith [hS i]
    change B i * M i / (S i)^2 < ε / (4 * (3 * F + 1)) at h₇
    rw [div_lt_iff₀ (by positivity)] at h₇
    have hα₂ : (v i).α * (S i)^2 ≤ B₂ i := by change _ ≤ 1 + _; linarith
    have hG : G i ≤ (3 * F + 1) * B₂ i := by
      have := mul_le_mul_of_nonneg_left hα₂ (show 0 ≤ 3 * F by positivity)
      linarith
    have hG' : (M i : ℝ) * G i ≤ (3 * F + 1) * 2 * (B i * M i) := by
      calc (M i : ℝ) * G i ≤ M i * ((3 * F + 1) * (2 * B i)) := by
            refine mul_le_mul_of_nonneg_left (hG.trans ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left h₂.2 hD.le
        _ = _ := by ring
    have hG'' : (3 * F + 1) * 2 * (B i * M i) ≤ ε / 2 * (S i)^2 := by
      have := mul_le_mul_of_nonneg_left h₇.le (show 0 ≤ (3 * F + 1) * 2 by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    have h₈ : B i ≤ (S i)^2 := by nlinarith [hS i]
    have h₉ : ε / 2 * B i ≤ ε / 2 * (S i)^2 := by gcongr
    change (M i : ℝ) * (G i + (M i : ℝ)^2 / K i) ≤ _
    have e : (M i : ℝ) * (G i + (M i : ℝ)^2 / K i) = M i * G i + (M i : ℝ)^3 / K i := by ring
    rw [e]; linarith
  · -- gain_small
    intro ε hε
    refine ⟨min 1 (ε / (6 * F)), by positivity, ?_⟩
    filter_upwards [hgain (ε / 4) (by positivity), hαS] with i h₁ h₂ h₃
    change (v i).α * (S i)^2 ≤ _ at h₃
    have h₄ := h₃.trans (min_le_left _ _)
    have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (min_le_right _ _))
      (show 0 ≤ 3 * F by positivity)
    have e : 3 * F * (ε / (6 * F)) = ε / 2 := by field_simp; ring
    rw [e] at h₅
    have h₆ : ε / 4 * B₂ i ≤ ε / 4 * 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      change 1 + (v i).α * (S i)^2 ≤ 2; linarith
    change G i ≤ ε
    linarith
  · -- mean
    intro ε hε
    filter_upwards [hup' 1 one_pos, hlow 1 one_pos, hsq, hB₂₁, hG₀, hαS, hB₁,
      hBS (ε / (2 * (F + 1))) (by positivity)] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have h₂' : 0 ≤ μ i + (v i).α * expectation (univ : Finset (ChainOrders (v i))) (fun o =>
      (familyCutoff (v i) (s.family i) (M i) (L i) o : ℝ)^2) + 1 * B₂ i := h₂
    have hα₂ : (v i).α * (S i)^2 ≤ B₂ i := by change _ ≤ 1 + _; linarith
    have h₉ := mul_le_mul_of_nonneg_left hα₂ hF.le
    have h₁₀ := mul_le_mul_of_nonneg_left h₄.2 (show 0 ≤ F + 1 by positivity)
    have h₁₁ := mul_le_mul_of_nonneg_left h₈ (show 0 ≤ 2 * (F + 1) by positivity)
    have e : 2 * (F + 1) * (ε / (2 * (F + 1)) * S i) = ε * S i := by field_simp
    rw [e] at h₁₁
    change (F + 1) * B₂ i ≤ (F + 1) * (2 * B i) at h₁₀
    refine abs_le.mpr ⟨by linarith, ?_⟩
    have : B i ≤ 2 * (F + 1) * B i := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  · exact hqr.mono fun i _ => ⟨(hqe i).1, rfl⟩
  · refine ⟨C₄ * C₃, by positivity, ?_⟩
    filter_upwards [hrej, hB₁₂] with i h h'
    calc _ ≤ C₄ * B i := h
      _ ≤ C₄ * (C₃ * B₂ i) := by gcongr
      _ = _ := by ring

theorem large_slope_case (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀) :
    CoreEstimates c₁ δ₀ (SlopeCase δ₀) := by
  intro s K hset hcase
  obtain ⟨M, L, q, μ, c, h₁, h₂, _⟩ := large_slope_case_with hc₁ hδ h22 hset hcase
    (fun _ _ => True) 0 fun _ _ _ => Eventually.of_forall fun _ => trivial
  exact ⟨M, L, q, μ, c, h₁, h₂⟩

end WindowCases
