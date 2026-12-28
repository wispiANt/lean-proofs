module

public import Joined.Cases.BoundedCase
public import Joined.Cases.LargeSlope
public import Joined.Cases.SmallThreshold
public import Joined.Full.Cases
public import Joined.Short.CaseSplit
public import Joined.Short.CubicProof
public import Joined.Short.CurvatureFinal

@[expose] public section

open Finset Filter Window WindowRanks WindowCases
open scoped Topology BigOperators

namespace WindowShort

/-- **Proposition 27.1**: the clip in the case `ℓP → 0`. -/
theorem curvature_case {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1)
    (h22 : Stmt_22_4 c₁ δ₀) : CoreEstimates c₁ δ₀ (CurvatureCase δ₀) :=
  curvature_case_of_cubic hc₁ hδ h22 fun _ _ hset hcase _ hρ hρ₄ hsc =>
    cubic_estimate hc₁ hδ h22 hset hcase hρ hρ₄ hsc (by positivity)

/-- **Proposition 27.1** as printed: for `s ≤ K^(1/2 - ρ)`, `s → ∞`, `ℓP → 0` and
`0 < ε < ρ/100` there is one length `L` between `s 𝖠₂^ε` and `s 𝖠₂^(3ε)`, `𝖠₂ = s / 𝖡₂`, with
`L d_L = O(𝖡₂)`, and for every fixed `q` the clip `M = 4 q L` has the moment, the upper bound
with error `C 𝖡₂ / q` and the lower bound with error `o(𝖡₂)`. -/
theorem proposition_27_1 (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let b i := Split.pure (s.params i) (K i)
      let S := ShortWidth s δ₀ K
      let B i := budgetTwo (b i) (S i)
      Tendsto (fun i => (b i).ell * (b i).P) atTop (𝓝 0) → Tendsto S atTop atTop →
      ∀ ρ : ℝ, 0 < ρ → (∀ᶠ i in atTop, S i ≤ (K i : ℝ) ^ (1 / (1 + 1) - ρ)) →
      ∀ ε : ℝ, 0 < ε → ε < ρ / 100 →
      ∃ (L : ℕ → ℕ) (F C : ℝ), 0 < F ∧ 0 < C ∧
        (∀ᶠ i in atTop, S i * (S i / B i) ^ ε ≤ L i ∧ (L i : ℝ) ≤ S i * (S i / B i) ^ (3 * ε) ∧
          (L i : ℝ) * (b i).reject (s.family i) (L i) ≤ C * B i) ∧
        ∀ q : ℕ, 8000 < q → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          let M := 4 * q * L i
          let T (o : ChainOrders (b i)) : ℝ := (familyCutoff (b i) (s.family i) M (L i) o : ℝ)
          let E (f : ChainOrders (b i) → ℝ) := expectation (univ : Finset (ChainOrders (b i))) f
          E (fun o => |T o| ^ 12) ≤ F * (S i) ^ 12 ∧
          E T + mergerGain (familyTests (b i) (s.family i) M (L i)) / 3 ≤ C / q * B i ∧
          0 ≤ E T + (b i).α * E (fun o => (T o) ^ 2) + η * B i := by
  obtain ⟨δ₁, hδ₁, h⟩ := rank_polynomial_tail_below c₁ hc₁
  refine ⟨δ₁, hδ₁, fun δ₀ h₀ h₁ s K hset => ?_⟩
  intro b S B hl hS ρ hρ hsh ε hε hερ
  have hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀, h₁.trans_lt hδ₁.2⟩
  have hsh' : ∀ᶠ i in atTop, S i ≤ (K i : ℝ) ^ (1 / 2 - ρ) := by
    simpa only [one_add_one_eq_two] using hsh
  have hcase : CurvatureCase δ₀ s K := ⟨hS, hl, ρ, hρ, hsh'⟩
  have hK := hset.2.2.2.2.1.1
  have hρ₂ : ρ < 1/2 := by
    by_contra hcon
    obtain ⟨i, h₂, h₃, h₄⟩ := (hsh'.and ((hS.eventually_ge_atTop 2).and
      (hK.eventually_ge_atTop 1))).exists
    have : (K i : ℝ) ^ (1/2 - ρ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h₄) (by linarith)
    linarith
  obtain ⟨hρ₀, hsc⟩ := curvature_scales_of h₀ hset hl hρ hsh'
  have hcub := cubic_estimate hc₁ hδ (h δ₀ h₀ h₁) hset hcase hρ₀ (min_le_right _ _) hsc hε
  have hε' : ε ≤ min ρ (1/4) / 40 := by
    rw [le_div_iff₀ (by norm_num)]
    exact le_min (by linarith) (by linarith)
  obtain ⟨L, F, C, C₂, hF, hC, hC₂, _, hL, hLu, _, hrej, hready⟩ :=
    clip_ready hc₁ hδ (h δ₀ h₀ h₁) hset hcase hρ₀ (min_le_right _ _) hsc hε hε' hcub
  refine ⟨L, F, C + C₂, hF, by positivity, ?_, fun q hq η hη => ?_⟩
  · filter_upwards [hL, hLu, hrej, hsc] with i h₁ h₂ h₃ h₄
    have hB : 0 ≤ B i := by
      have : 1 ≤ B i := h₄.2.2.2.2.1
      linarith
    refine ⟨h₁.1, h₂, h₃.trans ?_⟩
    change C₂ * B i ≤ (C + C₂) * B i
    exact mul_le_mul_of_nonneg_right (by linarith) hB
  · filter_upwards [hready q hq η hη, hsc] with i h h₄
    have hB : 0 ≤ B i := by
      have : 1 ≤ B i := h₄.2.2.2.2.1
      linarith
    refine ⟨h.moment, h.upper.trans ?_, h.lower⟩
    change C / q * B i ≤ (C + C₂) / q * B i
    gcongr
    linarith

/-- All estimates of §§26 and 27 on one clip, with its rejection bound. -/
theorem full_clip {c₁ δ₀ : ℝ} {Case : Sequence → (ℕ → ℕ) → Prop} (hc₁ : 0 < c₁) (hδ₀ : 0 < δ₀)
    (h : CoreEstimates c₁ δ₀ Case) {s : Sequence} {K : ℕ → ℕ} (hT : TailSetting s K c₁ δ₀)
    (hcase : Case s K) : ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipEstimates s K (ShortWidth s δ₀ K) M L μ c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        (L i : ℝ) * (Split.pure (s.params i) (K i)).reject (s.family i) (L i) ≤
          C * budgetTwo (Split.pure (s.params i) (K i)) (ShortWidth s δ₀ K i) := by
  obtain ⟨M, L, q, μ, c, hC, hq⟩ := h s K hT hcase
  obtain ⟨hs, -, hP, hClose, hA, -⟩ := hT
  have hSH := short_width_scale_small hs hP hc₁ hδ₀ hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := shortWidth_pos s hδ₀.le K i
  exact ⟨M, L, μ, c, WindowFull.clip_estimates hc₁ hs hP hA hS hSH (WindowFull.fields_of_core hC)
    (WindowFull.ratio_of_shape hS hC hq) hq.2.2, hq.2.2⟩

/-- **Summary 27.2** at a width as in 22.2, on a subsequence: `ClipSummary` with the twelfth
moment, `M²/K → 0`, `L d_L = O(𝖡₂)` and a gain that tends to zero with `α S²`. -/
theorem summary_27_2 (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
      ∀ (s' : Sequence) (K' : ℕ → ℕ), TailSetting s' K' c₁ δ₀ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        let s := s'.subseq φ
        let K := K' ∘ φ
        let S := ShortWidth s δ₀ K
        let b i := Split.pure (s.params i) (K i)
        ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
          ClipSummary s K S M L μ c ∧
          (∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
            expectation (univ : Finset (ChainOrders (b i))) (fun o =>
              |(familyCutoff (b i) (s.family i) (M i) (L i) o : ℝ)| ^ 12) ≤ F * (S i) ^ 12) ∧
          Tendsto (fun i => (M i : ℝ) ^ 2 / K i) atTop (𝓝 0) ∧
          (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
            (L i : ℝ) * (b i).reject (s.family i) (L i) ≤ C * budgetTwo (b i) (S i)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, (b i).α * (S i) ^ 2 ≤ δ →
            mergerGain (familyTests (b i) (s.family i) (M i) (L i)) ≤ ε := by
  obtain ⟨δ₁, hδ₁, h⟩ := rank_polynomial_tail_below c₁ hc₁
  refine ⟨δ₁, hδ₁, fun δ₀ h₀ h₁ s' K' hT => ?_⟩
  have hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀, h₁.trans_lt hδ₁.2⟩
  have h22 := h δ₀ h₀ h₁
  obtain ⟨φ, hφ, hc⟩ := exists_case hT
  have hT' := tailSetting_subseq hT hφ
  refine ⟨φ, hφ, ?_⟩
  intro s K S b
  obtain ⟨M, L, μ, c, hE, hR⟩ : ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ)
      (c : (i : ℕ) → Fin (s.params i).n → ℝ), ClipEstimates s K S M L μ c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        (L i : ℝ) * (b i).reject (s.family i) (L i) ≤ C * budgetTwo (b i) (S i) := by
    rcases hc with h | h | h
    · exact full_clip hc₁ h₀ (bounded_case hc₁ hδ h22) hT' h
    · exact full_clip hc₁ h₀ (large_slope_case hc₁ hδ h22) hT' h
    · exact full_clip hc₁ h₀ (curvature_case hc₁ hδ h22) hT' h
  exact ⟨M, L, μ, c, summary_of_tail hc₁ hδ hT' hE, hE.twelfth, hE.curvature, hR, hE.gain_small⟩

/-- **Theorem X1** for every small rejection level. -/
theorem theorem_X1 (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → TheoremX1 c₁ δ₀ := by
  have hc : 0 < c₁ / 4 := by positivity
  obtain ⟨δ₁, hδ₁, h⟩ := rank_polynomial_tail_below (c₁ / 4) hc
  refine ⟨δ₁, hδ₁, fun δ₀ h₀ h₁ => ?_⟩
  have hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀, h₁.trans_lt hδ₁.2⟩
  have h22 := h δ₀ h₀ h₁
  exact theorem_X1_of_cases hc₁ hδ
    (WindowFull.case_estimates hc h₀ _ (bounded_case hc hδ h22))
    (WindowFull.case_estimates hc h₀ _ (large_slope_case hc hδ h22))
    (WindowFull.case_estimates hc h₀ _ (curvature_case hc hδ h22))

/-- **Lemma 29.2, last sentence**, with Theorem X1 proved: at a width as in 29.2, a score of
scale `S < P^(99/100)` forces an eventual block. -/
theorem block_of_small_scale {s : Sequence} (hs : s.Base) (hMax : s.Maximum)
    (hCase : LocationCase s) (hDiff : s.Diffuse) {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hClose : RelClose s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q)
    (hSmall : ∀ᶠ i in atTop,
      (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ)) :
    s.EventuallyBlock := by
  obtain ⟨δ₁, hδ₁, h⟩ := theorem_X1 (1 / 3) (by norm_num)
  exact block_of_small_scale_of_X1 hδ₁ (h δ₁ hδ₁.1 le_rfl) hs hMax hCase hDiff hLoc hClose hq hSmall

/-- **Lemma 29.2** from the statements of Theorems 19.1 and 20.1: a width with
`s ≤ 1 + max(C S, P^(3/4))`, minimal in the sense of 22.2, at which `S < P^(99/100)` forces an
eventual block. -/
theorem lemma_29_2 (h19 : Stmt_19_1) (h20 : Stmt_20_1) {s : Sequence} (hs : s.Base)
    (hMax : s.Maximum) (hCase : LocationCase s) (hDiff : s.Diffuse) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ → ℕ, LocationWidths s K ∧ RelClose s K ∧ MinimalWidth s δ K ∧
      ∃ q : (i : ℕ) → PrecisionScore (s.params i).n, PrecisionBound s K q ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ShortWidth s δ K i ≤
          1 + max (C * (q i).scale) ((Split.pure (s.params i) (K i)).P ^ (3 / 4 : ℝ))) ∧
        ((∀ᶠ i in atTop,
          (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ)) →
          s.EventuallyBlock) := by
  obtain ⟨K, hLoc, hClose, hMin, q, hq, hC⟩ :=
    quantitative_location_minimum h19 h20 hs hMax hCase hDiff hδ
  exact ⟨K, hLoc, hClose, hMin, q, hq, hC,
    block_of_small_scale hs hMax hCase hDiff hLoc hClose hq⟩

end WindowShort
