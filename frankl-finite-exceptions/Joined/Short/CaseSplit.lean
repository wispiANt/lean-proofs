module

public import Joined.Short.X1Estimates

@[expose] public section

/-! The three cases in the proof of Summary 27.2, and Theorem X1 from the estimates of
§§26 and 27 in each case. All cases are statements on arbitrary sequences in `TailSetting`,
so they are applied to subsequences. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- The short range at a width. -/
def ShortRange (s : Sequence) (K : ℕ → ℕ) (δ₀ : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / 2 - ρ)

/-- `s` bounded, 26.3. -/
def BoundedCase (δ₀ : ℝ) (s : Sequence) (K : ℕ → ℕ) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ B

/-- `ℓP ≥ c` and `s → ∞`, 26.2. -/
def SlopeCase (δ₀ : ℝ) (s : Sequence) (K : ℕ → ℕ) : Prop :=
  Tendsto (ShortWidth s δ₀ K) atTop atTop ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    c ≤ (Split.pure (s.params i) (K i)).ell * (Split.pure (s.params i) (K i)).P

/-- `ℓP → 0`, `s → ∞` and `s ≤ K^(1/2 - ρ)`, Proposition 27.1. -/
def CurvatureCase (δ₀ : ℝ) (s : Sequence) (K : ℕ → ℕ) : Prop :=
  Tendsto (ShortWidth s δ₀ K) atTop atTop ∧
    Tendsto (fun i => (Split.pure (s.params i) (K i)).ell * (Split.pure (s.params i) (K i)).P)
      atTop (𝓝 0) ∧ ShortRange s K δ₀

/-- The estimates of §§26 and 27 in one case. -/
def CaseEstimates (c₁ δ₀ : ℝ) (Case : Sequence → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ → Case s K →
    ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipEstimates s K (ShortWidth s δ₀ K) M L μ c

theorem assumptionA_subseq {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} (h : AssumptionA s K c₁)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : AssumptionA (s.subseq φ) (K ∘ φ) c₁ := by
  have hT := hφ.tendsto_atTop
  refine ⟨h.1.comp hT, hT.eventually h.2.1, h.2.2.1.comp hT, ?_⟩
  rcases h.2.2.2 with h | ⟨⟨⟨C, hC, h₁⟩, C', hC', h₂⟩, C'', hC'', h₃⟩
  · exact Or.inl (h.comp hT)
  · exact Or.inr ⟨⟨⟨C, hC, hT.eventually h₁⟩, C', hC', hT.eventually h₂⟩, C'', hC'',
      hT.eventually h₃⟩

theorem tailSetting_subseq {s : Sequence} {K : ℕ → ℕ} {c₁ δ₀ : ℝ} (h : TailSetting s K c₁ δ₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TailSetting (s.subseq φ) (K ∘ φ) c₁ δ₀ := by
  have hT := hφ.tendsto_atTop
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨Sequence.base_subseq h₁ hφ, fun i => h₂ (φ i), hT.eventually h₃, h₄.subseq hφ,
    assumptionA_subseq h₅ hφ, h₆.subseq hφ, ?_, fun hn => ?_⟩
  · rcases h₇ with ⟨c, hc, h⟩ | ⟨ρ, hρ, h⟩
    · exact Or.inl ⟨c, hc, hT.eventually h⟩
    · exact Or.inr ⟨ρ, hρ, hT.eventually h⟩
  · obtain ⟨ρ, hρ, h⟩ := h₈ fun ht => hn (ht.comp hT)
    exact ⟨ρ, hρ, hT.eventually h⟩

/-- **The case distinction**: some subsequence is in one of the three cases. -/
theorem exists_case {s : Sequence} {K : ℕ → ℕ} {c₁ δ₀ : ℝ} (h : TailSetting s K c₁ δ₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (BoundedCase δ₀ (s.subseq φ) (K ∘ φ) ∨
      SlopeCase δ₀ (s.subseq φ) (K ∘ φ) ∨ CurvatureCase δ₀ (s.subseq φ) (K ∘ φ)) := by
  by_cases hB : BoundedCase δ₀ s K
  · exact ⟨id, strictMono_id, Or.inl hB⟩
  have hf (n : ℕ) : ∃ᶠ i in atTop, (n : ℝ) < ShortWidth s δ₀ K i := by
    intro hn
    exact hB ⟨n, hn.mono fun _ h => not_lt.mp h⟩
  obtain ⟨φ, hφ, hS⟩ := extraction_forall_of_frequently hf
  have hSt : Tendsto (ShortWidth (s.subseq φ) δ₀ (K ∘ φ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hS n).le) tendsto_natCast_atTop_atTop
  have h' := tailSetting_subseq h hφ
  let f i := (Split.pure ((s.subseq φ).params i) ((K ∘ φ) i)).ell *
    (Split.pure ((s.subseq φ).params i) ((K ∘ φ) i)).P
  have hf₀ : ∀ᶠ i in atTop, 0 ≤ f i := by
    filter_upwards [(central_scale h'.1 h'.2.2.1 h'.2.2.2.2.1).2] with i hi
    exact mul_nonneg hi.2.1 hi.2.2.1.le
  rcases tends_zero_or_lower f hf₀ with h₀ | ⟨ε, hε, hfr⟩
  · refine ⟨φ, hφ, Or.inr (Or.inr ⟨hSt, h₀, ?_⟩)⟩
    rcases h'.2.2.2.2.2.2.1 with ⟨c, hc, h⟩ | ⟨ρ, hρ, h⟩
    · obtain ⟨i, h₁, h₂⟩ := (h.and (h₀.eventually (gt_mem_nhds hc))).exists
      exact absurd h₂ (not_lt.mpr h₁)
    · exact ⟨ρ, hρ, by simpa using h⟩
  · obtain ⟨ψ, hψ, hl⟩ := extraction_of_frequently_atTop hfr
    exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inr (Or.inl ⟨hSt.comp hψ.tendsto_atTop, ε, hε,
      Eventually.of_forall hl⟩)⟩

/-- The width of 22.2 is in the setting of §§22 to 27, with `c₁ / 4`. -/
theorem tail_setting_of_width {s : Sequence} {K₀ K : ℕ → ℕ} {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁)
    (hs : s.Base) (hmax : s.Maximum) (hP₀ : PureWidths s K₀) (hA₀ : AssumptionA s K₀ c₁)
    (hcase : (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (Split.pure (s.params i) (K₀ i)).ell *
      (Split.pure (s.params i) (K₀ i)).P) ∨ ShortRange s K₀ δ₀)
    (hslope : ¬ Tendsto (fun i => (Split.pure (s.params i) (K₀ i)).α /
      (Split.pure (s.params i) (K₀ i)).β) atTop (𝓝 1) → ShortRange s K₀ δ₀)
    (hP : PureWidths s K) (hClose : RelClose s K)
    (hmove : LittleO (fun i => (K i : ℝ) - K₀ i) (fun i => K₀ i))
    (hle : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i)
    (hMin : MinimalWidth s δ₀ K) : TailSetting s K (c₁ / 4) δ₀ := by
  have hA := width_move_assumption hc₁ hs hP₀ hP hA₀ hmove
  obtain ⟨hK, hα, hβ⟩ := width_move_ratios hc₁ hs hP₀ hP hA₀ hmove
  have hKr : ∀ᶠ i in atTop, (1 : ℝ) ≤ K₀ i ∧ (K₀ i : ℝ) / 2 ≤ K i ∧ (K₀ i : ℝ) ≤ 2 * K i := by
    filter_upwards [hK.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),
      hA₀.1.eventually_ge_atTop 1] with i h h₁
    have h₁' : (1 : ℝ) ≤ K₀ i := by exact_mod_cast h₁
    rw [lt_div_iff₀ (by linarith)] at h
    exact ⟨h₁', by linarith, by linarith⟩
  have hshort : ShortRange s K₀ δ₀ → ShortRange s K δ₀ := by
    rintro ⟨ρ, hρ, h⟩
    let ρ' := min ρ (1/4)
    have hρ' : 0 < ρ' := by positivity
    have hρ₄ : ρ' ≤ 1/4 := min_le_right _ _
    refine ⟨ρ' / 2, by positivity, ?_⟩
    have hbig : ∀ᶠ i in atTop, (2 : ℝ) ≤ (K i : ℝ)^(ρ' / 2) :=
      ((tendsto_rpow_atTop (by positivity)).comp
        (tendsto_natCast_atTop_atTop.comp hA.1)).eventually_ge_atTop 2
    filter_upwards [h, hle, hKr, hbig] with i h hle ⟨h₁, h₂, h₃⟩ hb
    have hKp : (0 : ℝ) < K i := by linarith
    calc ShortWidth s δ₀ K i ≤ (K₀ i : ℝ)^(1/2 - ρ) := hle.trans h
      _ ≤ (K₀ i : ℝ)^(1/2 - ρ') :=
        Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [min_le_left ρ (1/4)])
      _ ≤ (2 * K i : ℝ)^(1/2 - ρ') := Real.rpow_le_rpow (by linarith) h₃ (by linarith)
      _ = (2 : ℝ)^(1/2 - ρ') * (K i : ℝ)^(1/2 - ρ') := Real.mul_rpow (by norm_num) hKp.le
      _ ≤ (K i : ℝ)^(ρ' / 2) * (K i : ℝ)^(1/2 - ρ') := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) (by positivity)
        calc (2 : ℝ)^(1/2 - ρ') ≤ (2 : ℝ)^(1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      _ = (K i : ℝ)^(1/2 - ρ' / 2) := by
        rw [← Real.rpow_add hKp]; congr 1; ring
  have hcast : ShortRange s K δ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / (Nat.cast (R := ℝ) 2) - ρ) := by
    rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, by simpa using h⟩
  have hpos := (pure_width_rates_pos hs hP₀).and (pure_width_rates_pos hs hP)
  refine ⟨hs, hmax, hP, hClose, hA, hMin, ?_, fun hn => hcast (hshort (hslope fun ht => hn ?_))⟩
  · rcases hcase with ⟨c, hc, h⟩ | h
    · left
      refine ⟨c / 4, by positivity, ?_⟩
      have hl : (1/2 : ℝ) < 1 := by norm_num
      have hl' : (9/10 : ℝ) < 1 := by norm_num
      filter_upwards [h, hKr, (log_odds_rate hs hP hA).eventually (lt_mem_nhds hl'),
        (log_odds_rate hs hP₀ hA₀).eventually (gt_mem_nhds (show (1 : ℝ) < 11/10 by norm_num)),
        hα.eventually (lt_mem_nhds hl'), hβ.eventually (lt_mem_nhds hl'),
        (central_scale hs hP₀ hA₀).2, hpos] with i h ⟨h₁, h₂, _⟩ e₁ e₂ a₁ b₁ hSc ⟨p₀, p⟩
      let b₀ := Split.pure (s.params i) (K₀ i)
      let b := Split.pure (s.params i) (K i)
      change c ≤ b₀.ell * b₀.P at h
      change 9/10 < b.ell / (b.α + b.β) at e₁
      change b₀.ell / (b₀.α + b₀.β) < 11/10 at e₂
      change 9/10 < b.α / b₀.α at a₁
      change 9/10 < b.β / b₀.β at b₁
      have q₁ : 0 < b₀.α := p₀.1
      have q₂ : 0 < b₀.β := p₀.2
      have q₃ : 0 < b.α := p.1
      have q₄ : 0 < b.β := p.2
      rw [lt_div_iff₀ (by linarith)] at e₁
      rw [div_lt_iff₀ (by linarith)] at e₂
      rw [lt_div_iff₀ q₁] at a₁
      rw [lt_div_iff₀ q₂] at b₁
      have hell : b₀.ell / 2 ≤ b.ell := by linarith
      have hell₀ : 0 ≤ b₀.ell := hSc.2.1
      have hPP : b₀.P / 2 ≤ b.P := by
        have e : b₀.P / 2 = Real.sqrt ((K₀ i : ℝ) / 4) := by
          rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2^2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          rfl
        rw [e]
        exact Real.sqrt_le_sqrt (by change _ ≤ (K i : ℝ); linarith)
      have hP₀' : 0 < b₀.P := hSc.2.2.1
      change c / 4 ≤ b.ell * b.P
      have := mul_le_mul hell hPP (by positivity) (by linarith)
      linarith
    · exact Or.inr (hcast (hshort h))
  · have ht' := (hα.mul ht).mul (hβ.inv₀ one_ne_zero)
    rw [mul_one, inv_one, mul_one] at ht'
    refine ht'.congr' ?_
    filter_upwards [hpos] with i ⟨p₀, p⟩
    have q₁ := p₀.1.ne'
    have q₂ := p₀.2.ne'
    have q₃ := p.2.ne'
    field_simp

/-- Summary 27.2 on one clip in the setting of §§22 to 27. -/
theorem summary_of_tail {s : Sequence} {K : ℕ → ℕ} {c₁ δ₀ : ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
    {c : (i : ℕ) → Fin (s.params i).n → ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hT : TailSetting s K c₁ δ₀) (hE : ClipEstimates s K (ShortWidth s δ₀ K) M L μ c) :
    ClipSummary s K (ShortWidth s δ₀ K) M L μ c := by
  obtain ⟨hs, _, hP, hClose, hA, hMin, _⟩ := hT
  have hSH := short_width_scale_small hs hP hc₁ hδ.1 hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.1.le).1
    unfold ShortWidth
    exact_mod_cast this
  exact hE.summary hs hc₁ hP hA hS hSH (scale_of_slope hs hP hA hS hSH)

/-- The end of X1 at one width: the estimates on a clip give the block. -/
theorem block_of_estimates {s : Sequence} {K : ℕ → ℕ} {c₁ δ₀ : ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
    {c : (i : ℕ) → Fin (s.params i).n → ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hT : TailSetting s K c₁ δ₀) (hE : ClipEstimates s K (ShortWidth s δ₀ K) M L μ c) :
    s.EventuallyBlock := by
  obtain ⟨hs, _, hP, hClose, hA, hMin, _⟩ := hT
  have hSH := short_width_scale_small hs hP hc₁ hδ.1 hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.1.le).1
    unfold ShortWidth
    exact_mod_cast this
  have h := summary_of_tail hc₁ hδ ⟨hs, ‹_›, hP, hClose, hA, hMin, ‹_›⟩ hE
  exact block_of_rounded hs hc₁ hδ.1 hP hA hClose hMin h.toLinearCutoff
    (lemma_28_1 hs hc₁ hP hA hS hSH h)

/-- **Theorem X1** from the estimates in the three cases. -/
theorem theorem_X1_of_cases {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hB : CaseEstimates (c₁ / 4) δ₀ (BoundedCase δ₀))
    (hS : CaseEstimates (c₁ / 4) δ₀ (SlopeCase δ₀))
    (hC : CaseEstimates (c₁ / 4) δ₀ (CurvatureCase δ₀)) : TheoremX1 c₁ δ₀ := by
  intro s K₀ hs hmax hP₀ hClose₀ hA₀ b short hcase hslope
  obtain ⟨K, hP, hClose, hratio, _, hle, hMin⟩ :=
    minimal_width c₁ δ₀ hc₁ hδ s K₀ hs hmax hP₀ hA₀ hClose₀
  have hmove : LittleO (fun i => (K i : ℝ) - K₀ i) (fun i => K₀ i) := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hratio ε hε, hA₀.1.eventually_ge_atTop 1] with i h h₁
    have hK : (0 : ℝ) < K₀ i := by exact_mod_cast h₁
    rw [Real.dist_eq, div_sub_one hK.ne', abs_div, div_lt_iff₀ (abs_pos.mpr hK.ne')] at h
    exact h.le
  have he : short → ShortRange s K₀ δ₀ := by
    rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, by simpa only [one_add_one_eq_two] using h⟩
  have hT := tail_setting_of_width hc₁ hs hmax hP₀ hA₀ (hcase.imp_right he)
    (fun h => he (hslope h)) hP hClose hmove hle hMin
  by_contra hbad
  have hfr : ∃ᶠ i in atTop, ¬ IsBlock (s.params i) (s.family i) := by
    simpa [Filter.Frequently, Sequence.EventuallyBlock] using hbad
  obtain ⟨φ, hφ, hFail⟩ := extraction_of_frequently_atTop hfr
  have hT' := tailSetting_subseq hT hφ
  obtain ⟨ψ, hψ, hc⟩ := exists_case hT'
  have hT'' := tailSetting_subseq hT' hψ
  have hblock : ((s.subseq φ).subseq ψ).EventuallyBlock := by
    rcases hc with h | h | h
    · obtain ⟨M, L, μ, c, he⟩ := hB _ _ hT'' h
      exact block_of_estimates (by positivity) hδ hT'' he
    · obtain ⟨M, L, μ, c, he⟩ := hS _ _ hT'' h
      exact block_of_estimates (by positivity) hδ hT'' he
    · obtain ⟨M, L, μ, c, he⟩ := hC _ _ hT'' h
      exact block_of_estimates (by positivity) hδ hT'' he
  obtain ⟨i, hi⟩ := hblock.exists
  exact hFail (ψ i) hi

end WindowShort
