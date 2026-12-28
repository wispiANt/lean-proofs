module

public import Joined.Cases.LargeSlope
public import Joined.Cases.RejectionTail
public import Joined.Short.CaseSplit
public import Joined.Short.ClipTreeBound
public import Joined.Short.Iteration
public import Joined.Tree.ActualCutoffMoments

@[expose] public section

/-! §27.1, first paragraph: the scales when `ℓP → 0` and `s ≤ K^(1/2-ρ)`, and the size,
moments and tails of every clip with `s 𝖠₂^ε ≤ L ≤ s^(1+κ)`, `M = 4 q L`. -/

open Filter Finset Window WindowRanks WindowTree WindowCases
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- The scales of 27.1: `H S ≤ 2 S^(-2ρ)` and both budgets are at most `6 S^(1-2ρ)`. -/
def CurvatureScales (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
    1 ≤ S i ∧ 0 < b.H ∧ b.H * S i ≤ 2 * S i ^ (-(2 * ρ)) ∧
      1 + b.H * (S i)^2 ≤ 3 * S i ^ (1 - 2 * ρ) ∧
      1 ≤ budgetTwo b (S i) ∧ budgetTwo b (S i) ≤ 6 * S i ^ (1 - 2 * ρ)

theorem curvature_scales_of (hδ : 0 < δ₀) (hset : TailSetting s K c₁ δ₀)
    (hl : Tendsto (fun i => (Split.pure (s.params i) (K i)).ell *
      (Split.pure (s.params i) (K i)).P) atTop (𝓝 0)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hsh : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / 2 - ρ₀)) :
    0 < min ρ₀ (1/4) ∧ CurvatureScales s K (ShortWidth s δ₀ K) (min ρ₀ (1/4)) := by
  let ρ := min ρ₀ (1/4)
  have hρ : 0 < ρ := by positivity
  have hρ₄ : ρ ≤ 1/4 := min_le_right _ _
  refine ⟨hρ, ?_⟩
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  filter_upwards [hsh, hl.eventually (gt_mem_nhds one_pos), (central_scale hs hP hA).2,
    hA.1.eventually_ge_atTop 1, budgetTwo_le (S := ShortWidth s δ₀ K) hs hP hA]
    with i hsh hl hsc hK hb₂
  let b := Split.pure (s.params i) (K i)
  let S := ShortWidth s δ₀ K i
  have hS : 1 ≤ S := shortWidth_pos s hδ.le K i
  have hS₀ : 0 < S := by linarith
  have hK₁ : (1 : ℝ) ≤ K i := by exact_mod_cast hK
  have hK₀ : (0 : ℝ) < K i := by linarith
  have hH : 0 < b.H := hsc.1
  have hP₀ : 0 < b.P := hsc.2.2.1
  have hPe : b.P = (K i : ℝ)^(1/2 : ℝ) := Real.sqrt_eq_rpow _
  have hSK : S ≤ (K i : ℝ)^(1/2 - ρ) :=
    hsh.trans (Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith [min_le_left ρ₀ (1/4)]))
  have hHP : b.H ≤ 2 / b.P := by
    have h₁ : b.ell ≤ 1 / b.P := by
      rw [le_div_iff₀ hP₀]; exact hl.le
    have h₂ : b.H = b.ell + 1 / b.P := rfl
    rw [h₂, show 2 / b.P = 1 / b.P + 1 / b.P by ring]; linarith
  have hSP : S / b.P ≤ S ^ (-(2 * ρ)) := by
    have h₁ : S / b.P ≤ (K i : ℝ)^(-ρ) := by
      rw [div_le_iff₀ hP₀, hPe, ← Real.rpow_add hK₀]
      convert hSK using 2; ring
    have h₂ : S ≤ (K i : ℝ)^(1/2 : ℝ) :=
      hSK.trans (Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith))
    have h₃ : S^(2 * ρ) ≤ (K i : ℝ)^ρ := by
      refine (Real.rpow_le_rpow hS₀.le h₂ (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul hK₀.le]; congr 1; ring
    refine h₁.trans ?_
    rw [Real.rpow_neg hK₀.le, Real.rpow_neg hS₀.le]
    exact inv_anti₀ (by positivity) h₃
  have hHS : b.H * S ≤ 2 * S^(-(2 * ρ)) := by
    have := mul_le_mul_of_nonneg_right hHP hS₀.le
    calc b.H * S ≤ 2 / b.P * S := this
      _ = 2 * (S / b.P) := by ring
      _ ≤ _ := by linarith
  have e : S^(-(2 * ρ)) * S = S^(1 - 2 * ρ) := by
    rw [← Real.rpow_add_one hS₀.ne']; congr 1; ring
  have hb₁ : 1 + b.H * S^2 ≤ 3 * S^(1 - 2 * ρ) := by
    have h₁ : 1 ≤ S^(1 - 2 * ρ) := Real.one_le_rpow hS (by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hHS hS₀.le
    rw [mul_assoc, mul_assoc, e] at h₂
    have h₃ : b.H * S^2 = b.H * (S * S) := by ring
    linarith
  have hb₂' : budgetTwo b S ≤ 2 * (1 + b.H * S^2) := hb₂.2
  exact ⟨hS, hH, hHS, hb₁, hb₂.1, by linarith⟩

theorem curvature_scales (hδ : 0 < δ₀) (hset : TailSetting s K c₁ δ₀)
    (hcase : CurvatureCase δ₀ s K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ CurvatureScales s K (ShortWidth s δ₀ K) ρ := by
  obtain ⟨_, hl, ρ₀, hρ₀, hsh⟩ := hcase
  exact ⟨_, (curvature_scales_of hδ hset hl hρ₀ hsh).1, min_le_right _ _,
    (curvature_scales_of hδ hset hl hρ₀ hsh).2⟩

/-- `α + β = o(1/P)` when `ℓP → 0`. -/
theorem curvature_rates (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) :
    LittleO (fun i => let b := Split.pure (s.params i) (K i); b.α + b.β)
      fun i => 1 / (Split.pure (s.params i) (K i)).P := by
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  intro ε hε
  filter_upwards [hcase.2.1.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
    (log_odds_rate hs hP hA).eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),
    (central_scale hs hP hA).2, pure_width_rates_pos hs hP] with i h hl hsc hr
  let b := Split.pure (s.params i) (K i)
  have hP₀ : 0 < b.P := hsc.2.2.1
  have hρ : 0 < b.α + b.β := add_pos hr.1 hr.2
  change b.ell * b.P < ε / 2 at h
  change 1/2 < b.ell / (b.α + b.β) at hl
  rw [lt_div_iff₀ hρ] at hl
  change |b.α + b.β| ≤ ε * |1 / b.P|
  rw [abs_of_pos hρ, abs_of_pos (by positivity), mul_one_div, le_div_iff₀ hP₀]
  have := mul_le_mul_of_nonneg_right hl.le hP₀.le
  linarith

/-- The range of `L` in 27.1. -/
def ClipRange (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (ε κ : ℝ) (i l : ℕ) : Prop :=
  S i * (S i / budgetTwo (Split.pure (s.params i) (K i)) (S i))^ε ≤ l ∧ (l : ℝ) ≤ S i ^ (1 + κ)

theorem effective_width_top {S : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Tendsto S atTop atTop)
    (h : CurvatureScales s K S ρ) :
    Tendsto (fun i => S i / budgetTwo (Split.pure (s.params i) (K i)) (S i)) atTop atTop := by
  have h₁ : Tendsto (fun i => S i ^ (2 * ρ) / 6) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp hS).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [h] with i ⟨h₁, _, _, _, h₂, h₃⟩
  have hS₀ : 0 < S i := by linarith
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  have e : S i ^ (2 * ρ) * S i ^ (1 - 2 * ρ) = S i := by
    rw [← Real.rpow_add hS₀]; simp
  have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ S i ^ (2 * ρ) by positivity)
  calc _ ≤ S i ^ (2 * ρ) * (6 * S i ^ (1 - 2 * ρ)) := this
    _ = 6 * (S i ^ (2 * ρ) * S i ^ (1 - 2 * ρ)) := by ring
    _ = _ := by rw [e]; ring

set_option maxHeartbeats 1000000 in
/-- **27.1, the clips.** For fixed `ε` there are `F`, `C₀` such that for every fixed `q` and every
sequence `L` in the range with `κ ≤ ρ / 11`: `M H → 0`, `L / S → ∞`, `d_L → 0`, `L d_L ≤ C₀ S`,
`U(L) = o(𝖡₂ W₀)` and `E |T|^12 ≤ F S^12`. -/
theorem curvature_clip (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₄ : ρ ≤ 1/4) (hsc : CurvatureScales s K (ShortWidth s δ₀ K) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F C₀ : ℝ, 0 < F ∧ 0 < C₀ ∧ ∀ (q : ℕ), 1 ≤ q → ∀ L : ℕ → ℕ,
      (∀ᶠ i in atTop, ClipRange s K (ShortWidth s δ₀ K) ε (ρ / 11) i (L i)) →
      let b i := Split.pure (s.params i) (K i)
      let S := ShortWidth s δ₀ K
      let M i := 4 * q * L i
      Tendsto L atTop atTop ∧ (∀ B : ℝ, ∀ᶠ i in atTop, B * S i < L i) ∧
      Tendsto (fun i => (M i : ℝ) * (b i).H) atTop (𝓝 0) ∧
      Tendsto (fun i => (b i).reject (s.family i) (L i)) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, (L i : ℝ) * (b i).reject (s.family i) (L i) ≤ C₀ * S i) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (b i).upper (s.family i) (L i) ≤ η * (budgetTwo (b i) (S i) * (b i).W 0)) ∧
      ∀ᶠ i in atTop, expectation (univ : Finset (ChainOrders (b i))) (fun o =>
        |(familyCutoff (b i) (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F * (S i)^12 := by
  let p := max 13 ⌈2 / ε⌉₊
  have hp₁₃ : 13 ≤ p := le_max_left _ _
  have hεp : 2 ≤ ε * p := by
    have : 2 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at this; linarith
  obtain ⟨σ, Cn, hσ, hCn, hneg⟩ := pure_rejection_tail_of c₁ hc₁ δ₀ hδ h22 p (by omega)
  obtain ⟨Cp, hCp, hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 p (by omega)
  let C := max Cn Cp
  have hC : 0 < C := hCp.trans_le (le_max_right _ _)
  refine ⟨12 * (2 * (2 + C * 2^p) + 2 * C), 4 * C, by positivity, by positivity, ?_⟩
  intro q hq L hL b S M
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  have hSt : Tendsto S atTop atTop := hcase.1
  let A i := S i / budgetTwo (b i) (S i)
  have hAt : Tendsto A atTop atTop := effective_width_top hρ hSt hsc
  have hAε : Tendsto (fun i => (A i)^ε) atTop atTop := (tendsto_rpow_atTop hε).comp hAt
  have hq₀ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hwide (B : ℝ) : ∀ᶠ i in atTop, B * S i < L i := by
    filter_upwards [hL, hsc, hAε.eventually_gt_atTop B] with i hl hsc h
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos hsc.1
    have := mul_lt_mul_of_pos_left h hS₀
    linarith [hl.1]
  have hLr : Tendsto (fun i => (L i : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ ((hwide 1).mono fun i h => by linarith) hSt
  have hLt : Tendsto L atTop atTop := tendsto_natCast_atTop_iff.mp hLr
  have hMS : ∀ᶠ i in atTop, (M i : ℝ) ≤ 4 * q * S i ^ (1 + ρ / 11) := by
    filter_upwards [hL] with i h
    dsimp only [M]; push_cast
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hdec (x : ℝ) (hx : 0 < x) (D : ℝ) : Tendsto (fun i => D * S i ^ (-x)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hx).comp hSt).const_mul D
  have hMH : Tendsto (fun i => (M i : ℝ) * (b i).H) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hdec ρ hρ (8 * q))
    · filter_upwards [hsc] with i h
      exact mul_nonneg (Nat.cast_nonneg _) h.2.1.le
    · filter_upwards [hMS, hsc] with i hm ⟨h₁, h₂, h₃, _⟩
      have hS₀ : 0 < S i := by linarith
      have e : S i ^ (1 + ρ / 11) = S i ^ (ρ / 11) * S i := by
        rw [add_comm, Real.rpow_add_one hS₀.ne']
      calc (M i : ℝ) * (b i).H ≤ 4 * q * S i ^ (1 + ρ / 11) * (b i).H :=
            mul_le_mul_of_nonneg_right hm h₂.le
        _ = 4 * q * S i ^ (ρ / 11) * ((b i).H * S i) := by rw [e]; ring
        _ ≤ 4 * q * S i ^ (ρ / 11) * (2 * S i ^ (-(2 * ρ))) :=
            mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = 8 * q * (S i ^ (ρ / 11) * S i ^ (-(2 * ρ))) := by ring
        _ ≤ 8 * q * S i ^ (-ρ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add hS₀]
            exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hLM (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  have hsmall : ∀ᶠ i in atTop, (M i : ℝ) ≤ σ / (b i).H ∧ (M i : ℝ) ≤ 1 / (b i).H := by
    filter_upwards [hsc, hMH.eventually (gt_mem_nhds hσ), hMH.eventually (gt_mem_nhds one_pos)]
      with i h h₁ h₂
    exact ⟨(le_div_iff₀ h.2.1).mpr h₁.le, (le_div_iff₀ h.2.1).mpr h₂.le⟩
  have hrej : ∀ᶠ i in atTop, (L i : ℝ) * (b i).reject (s.family i) (L i) ≤ 4 * C * S i := by
    filter_upwards [hneg s K hset, hsmall, hsc, hwide 1] with i hn hm ⟨h₁, _, _, h₂, _⟩ hl
    have hS₀ : 0 < S i := by linarith
    have hL₀ : 0 < (L i : ℝ) := by linarith
    have h := hn (L i) (by exact_mod_cast hL₀) (le_trans (by exact_mod_cast hLM i) hm.1)
    have hr : S i / L i ≤ 1 := (div_le_one hL₀).mpr (by linarith)
    have hr₀ : 0 ≤ S i / L i := by positivity
    have hpw : (S i / L i)^p ≤ S i / L i := pow_le_of_le_one hr₀ hr (by omega)
    have hb : 1 + (b i).H * (S i)^2 ≤ 3 * S i := by
      refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc _ ≤ S i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
        _ = S i := Real.rpow_one _
    have h' : (b i).reject (s.family i) (L i) ≤ C * (S i / L i + 3 * S i / L i) := by
      refine h.trans (mul_le_mul (le_max_left _ _) (add_le_add hpw ?_) ?_ hC.le)
      · exact div_le_div_of_nonneg_right hb hL₀.le
      · have : 0 ≤ (b i).H := by have := hsc; exact (by assumption : 0 < (b i).H).le
        positivity
    calc _ ≤ (L i : ℝ) * (C * (S i / L i + 3 * S i / L i)) :=
          mul_le_mul_of_nonneg_left h' hL₀.le
      _ = _ := by field_simp; ring
  refine ⟨hLt, hwide, hMH, ?_, hrej, ?_, ?_⟩
  · refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun i => hx.trans_le (by
      unfold Split.reject; positivity), fun η hη => ?_⟩
    filter_upwards [hrej, hwide (4 * C / η), hsc] with i h hl hs
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos hs.1
    have hL₀ : 0 < (L i : ℝ) := lt_of_le_of_lt (by positivity) hl
    have h₁ : 4 * C * S i < η * L i := by
      have := mul_lt_mul_of_pos_left hl hη
      have e : η * (4 * C / η * S i) = 4 * C * S i := by field_simp
      linarith
    exact lt_of_mul_lt_mul_left (h.trans_lt (by linarith)) hL₀.le
  · intro η hη
    filter_upwards [hpos s K hset, hL, hsc, hAt.eventually_ge_atTop (max 1 (C / η)), hwide 1,
      (central_scale hs hP hA).2] with i ⟨_, hU, _⟩ hl hs hA₁ hl₁ hc
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos hs.1
    have hL₀ : 0 < (L i : ℝ) := by linarith
    have hB : 0 < budgetTwo (b i) (S i) := lt_of_lt_of_le one_pos hs.2.2.2.2.1
    have hA₀ : 1 ≤ A i := (le_max_left _ _).trans hA₁
    have hA' : 0 < A i := by linarith
    have hW : 0 < (b i).W 0 := hc.2.2.2.1
    have hr : S i / L i ≤ ((A i)^ε)⁻¹ := by
      rw [div_le_iff₀ hL₀, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact hl.1
    have hr' : (S i / L i)^p ≤ ((A i)^2)⁻¹ := by
      refine (pow_le_pow_left₀ (by positivity) hr p).trans ?_
      rw [inv_pow, ← Real.rpow_natCast ((A i)^ε), ← Real.rpow_mul hA'.le]
      refine inv_anti₀ (by positivity) ?_
      calc (A i)^2 = (A i)^(2 : ℝ) := by norm_cast
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA₀ hεp
    have hSe : S i = A i * budgetTwo (b i) (S i) := by simp only [A]; field_simp
    have hCA : C / A i ≤ η := by
      have := (le_max_right _ _).trans hA₁
      rw [div_le_iff₀ hη] at this
      rw [div_le_iff₀ hA']; linarith
    calc (b i).upper (s.family i) (L i) ≤ Cp * (b i).W 0 * S i * (S i / L i)^p :=
          hU (L i) (by exact_mod_cast hL₀)
      _ ≤ C * (b i).W 0 * S i * ((A i)^2)⁻¹ := by
          have : Cp ≤ C := le_max_right _ _
          gcongr
      _ = C / A i * (budgetTwo (b i) (S i) * (b i).W 0) := by
          nth_rewrite 1 [hSe]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA (by positivity)
  · have hM₁ (i : ℕ) : 1 ≤ max 1 (M i) := le_max_left _ _
    have hMe : ∀ᶠ i in atTop, max 1 (M i) = M i := by
      filter_upwards [hLt.eventually_ge_atTop 1] with i h
      exact max_eq_right (h.trans (hLM i))
    have hF := clip_feasible hs hc₁ hP hA hM₁ (hMH.congr' (hMe.mono fun i h => by
      dsimp only; rw [h]))
    have hMom : ∀ᶠ i in atTop, (1 + (b i).H * (S i)^2) * (M i : ℝ)^11 ≤ (S i)^12 := by
      filter_upwards [hMS, hsc, (hdec ρ hρ (3 * (4 * q)^11)).eventually (gt_mem_nhds one_pos)]
        with i hm ⟨h₁, _, _, h₂, _⟩ h₃
      have hS₀ : 0 < S i := by linarith
      calc _ ≤ 3 * S i ^ (1 - 2 * ρ) * (4 * q * S i ^ (1 + ρ / 11))^11 := by gcongr
        _ = 3 * (4 * q)^11 * (S i ^ (1 - 2 * ρ) * (S i ^ (1 + ρ / 11))^11) := by ring
        _ = 3 * (4 * q)^11 * S i ^ (-ρ) * (S i)^12 := by
            rw [← Real.rpow_natCast (S i ^ (1 + ρ / 11)), ← Real.rpow_mul hS₀.le,
              ← Real.rpow_add hS₀, ← Real.rpow_natCast (S i) 12, mul_assoc (3 * (4 * (q : ℝ))^11),
              ← Real.rpow_add hS₀]
            congr 2; push_cast; ring
        _ ≤ 1 * (S i)^12 := mul_le_mul_of_nonneg_right h₃.le (by positivity)
        _ = _ := one_mul _
    filter_upwards [hF, hMe, hsmall, hsc, hneg s K hset, hpos s K hset, hMom]
      with i ⟨hm, hK, _, hF⟩ hMe ⟨hm₁, hm₂⟩ hs' hn ⟨_, _, hp'⟩ hMom
    rw [hMe] at hF
    let u := (b i).transition (s.family i) δ₀
    have huS : (u : ℝ) = S i := rfl
    have hu : 0 < u := by exact_mod_cast (show (0 : ℝ) < u by rw [huS]; linarith [hs'.1])
    have hB₁ : 0 ≤ 1 + (b i).H * (S i)^2 := by have := hs'.2.1; positivity
    have hf := actual_single_cutoff_absolute_moment (b i) hm hK (s.family i)
      (hs.1 i).2.2.2.2.1 (M i) (L i) u 12 p hu (by norm_num) (by omega) C
      (C * (1 + (b i).H * (S i)^2)) hC.le (mul_nonneg hC.le hB₁) (fun z hz => by
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hz
        have h₃ : z ≤ M i := h₂.trans (by exact_mod_cast hLM i)
        exact hF z (abs_le.mpr ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₃⟩))
      (fun j hj hjL => (hp' j hj (le_trans (by exact_mod_cast hjL.trans (hLM i)) hm₂)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      (fun j hj hjM => by
        refine (hn j hj (le_trans (by exact_mod_cast hjM) hm₁)).trans ?_
        have := mul_le_mul_of_nonneg_right (le_max_left Cn Cp)
          (show 0 ≤ ((u : ℝ) / j)^p + (1 + (b i).H * (S i)^2) / j by positivity)
        exact this.trans (le_of_eq (by ring)))
    have ht := expectation_familyCutoff' (b i) hm (s.family i) (M i) (L i) (fun t => |(t : ℝ)|^12)
    refine (ht.le.trans hf).trans ?_
    rw [huS]
    have := mul_le_mul_of_nonneg_left hMom (show 0 ≤ 24 * C by positivity)
    push_cast
    norm_num at this ⊢
    linarith

end WindowShort
