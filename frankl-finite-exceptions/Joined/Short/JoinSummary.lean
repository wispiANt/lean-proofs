module

public import Joined.Short.Join

@[expose] public section

/-! **Summary 27.2** from the estimates of §§26 and 27 for one clip. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- What §§26 and 27 have to provide on one clip: its size, the twelfth moment, the gain, the
two bounds for the mean and the designations. `(μ, c)` is the linear projection of the cutoff. -/
structure ClipEstimates (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop where
  pos : ∀ i, 1 ≤ M i
  clip : ∀ᶠ i in atTop, L i ≤ M i
  wide : ∀ B : ℝ, ∀ᶠ i in atTop, B * S i < L i
  scale : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P
  slope : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)
  projected : (cutoffSequence s K M L μ c).Projected
  twelfth : ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      |(familyCutoff b (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F * (S i)^12
  curvature : Tendsto (fun i => (M i : ℝ)^2 / K i) atTop (𝓝 0)
  error : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    M i * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) ≤ ε * (S i)^2
  gain_small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ → (cutoffSequence s K M L μ c).gain i ≤ ε
  mean : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |μ i| ≤ ε * S i
  mean_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
      (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) + ε * budgetTwo b (S i)
  designation : DesignationBound s K S μ c

theorem fourth_of_twelfth (hS : ∀ i, 1 ≤ S i) (h : ClipEstimates s K S M L μ c) :
    FourthMoment s K S M L := by
  obtain ⟨F, hF, h⟩ := h.twelfth
  refine ⟨1 + F, by linarith, ?_⟩
  filter_upwards [h] with i h
  let b := Split.pure (s.params i) (K i)
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hpt (t : ℝ) : t^4 ≤ (S i)^4 * 1 + 1 / (S i)^8 * |t|^12 := by
    have hx : 0 ≤ |t| / S i := by positivity
    have h₁ : (|t| / S i)^4 ≤ 1 + (|t| / S i)^12 := by
      rcases le_total (|t| / S i) 1 with h | h
      · linarith [pow_le_one₀ (n := 4) hx h, pow_nonneg hx 12]
      · linarith [pow_le_pow_right₀ h (show 4 ≤ 12 by norm_num)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (S i)^4 by positivity)
    have e₁ : (S i)^4 * (|t| / S i)^4 = t^4 := by
      rw [div_pow, ← abs_pow, abs_of_nonneg (show 0 ≤ t^4 by positivity)]; field_simp
    rw [e₁] at h₂
    exact h₂.trans (le_of_eq (by field_simp))
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine (expectation_mono' fun o _ => hpt _).trans ?_
  rw [expectation_add', expectation_mul', expectation_mul', h₁]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (S i)^8 by positivity)
  have e : 1 / (S i)^8 * (F * (S i)^12) = F * (S i)^4 := by field_simp
  linarith

theorem cutoffSequence_residual (i : ℕ) :
    ((cutoffSequence s K M L μ c).tests i).average
        (fun o u => ((cutoffSequence s K M L μ c).residual i o u)^2) =
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
          score (c i) ((chainOfOrders o).row 0))^2) :=
  familyTests_average_cutoff (b := Split.pure (s.params i) (K i)) (D := s.family i) (M := M i)
    (L := L i) fun o t => ((t : ℝ) - μ i - score (c i) ((chainOfOrders o).row 0))^2

theorem cutoffSequence_twelfth (i : ℕ) :
    ((cutoffSequence s K M L μ c).tests i).average
        (fun o u => |(((cutoffSequence s K M L μ c).tests i).cutoff o u : ℝ)|^12) =
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        |(familyCutoff b (s.family i) (M i) (L i) o : ℝ)|^12) :=
  familyTests_average_cutoff (b := Split.pure (s.params i) (K i)) (D := s.family i) (M := M i)
    (L := L i) fun _ t => |(t : ℝ)|^12

theorem pairAggregateError_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) : 0 ≤ pairAggregateError f :=
  div_nonneg (sum_nonneg fun _ _ => add_nonneg
    (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hf.1 u) (hf.1 v)) (sq_nonneg _))
    (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

/-- 24.3 on the clip: `T = m₁ + Z + o(S)` in mean square. -/
theorem clip_residual (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (h : ClipEstimates s K S M L μ c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
          score (c i) ((chainOfOrders o).row 0))^2) ≤ ε * (S i)^2 := by
  intro ε hε
  have hV := cutoffSequence_valid (μ := μ) (c := c) hs hc₁ hP hA h.pos h.clip h.scale h.slope
  obtain ⟨C, hC, h3⟩ := split_projection c₁ hc₁
  filter_upwards [h3 _ hV h.projected, h.error (ε / C) (by positivity), hV.2.2.2.2]
    with i h₁ h₂ hv
  have h₁' : pairAggregateError ((cutoffSequence s K M L μ c).tests i) +
      ((cutoffSequence s K M L μ c).tests i).average
        (fun o u => ((cutoffSequence s K M L μ c).residual i o u)^2) ≤
      C * (M i : ℝ) * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) := h₁
  rw [cutoffSequence_residual] at h₁'
  have h₀ : 0 ≤ pairAggregateError ((cutoffSequence s K M L μ c).tests i) :=
    pairAggregateError_nonneg _ hv
  have h₃ := mul_le_mul_of_nonneg_left h₂ hC.le
  have e : C * (ε / C * (S i)^2) = ε * (S i)^2 := by field_simp
  dsimp only at h₁' ⊢
  linarith

/-- 24.5 on the clip, in the form used in the first case of 28.1. -/
theorem clip_integral (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSP : LittleO S fun i => (Split.pure (s.params i) (K i)).P)
    (h : ClipEstimates s K S M L μ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ →
      ∑ x, (c i x - round (c i x))^2 ≤ ε * (s.params i).r * (S i)^2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hφT := hφ.tendsto_atTop
  let D := cutoffSequence s K M L μ c
  let D' : PairCutoffSequence := cutoffSequence (s.subseq φ) (K ∘ φ) (M ∘ φ) (L ∘ φ) (μ ∘ φ)
    fun i => c (φ i)
  have hV := cutoffSequence_valid (μ := μ) (c := c) hs hc₁ hP hA h.pos h.clip h.scale h.slope
  have hA' : AssumptionA (s.subseq φ) (K ∘ φ) c₁ := by
    refine ⟨hA.1.comp hφT, hφT.eventually hA.2.1, hA.2.2.1.comp hφT, ?_⟩
    rcases hA.2.2.2 with h | ⟨⟨⟨C, hC, h₁⟩, C', hC', h₂⟩, C'', hC'', h₃⟩
    · exact Or.inl (h.comp hφT)
    · exact Or.inr ⟨⟨⟨C, hC, hφT.eventually h₁⟩, C', hC', hφT.eventually h₂⟩, C'', hC'',
        hφT.eventually h₃⟩
  have hV' : D'.Valid c₁ := ⟨Sequence.base_subseq hs hφ, hφT.eventually hP, hA',
    fun ε hε => hφT.eventually (h.scale ε hε), hφT.eventually hV.2.2.2.2⟩
  obtain ⟨F, hF, h12⟩ := h.twelfth
  have hgain : Tendsto (fun i => D'.gain i + (D'.M i : ℝ)^2 / D'.K i) atTop (𝓝 0) := by
    have t₂ : Tendsto (fun i => (D'.M i : ℝ)^2 / D'.K i) atTop (𝓝 0) := h.curvature.comp hφT
    have t₁ : Tendsto (fun i => D'.gain i) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, hδ, hg⟩ := h.gain_small (η / 2) (by positivity)
      have hn : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds hδ)
      filter_upwards [hφT.eventually hg, hn, hφT.eventually hV.2.2.2.2] with i hg hn hv
      have h₀ : 0 ≤ D'.gain i := private_merger_gain_nonneg _ hv
      have h₁ : D'.gain i ≤ η / 2 := hg ((hbad i).1.trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
      linarith
    simpa using t₁.add t₂
  have key := pair_projection_rounding c₁ hc₁ D' (S ∘ φ) hV' (hφT.eventually h.projected)
    (Eventually.of_forall fun i => hS (φ i)) (fun ε hε => hφT.eventually (hSP ε hε))
    ⟨F, hF, by
      filter_upwards [hφT.eventually h12] with i hi
      have e := cutoffSequence_twelfth (s := s) (K := K) (M := M) (L := L) (μ := μ) (c := c) (φ i)
      have p₁ : 0 ≤ (D.tests (φ i)).average
          (fun o u => |((D.tests (φ i)).cutoff o u : ℝ)|^12) := by
        rw [e]; exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
      change |(D.tests (φ i)).average (fun o u => |((D.tests (φ i)).cutoff o u : ℝ)|^12)| ≤
        F * |(S (φ i))^12|
      rw [abs_of_nonneg p₁, abs_of_nonneg (by have := hS (φ i); positivity), e]
      exact hi⟩ hgain (fun η hη => by
      filter_upwards [hφT.eventually (clip_residual hs hc₁ hP hA h η hη)] with i hi
      have e := cutoffSequence_residual (s := s) (K := K) (M := M) (L := L) (μ := μ) (c := c) (φ i)
      have p₁ : 0 ≤ (D.tests (φ i)).average (fun o u => (D.residual (φ i) o u)^2) := by
        rw [e]; exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
      change |(D.tests (φ i)).average (fun o u => (D.residual (φ i) o u)^2)| ≤ η * |(S (φ i))^2|
      rw [abs_of_nonneg p₁, abs_of_nonneg (sq_nonneg _), e]
      exact hi) ε hε
  obtain ⟨i, hi⟩ := key.exists
  have hi' : |∑ x, (c (φ i) x - (round (c (φ i) x) : ℤ))^2| ≤
      ε * |((s.params (φ i)).r : ℝ) * (S (φ i))^2| := hi
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), abs_of_nonneg (by positivity),
    ← mul_assoc] at hi'
  exact absurd hi' (not_le.mpr (hbad i).2)

/-- **Summary 27.2** on a clip with the estimates of §§26 and 27. -/
theorem ClipEstimates.summary (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (hSP : LittleO S fun i => (Split.pure (s.params i) (K i)).P)
    (h : ClipEstimates s K S M L μ c) : ClipSummary s K S M L μ c := by
  have hV := cutoffSequence_valid (μ := μ) (c := c) hs hc₁ hP hA h.pos h.clip h.scale h.slope
  have h4 := fourth_of_twelfth hS h
  obtain ⟨F, hF, h2⟩ := second_of_fourth h4 (Eventually.of_forall hS)
  have hfr := sampling_fractions hs hc₁ hP hA (Eventually.of_forall hS) hSH
  have hcoef : ∀ᶠ i in atTop, (∀ x y : Fin (s.params i).n, x ≤ y →
      (x.val < (Split.pure (s.params i) (K i)).m ↔ y.val < (Split.pure (s.params i) (K i)).m) →
      c i x ≤ c i y) ∧ ∀ x, signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ≤ 1 := by
    filter_upwards [hV.2.2.2.2, h.projected, hfr, slab_scales hs hc₁ hP hA
      (Eventually.of_forall hS) hSH (τ := 1) (B := 1) (G := 2) one_pos one_pos (by norm_num)]
      with i hv hp hf hsc
    obtain ⟨_, hK, hg, hm, hN, _⟩ := hf
    obtain ⟨_, _, _, _, hKm, hgN, _⟩ := hsc
    let b := Split.pure (s.params i) (K i)
    change 2 * (b.K : ℝ) ≤ b.m at hKm
    change 4 * (b.g : ℝ) ≤ b.N at hgN
    change 2 ≤ b.K at hK
    change 2 ≤ b.g at hg
    have hKm' : 2 * b.K ≤ b.m := by exact_mod_cast hKm
    have hgN' : 4 * b.g ≤ b.N := by exact_mod_cast hgN
    exact projected_coefficients (b := b) hv hp (by omega) (by omega) (by omega) (by omega)
  exact {
    clip := by
      filter_upwards [h.clip, hV.2.2.2.2] with i h₁ hv
      obtain ⟨_, _, h₂, _, h₃, _⟩ := hv.2.2 (0 : Fin 1)
      exact ⟨h₁, h₂, h₃⟩
    wide := h.wide
    centred := h.projected.mono fun _ h => h.1
    mono := hcoef.mono fun _ h => h.1
    square := by
      refine ⟨4 * F, by positivity, ?_⟩
      filter_upwards [hV.2.2.2.2, h.projected, hfr, hP, h2] with i hv hp hf hPi h2
      obtain ⟨hr, hK, hg, _, _, h₃, h₄, _, _, h₅, h₆⟩ := hf
      have := projected_square (b := Split.pure (s.params i) (K i)) hv hp hPi.2.le hr hK hg h₃ h₄
        h₅ h₆
      refine this.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring)))
    mean := h.mean
    residual := clip_residual hs hc₁ hP hA h
    fourth := h4
    ceiling := hcoef.mono fun _ h => h.2
    mean_lower := h.mean_lower
    integral := clip_integral hs hc₁ hP hA hS hSP h
    designation := h.designation }

end WindowShort
