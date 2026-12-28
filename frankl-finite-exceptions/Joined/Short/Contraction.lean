module

public import Joined.Short.RejectionMass

@[expose] public section

/-! §27.1(c),(d): (27.1) with the mean `m₁`, and the contraction of `M d_{2M}` from the tree bound. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- **(27.1)** in full: the missing mass from `-M` on is at most
`(m₁ + α E T² + o(𝖡₂ + B)) W₀`, for every budget `B` admissible in 24.6. -/
theorem clip_mean_missing (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMP : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P)
    (hρ : LittleO (fun i => let b := Split.pure (s.params i) (K i); b.α + b.β)
      fun i => 1 / (Split.pure (s.params i) (K i)).P)
    (h4 : FourthMoment s K S M L)
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      b.upper (s.family i) (L i) ≤ ε * (budgetTwo b (S i) * b.W 0))
    (hProj : (cutoffSequence s K M L μ c).Projected)
    {B : ℕ → ℝ} (hB : ∀ᶠ i in atTop, 1 + |μ i| + (cutoffSequence s K M L μ c).gain i ≤ B i)
    (hQ : LittleO (WindowTree.curvatureCubicBudget (cutoffSequence s K M L μ c)) B)
    (hMK : LittleO (fun i => (M i : ℝ)^2 / K i) B) (hBM : BigO B fun i => (M i : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.lowerMissing (s.family i) (M i) / b.W 0 ≤
        μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
          (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) +
          ε * (budgetTwo b (S i) + |B i|) := by
  intro ε hε
  have hMH := clip_scale hs hP hA hMP hρ
  have hValid : (cutoffSequence s K M L μ c).Valid c₁ := by
    refine ⟨hs, hP, hA, hMP, ?_⟩
    filter_upwards [hP, hLM, slab_scales hs hc₁ hP hA (S := fun i => (M i : ℝ))
      (Eventually.of_forall fun i => by exact_mod_cast hM i) hMH (τ := 1) (B := 1) (G := 1)
      one_pos one_pos le_rfl] with i hPi hLM hsc
    let b := Split.pure (s.params i) (K i)
    obtain ⟨_, _, hK, hg, hKm, hgN, _⟩ := hsc
    change 1 * (M i : ℝ)^2 ≤ b.K at hK
    change 1 * (M i : ℝ)^2 ≤ b.g at hg
    change 2 * (b.K : ℝ) ≤ b.m at hKm
    change 4 * (b.g : ℝ) ≤ b.N at hgN
    have h₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
    have h₂ : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
    refine familyTests_valid hPi.2.le hPi.1 (hs.1 i).2.2.2.2.1 hLM ?_ ?_ ?_ ?_
    · exact_mod_cast (show (M i : ℝ) ≤ b.K by linarith)
    · exact_mod_cast (show (b.K : ℝ) + M i ≤ b.m by linarith)
    · exact_mod_cast (show (M i : ℝ) ≤ b.g by linarith)
    · exact_mod_cast (show (b.g : ℝ) + M i ≤ b.N by linarith)
  have hcurv := WindowTree.curvature_identity c₁ hc₁ (cutoffSequence s K M L μ c) B hValid hProj
    hB hQ hMK hBM hρ ε hε
  filter_upwards [hcurv, clip_rank_sum_missing hs hc₁ hP hA hS hSH hM hLM hMH h4 hU ε hε]
    with i h₁ h₃
  let b := Split.pure (s.params i) (K i)
  have h₁' : |b.P * ((cutoffSequence s K M L μ c).tests i).average (fun o u =>
      WindowTree.originPrimitive (WindowTree.curvaturePhi b.cStar)
        (((cutoffSequence s K M L μ c).tests i).cutoff o u / b.P)) - μ i| ≤ ε * |B i| := h₁
  rw [cutoffSequence_gaussian i] at h₁'
  have h₄ := (le_abs_self _).trans h₁'
  dsimp only at h₃ ⊢
  linarith

/-- Absorbing `|m₁|` in (27.1). -/
theorem absorb_mean {m R B δ F C e : ℝ} (hR : 0 ≤ R) (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hup : m ≤ C * (B + δ)) (he : e ≤ B + 1 / 2 * (1 + |m| + δ))
    (h : R ≤ m + F * B + e) :
    |m| ≤ (2 * F + 3 + C) * (B + δ) ∧ R ≤ (3 * F + 6 + 2 * C) * (B + δ) := by
  have p₁ : 0 ≤ F * δ := mul_nonneg hF hδ
  have p₂ : 0 ≤ F * B := mul_nonneg hF (by linarith)
  have p₃ : 0 ≤ C * (B + δ) := mul_nonneg hC (by linarith)
  have hm : |m| ≤ (2 * F + 3 + C) * (B + δ) := by
    rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hm]; linarith
    · rw [abs_of_nonpos hm] at he ⊢; linarith
  exact ⟨hm, by linarith⟩

/-- **The step of 27.1(d).** Suppose the tree bound 25.2 gives `m₁ ≤ C₂ (𝖡₂ + δ)`, where
`δ = q^{1-J} M d_L`, and that 24.6 applies with a budget
`B ≤ A (1 + |m₁| + δ)`. Then `|m₁|` and `M d_{2M}` are at most `C (𝖡₂ + δ)`, with `C`
depending only on `C₂` and the second moment. -/
theorem rejection_contraction (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hM : ∀ i, 1 ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {F C₂ A : ℝ} (hF : 0 < F) (hC₂ : 0 ≤ C₂) (hA₀ : 0 < A) {B δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (h2 : ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤ F * (S i)^2)
    (hBA : ∀ᶠ i in atTop, |B i| ≤ A * (1 + |μ i| + δ i))
    (hTree : ∀ᶠ i in atTop,
      μ i ≤ C₂ * (budgetTwo (Split.pure (s.params i) (K i)) (S i) + δ i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.lowerMissing (s.family i) (M i) / b.W 0 ≤
        μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
          (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) +
          ε * (budgetTwo b (S i) + |B i|)) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      |μ i| ≤ (2 * F + 3 + C₂) * (budgetTwo b (S i) + δ i) ∧
      (M i : ℝ) * b.reject (s.family i) (2 * M i) ≤
        2 * ((3 * F + 6 + 2 * C₂) * (budgetTwo b (S i) + δ i)) := by
  let ε := min 1 (1 / (2 * A))
  have hε : 0 < ε := by positivity
  have hεA : ε * A ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA₀.le).trans (le_of_eq ?_)
    field_simp
  have hMS : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) := hMH
  filter_upwards [h ε hε, h2, hBA, hTree, missing_mass_lower hs hc₁ hP hA hM hMS,
    basic_rates hs hc₁ hP hA (S := fun i => (M i : ℝ)) (fun i => by exact_mod_cast hM i) hMS
      one_pos, (central_scale hs hP hA).2] with i h h2 hBA hTree hmiss hR hSc
  let b := Split.pure (s.params i) (K i)
  have hα : 0 < b.α := hR.alpha
  have hw0 : 0 < b.W 0 := hSc.2.2.2.1
  let q := budgetTwo b (S i)
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hαq : b.α * (S i)^2 ≤ q := by change _ ≤ 1 + b.α * (S i)^2; linarith
  let T2 := expectation (univ : Finset (ChainOrders b)) (fun o =>
    (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2)
  have h2' : b.α * T2 ≤ F * q := by
    have h₁ := mul_le_mul_of_nonneg_left h2 hα.le
    have h₂ := mul_le_mul_of_nonneg_left hαq hF.le
    change b.α * T2 ≤ _ at h₁
    linarith
  have he : ε * (q + |B i|) ≤ q + 1 / 2 * (1 + |μ i| + δ i) := by
    have h₁ : ε * q ≤ q := mul_le_of_le_one_left (by linarith) (min_le_left _ _)
    have h₂ := mul_le_mul_of_nonneg_left hBA hε.le
    have h₃ := mul_le_mul_of_nonneg_right hεA
      (show 0 ≤ 1 + |μ i| + δ i by have := hδ i; positivity)
    linarith
  have h' : b.lowerMissing (s.family i) (M i) / b.W 0 ≤ μ i + F * q + ε * (q + |B i|) := by
    change _ ≤ μ i + b.α * T2 + ε * (q + |B i|) at h
    linarith
  obtain ⟨k₁, k₂⟩ := absorb_mean (div_nonneg (lowerMissing_nonneg _ _ _) hw0.le) hq (hδ i) hF.le
    hC₂ hTree he h'
  exact ⟨k₁, hmiss.trans (mul_le_mul_of_nonneg_left k₂ (by norm_num))⟩

end WindowShort
