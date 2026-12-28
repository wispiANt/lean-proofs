module

public import Joined.Short.FamilyTests
public import Joined.Tree.CurvatureIdentity

@[expose] public section

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

theorem psi_eq_originPrimitive (γ t : ℝ) :
    psi γ t = WindowTree.originPrimitive (WindowTree.curvaturePhi γ) t := by
  unfold psi WindowTree.originPrimitive WindowTree.curvaturePhi
  rw [one_add_one_eq_two]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change Real.exp _ = Real.exp _
  congr 1; ring

/-- The cutoff of the family as a sequence in setting (T). -/
noncomputable def cutoffSequence (s : Sequence) (K M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : PairCutoffSequence where
  s := s
  K := K
  M := M
  L i := L i
  tests i := familyTests (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i)
  mean := μ
  coeff := c

theorem cutoffSequence_gaussian (i : ℕ) :
    let b := Split.pure (s.params i) (K i)
    ((cutoffSequence s K M L μ c).tests i).average (fun o u =>
      WindowTree.originPrimitive (WindowTree.curvaturePhi b.cStar)
        (((cutoffSequence s K M L μ c).tests i).cutoff o u / b.P)) =
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        psi b.cStar ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) / b.P)) := by
  intro b
  simp only [psi_eq_originPrimitive]
  exact familyTests_average_cutoff (b := b) (D := s.family i) (M := M i) (L := L i)
    fun _ t => WindowTree.originPrimitive (WindowTree.curvaturePhi b.cStar) ((t : ℝ) / b.P)

/-- A clip `M = o(P)` with `α + β = o(1/P)` satisfies `M H → 0`. -/
theorem clip_scale (hs : s.Base) (hP : PureWidths s K) (hA : AssumptionA s K c₁)
    (hMP : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P)
    (hρ : LittleO (fun i => let b := Split.pure (s.params i) (K i); b.α + b.β)
      fun i => 1 / (Split.pure (s.params i) (K i)).P) :
    Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) := by
  have hEll := (log_odds_rate hs hP hA).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let θ := min 1 (ε / 4)
  have hθ : 0 < θ := by positivity
  filter_upwards [hMP θ hθ, hρ 1 one_pos, hEll, (central_scale hs hP hA).2,
    pure_width_rates_pos hs hP] with i hM hρ hEll hSc hr
  let b := Split.pure (s.params i) (K i)
  have hP₀ : 0 < b.P := hSc.2.2.1
  have hα : 0 < b.α := hr.1
  have hβ : 0 < b.β := hr.2
  have h₀ : 0 < b.α + b.β := add_pos hα hβ
  change |(M i : ℝ)| ≤ θ * |b.P| at hM
  change |b.α + b.β| ≤ 1 * |1 / b.P| at hρ
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hP₀] at hM
  rw [abs_of_pos h₀, abs_of_pos (by positivity), one_mul] at hρ
  have hl : b.ell ≤ 2 * (b.α + b.β) := ((div_lt_iff₀ h₀).mp hEll).le
  have hH : b.H ≤ 3 / b.P := by
    have : b.H = b.ell + 1 / b.P := rfl
    have e : 3 / b.P = 2 * (1 / b.P) + 1 / b.P := by ring
    rw [this, e]; linarith
  have hH₀ : 0 < b.H := hSc.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hH₀.le)]
  calc
    _ ≤ θ * b.P * (3 / b.P) := mul_le_mul hM hH hH₀.le (by positivity)
    _ = 3 * θ := by field_simp
    _ < ε := by linarith [min_le_right 1 (ε / 4)]

/-- **§27.1(b), (c).** For the linear projection `μ + ∑ c` of the cutoff,
`m₁ ≥ -α E T² - o(𝖡₂)`. The budget `B` is `𝖣₁`, up to a constant. -/
theorem clip_mean_lower (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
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
    (hMK : LittleO (fun i => (M i : ℝ)^2 / K i) B) (hBM : BigO B fun i => (M i : ℝ))
    (hB₂ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      |B i| ≤ C * budgetTwo (Split.pure (s.params i) (K i)) (S i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) + ε * budgetTwo b (S i) := by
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
  obtain ⟨C, hC, hB₂⟩ := hB₂
  have hcurv := WindowTree.curvature_identity c₁ hc₁ (cutoffSequence s K M L μ c) B hValid hProj
    hB hQ hMK hBM hρ (ε / (2 * C)) (by positivity)
  filter_upwards [hcurv, hB₂, clip_rank_sum hs hc₁ hP hA hS hSH hM hLM hMH h4 hU (ε / 2)
    (by positivity)] with i h₁ h₂ h₃
  let b := Split.pure (s.params i) (K i)
  have h₁' : |b.P * ((cutoffSequence s K M L μ c).tests i).average (fun o u =>
      WindowTree.originPrimitive (WindowTree.curvaturePhi b.cStar)
        (((cutoffSequence s K M L μ c).tests i).cutoff o u / b.P)) - μ i| ≤
      ε / (2 * C) * |B i| := h₁
  rw [cutoffSequence_gaussian i] at h₁'
  have h₄ := (le_abs_self _).trans h₁'
  have h₅ : ε / (2 * C) * |B i| ≤ ε / 2 * budgetTwo b (S i) := by
    have h₂' : |B i| ≤ C * budgetTwo b (S i) := h₂
    refine (mul_le_mul_of_nonneg_left h₂' (by positivity)).trans (le_of_eq ?_)
    generalize budgetTwo b (S i) = q
    field_simp
  dsimp only at h₃ ⊢
  linarith

end WindowShort
