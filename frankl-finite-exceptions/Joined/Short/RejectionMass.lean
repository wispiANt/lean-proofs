module

public import Joined.BoundaryDensities
public import Joined.Short.ClipRankSum
public import Joined.Short.CurvatureMean
public import Joined.TailExtension

@[expose] public section

/-! §27.1(c),(d): the rejections below the clip in (27.1), and the iteration in `L`. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ}

/-- The rank weights on a clip `M = o(1/H)` are at least half the central one. -/
theorem clip_weight_lower (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      0 < b.W 0 ∧ ∀ j : ℤ, |(j : ℝ)| ≤ M i → b.W 0 / 2 ≤ b.W j := by
  obtain ⟨C, hC, hW⟩ := clip_weight_expansion hs hc₁ hP hA hM hMH
  let c' := 2 * (1 + 1 / c₁)
  have hc' : 0 < c' := by positivity
  let Y := c' + 2 + 5 * C
  let θ := min 1 (1 / (2 * Y))
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hYθ : Y * θ ≤ 1 / 2 := by
    have hY : 0 < Y := by positivity
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hY.le).trans
      (le_of_eq ?_)
    field_simp
  have hEll := (log_odds_rate hs hP hA).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hW, hEll, cStar_bounds hs hc₁ hA, (central_scale hs hP hA).2,
    basic_rates hs hc₁ hP hA (S := fun i => (M i : ℝ)) (fun i => by exact_mod_cast hM i) hMH hθ]
    with i hW hEll hSt hSc hR
  let b := Split.pure (s.params i) (K i)
  have hw0 : 0 < b.W 0 := hSc.2.2.2.1
  refine ⟨hw0, fun j hj => ?_⟩
  have h := (hW j hj).2
  have hP₀ : 0 < b.P := hSc.2.2.1
  have hP₂ : b.P ^ 2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  have hl₀ : 0 ≤ b.ell := hSc.2.1
  let r := b.α + b.β
  have hr : 0 < r := add_pos hR.alpha hR.beta
  have hlr : b.ell ≤ 2 * r := ((div_lt_iff₀ hr).mp hEll).le
  let x := |(j : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
  have hsq : (M i : ℝ)^2 ≤ θ * b.K := hR.square_K
  have t₁ : x / b.K ≤ θ := by
    rw [div_le_iff₀ hK₀]
    have : x ≤ M i := hj
    nlinarith
  have t₂ : x^2 / b.K ≤ θ := by
    rw [div_le_iff₀ hK₀]
    exact (pow_le_pow_left₀ hx hj 2).trans hsq
  have t₃ : r * x ≤ θ := (mul_le_mul_of_nonneg_left hj hr.le).trans hR.slope
  have p₁ : 0 ≤ x / b.K := by positivity
  have p₂ : 0 ≤ x^2 / b.K := by positivity
  have p₃ : 0 ≤ r * x := by positivity
  have hprod {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ θ) (hv' : v ≤ θ) : u * v ≤ θ :=
    (mul_le_mul hu' (hv'.trans hθ₁) hv hθ.le).trans (by rw [mul_one])
  have herr : weightError b x ≤ 5 * θ := by
    have e : weightError b x = x / b.K + x^2 / b.K * (x / b.K) + r * x * (x / b.K) +
        r * x * (r * x) + r * x * (x^2 / b.K) := by
      unfold weightError; simp only [r]; field_simp
    rw [e]
    linarith [hprod p₂ p₁ t₂ t₁, hprod p₃ p₁ t₃ t₁, hprod p₃ p₃ t₃ t₃, hprod p₃ p₂ t₃ t₂]
  have hu : b.cStar * (j : ℝ)^2 / (2 * b.P^2) ≤ c' * θ := by
    have e : b.cStar * (j : ℝ)^2 / (2 * b.P^2) = b.cStar / 2 * (x^2 / b.K) := by
      rw [hP₂, ← sq_abs (j : ℝ)]; field_simp; rfl
    rw [e]
    have h₁ : b.cStar ≤ c' := hSt.2
    have h₀ : 0 ≤ b.cStar := hSt.1
    exact mul_le_mul (by linarith) t₂ p₂ hc'.le
  have hexp := Real.add_one_le_exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2)))
  have hlj : -(2 * θ) ≤ b.ell * j := by
    have h₁ : |b.ell * (j : ℝ)| ≤ 2 * θ := by
      rw [abs_mul, abs_of_nonneg hl₀]
      have := mul_le_mul_of_nonneg_right hlr hx
      change b.ell * x ≤ _
      linarith
    exact (abs_le.mp h₁).1
  have h₂ := (abs_le.mp h).1
  have h₃ := mul_le_mul_of_nonneg_left herr hC.le
  have h₄ : 1 / 2 ≤ b.W j / b.W 0 := by
    change -(C * weightError b x) ≤ _ at h₂
    dsimp only [Y] at hYθ
    linarith
  rw [le_div_iff₀ hw0] at h₄
  linarith

/-- The rejections at offsets `-M, …, -2M` have mass at least `M W₀ d_{2M} / 2`. -/
theorem missing_mass_lower (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      (M i : ℝ) * b.reject (s.family i) (2 * M i) ≤
        2 * (b.lowerMissing (s.family i) (M i) / b.W 0) := by
  have h2 : Tendsto (fun i => ((2 * M i : ℕ) : ℝ) * (Split.pure (s.params i) (K i)).H)
      atTop (𝓝 0) := by
    simpa [mul_assoc] using hMH.const_mul 2
  have hM2 (i : ℕ) : 1 ≤ 2 * M i := by have := hM i; omega
  filter_upwards [clip_weight_lower hs hc₁ hP hA hM2 h2, clip_feasible hs hc₁ hP hA hM2 h2,
    slab_scales hs hc₁ hP hA (S := fun i => ((2 * M i : ℕ) : ℝ))
      (Eventually.of_forall fun i => by exact_mod_cast hM2 i) h2 (τ := 1) (B := 1) (G := 1)
      one_pos one_pos le_rfl] with i ⟨hw0, hW⟩ ⟨hm, hKd, _, hF⟩ hsc
  let b := Split.pure (s.params i) (K i)
  let D := s.family i
  obtain ⟨_, _, hK, hg, hKm, _⟩ := hsc
  change 1 * ((2 * M i : ℕ) : ℝ)^2 ≤ b.K at hK
  change 1 * ((2 * M i : ℕ) : ℝ)^2 ≤ b.g at hg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  have h₁ : (1 : ℝ) ≤ ((2 * M i : ℕ) : ℝ) := by exact_mod_cast hM2 i
  have h₂ : ((2 * M i : ℕ) : ℝ) ≤ ((2 * M i : ℕ) : ℝ)^2 := by nlinarith
  have hMK : 2 * M i ≤ b.K := by
    exact_mod_cast (show ((2 * M i : ℕ) : ℝ) ≤ b.K by linarith)
  have hKm' : b.K ≤ b.m := by
    have : 2 * b.K ≤ b.m := by exact_mod_cast hKm
    omega
  have hg' : 0 < b.g := by exact_mod_cast (show (0 : ℝ) < b.g by linarith)
  have hne : (b.rank (-((2 * M i : ℕ) : ℤ))).Nonempty := by
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hF (-((2 * M i : ℕ) : ℤ)) (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)])
    exact rank_nonempty_of_bounds hm hKd f₁ f₂ f₃ f₄
  have hrj (l : ℕ) : 0 ≤ b.reject D l := by unfold Split.reject; positivity
  have hsum : ((M i : ℝ) + 1) * (b.W 0 / 2 * b.reject D (2 * M i)) ≤ b.lowerMissing D (M i) := by
    have hc : ((Icc (M i) (2 * M i)).card : ℝ) = (M i : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have : 2 * M i + 1 - M i = M i + 1 := by omega
      rw [this]; push_cast; rfl
    rw [lowerMissing_eq_sum_rank_mass, ← hc, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right hMK) fun l _ _ => mul_nonneg (by unfold Split.W; positivity) (hrj l))
    obtain ⟨_, hl₂⟩ := mem_Icc.mp hl
    refine mul_le_mul (hW (-(l : ℤ)) ?_) (negative_rejection_antitone b D
      (hs.1 i).2.2.2.2.1 hm hKd hKm' hg' hl₂ hne) (hrj _) (by unfold Split.W; positivity)
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hl₂
  change (M i : ℝ) * b.reject D (2 * M i) ≤ 2 * (b.lowerMissing D (M i) / b.W 0)
  rw [mul_div_assoc', le_div_iff₀ hw0]
  have := mul_nonneg hw0.le (hrj (2 * M i))
  nlinarith

/-- **The iteration of 27.1(d).** `x_{k+1} ≤ C 𝖡 + θ x_k` with `θ ≤ 1/2`. -/
theorem iterate_contraction {x : ℕ → ℝ} {C B θ : ℝ} (hCB : 0 ≤ C * B) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1 / 2) (n : ℕ) (h : ∀ k < n, x (k + 1) ≤ C * B + θ * x k) :
    x n ≤ 2 * (C * B) + θ^n * x 0 := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h₁ := ih fun k hk => h k (by omega)
    have h₂ := h n (by omega)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hθ
    have h₄ : θ * (2 * (C * B)) ≤ 1 / 2 * (2 * (C * B)) :=
      mul_le_mul_of_nonneg_right hθ' (by linarith)
    calc x (n + 1) ≤ C * B + θ * (2 * (C * B) + θ^n * x 0) := h₂.trans (by linarith)
      _ = C * B + θ * (2 * (C * B)) + θ^(n+1) * x 0 := by ring
      _ ≤ _ := by linarith

/-- An estimate which holds eventually along every admissible sequence `L` holds eventually
for all admissible values at once. This is the uniformity over the interval of `L` in 27.1. -/
theorem eventually_uniform {A : ℕ → ℕ → Prop} {E : ℕ → ℕ → Prop}
    (hA : ∀ i, ∃ l, A i l) (h : ∀ L : ℕ → ℕ, (∀ i, A i (L i)) → ∀ᶠ i in atTop, E i (L i)) :
    ∀ᶠ i in atTop, ∀ l, A i l → E i l := by
  classical
  have hc (i : ℕ) : ∃ l, A i l ∧ ((∃ k, A i k ∧ ¬ E i k) → ¬ E i l) := by
    by_cases hb : ∃ k, A i k ∧ ¬ E i k
    · obtain ⟨k, h₁, h₂⟩ := hb
      exact ⟨k, h₁, fun _ => h₂⟩
    · obtain ⟨l, hl⟩ := hA i
      exact ⟨l, hl, fun h => absurd h hb⟩
  choose L h₁ h₂ using hc
  filter_upwards [h L h₁] with i hi l hl
  by_contra hn
  exact h₂ i ⟨l, hl, hn⟩ hi

end WindowShort
