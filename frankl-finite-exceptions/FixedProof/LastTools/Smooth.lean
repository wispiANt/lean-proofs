module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Moments
public import Joined.LastTools.PosPart
public import Joined.LastTools.Slice
public import Joined.LastTools.SliceNormal
public import Joined.LastTools.SlicePair
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.LastTools.GaussInt
public import Joined.LastTools.SlicePos

@[expose] public section

/-!
# Normal approximation for smooth tests (Lemma 21 (a))

The normal variable is reached by the rotation `cos θ · W + sin θ · σ Z`.
-/

open Finset MeasureTheory

set_option linter.unusedSectionVars false

namespace LastTools

lemma integral_sq_gau : ∫ z, z * z ∂gau = 1 := by
  rw [gau_ibp (h := fun z => z) (h' := fun _ => 1) (fun x => hasDerivAt_id x) continuous_const
    (K := 1) zero_le_one (n := 0) (fun x => by simp)]
  simp

lemma integrable_sq_gau : Integrable (fun z : ℝ => z * z) gau :=
  integrable_growth (by fun_prop) (K := 1) (n := 2) fun z => by
    rw [abs_mul]; nlinarith [abs_nonneg z]

section

variable {Ω : Type*} {s : Finset Ω} {p W W' V : Ω → ℝ} {lam : ℝ}

/-- The integrand of the derivative along the rotation. -/
lemma ExPair.rotate_bound (h : ExPair s p W W' V lam) {g1 g2 : ℝ → ℝ}
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {A₀ A₁ B : ℝ}
    (hA0 : 0 ≤ A₀) (hB : 0 ≤ B) (hL : ∀ x y, |g2 x - g2 y| ≤ B * |x - y|)
    (hA : ∀ x, |g2 x| ≤ A₁ + A₀ * |x|) (hA1 : 0 ≤ A₁) {σ T D D1 : ℝ} (hσ : 0 ≤ σ)
    (hT : ∑ ω ∈ s, p ω * |W ω - W' ω| ^ 3 ≤ 2 * lam * T)
    (hD0 : 0 ≤ D) (hD : ∑ ω ∈ s, p ω * |V ω - σ ^ 2| ≤ D)
    (hD1 : ∑ ω ∈ s, p ω * (|V ω - σ ^ 2| * |W ω|) ≤ D1) {a b : ℝ} (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1)
    (z : ℝ) :
    ‖∑ ω ∈ s, p ω * (-b * (W ω * g1 (a * W ω + b * σ * z)) +
      a * b * σ ^ 2 * g2 (a * W ω + b * σ * z))‖ ≤
      B / 2 * T + (A₁ * D + A₀ * D1) + A₀ * σ * D * ((1 + z * z) / 2) := by
  have hf : ∀ x, HasDerivAt (fun w => g1 (a * w + b * σ * z)) (a * g2 (a * x + b * σ * z)) x := by
    intro x
    have h1 : HasDerivAt (fun w => a * w + b * σ * z) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const (b * σ * z)
    have := (hg1 (a * x + b * σ * z)).comp x h1
    exact this.congr_deriv (mul_comm _ _)
  have hLip : ∀ x y, |a * g2 (a * x + b * σ * z) - a * g2 (a * y + b * σ * z)| ≤ B * |x - y| := by
    intro x y
    rw [← mul_sub, abs_mul]
    have h1 := hL (a * x + b * σ * z) (a * y + b * σ * z)
    rw [show a * x + b * σ * z - (a * y + b * σ * z) = a * (x - y) by ring, abs_mul] at h1
    have h2 : B * (|a| * |x - y|) ≤ B * |x - y| := by
      have := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (x - y)); rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this hB
    have h3 := mul_le_mul ha1 (h1.trans h2) (abs_nonneg _) zero_le_one
    rwa [one_mul] at h3
  have h1 := h.smooth hf hLip hB hT
  have h2 : |∑ ω ∈ s, p ω * ((V ω - σ ^ 2) * g2 (a * W ω + b * σ * z))| ≤
      A₁ * D + A₀ * D1 + A₀ * σ * D * ((1 + z * z) / 2) := by
    have hz : |z| ≤ (1 + z * z) / 2 := by
      have := sq_nonneg (|z| - 1); have := abs_mul_abs_self z; nlinarith
    calc _ ≤ ∑ ω ∈ s, ((A₁ + A₀ * σ * |z|) * (p ω * |V ω - σ ^ 2|) +
          A₀ * (p ω * (|V ω - σ ^ 2| * |W ω|))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω hω => ?_)
          have hp := h.nonneg ω hω
          rw [abs_mul, abs_mul, abs_of_nonneg hp]
          have h3 : |g2 (a * W ω + b * σ * z)| ≤ A₁ + A₀ * (|W ω| + σ * |z|) := by
            refine (hA _).trans ?_
            have : |a * W ω + b * σ * z| ≤ |W ω| + σ * |z| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ]
              have := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (W ω))
              have := mul_le_mul_of_nonneg_right hb1 (mul_nonneg hσ (abs_nonneg z))
              linarith
            linarith [mul_le_mul_of_nonneg_left this hA0]
          have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hp (abs_nonneg (V ω - σ ^ 2)))
          linarith
      _ ≤ (A₁ + A₀ * σ * |z|) * D + A₀ * D1 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]; gcongr
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ A₀ * σ * D); linarith
  have e : ∑ ω ∈ s, p ω * (-b * (W ω * g1 (a * W ω + b * σ * z)) +
      a * b * σ ^ 2 * g2 (a * W ω + b * σ * z)) =
      -b * (∑ ω ∈ s, p ω * (W ω * g1 (a * W ω + b * σ * z)) -
        ∑ ω ∈ s, p ω * (V ω * (a * g2 (a * W ω + b * σ * z)))) -
      (a * b) * ∑ ω ∈ s, p ω * ((V ω - σ ^ 2) * g2 (a * W ω + b * σ * z)) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  have h5 := mul_le_mul hb1 h1 (abs_nonneg _) zero_le_one
  have hab : |a * b| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have h6 := mul_le_mul hab h2 (abs_nonneg _) zero_le_one
  linarith

/-- Normal approximation for smooth tests from an exchangeable pair. -/
theorem ExPair.interp (h : ExPair s p W W' V lam) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {A₀ A₁ B : ℝ}
    (hA0 : 0 ≤ A₀) (hA1 : 0 ≤ A₁) (hB : 0 ≤ B) (hL : ∀ x y, |g2 x - g2 y| ≤ B * |x - y|)
    (hA : ∀ x, |g2 x| ≤ A₁ + A₀ * |x|) {σ T D D1 : ℝ} (hσ : 0 ≤ σ)
    (hT0 : 0 ≤ T) (hT : ∑ ω ∈ s, p ω * |W ω - W' ω| ^ 3 ≤ 2 * lam * T)
    (hD : ∑ ω ∈ s, p ω * |V ω - σ ^ 2| ≤ D) (hD1 : ∑ ω ∈ s, p ω * (|V ω - σ ^ 2| * |W ω|) ≤ D1) :
    |∑ ω ∈ s, p ω * g (W ω) - ∫ z, g (σ * z) ∂gau| ≤
      1.6 * (B / 2 * T + (A₁ + A₀ * σ) * D + A₀ * D1) := by
  have hD0 : 0 ≤ D := (sum_nonneg fun ω hω => mul_nonneg (h.nonneg ω hω) (abs_nonneg _)).trans hD
  have hD10 : 0 ≤ D1 := (sum_nonneg fun ω hω => mul_nonneg (h.nonneg ω hω)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hD1
  have hc2 : Continuous g2 := by
    refine LipschitzWith.continuous (K := ⟨B, hB⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y
  have hc1 : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have b2 : ∀ x, |g2 x| ≤ (A₁ + A₀) * (1 + |x|) ^ 1 := fun x => by
    have := hA x; nlinarith [mul_nonneg hA1 (abs_nonneg x)]
  have hK : 0 ≤ A₁ + A₀ := by positivity
  have b1 := growth_of_deriv hg1 hK b2
  set K1 : ℝ := |g1 0| + (A₁ + A₀) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set G : ℝ → ℝ := fun t => ∑ ω ∈ s, p ω *
    ∫ z, g (Real.cos t * W ω + Real.sin t * σ * z) ∂gau with hG
  have hG' : ∀ t, HasDerivAt G (∑ ω ∈ s, p ω *
      ∫ z, g1 (Real.cos t * W ω + Real.sin t * σ * z) *
        (-Real.sin t * W ω + Real.cos t * σ * z) ∂gau) t := fun t =>
    HasDerivAt.fun_sum fun ω _ => (hasDerivAt_interp hg hc1 hK10 b1 (W ω) σ t).const_mul (p ω)
  have hbd : ∀ t, |∑ ω ∈ s, p ω *
      ∫ z, g1 (Real.cos t * W ω + Real.sin t * σ * z) *
        (-Real.sin t * W ω + Real.cos t * σ * z) ∂gau| ≤
        B / 2 * T + (A₁ + A₀ * σ) * D + A₀ * D1 := by
    intro t
    set a := Real.cos t with ha
    set b := Real.sin t with hb
    have ha1 : |a| ≤ 1 := Real.abs_cos_le_one t
    have hb1 : |b| ≤ 1 := Real.abs_sin_le_one t
    have e1 : ∀ w, Integrable (fun z => -b * (w * g1 (a * w + b * σ * z)) +
          a * b * σ ^ 2 * g2 (a * w + b * σ * z)) gau ∧
        ∫ z, g1 (a * w + b * σ * z) * (-b * w + a * σ * z) ∂gau =
        ∫ z, (-b * (w * g1 (a * w + b * σ * z)) + a * b * σ ^ 2 * g2 (a * w + b * σ * z)) ∂gau := by
      intro w
      have := gau_ibp_affine hg1 hc2 hK b2 (a * w) (b * σ) (-b * w) (a * σ)
      have e : ∀ z, -b * w * g1 (a * w + b * σ * z) + a * σ * (b * σ) * g2 (a * w + b * σ * z) =
          -b * (w * g1 (a * w + b * σ * z)) + a * b * σ ^ 2 * g2 (a * w + b * σ * z) :=
        fun z => by ring
      simpa only [e] using this
    rw [sum_congr rfl fun ω _ => by rw [(e1 (W ω)).2, ← integral_const_mul],
      ← integral_finsetSum _ fun ω _ => (e1 (W ω)).1.const_mul _]
    have ptw := h.rotate_bound hg1 hA0 hB hL hA hA1 hσ hT hD0 hD hD1 ha1 hb1
    have i1 : Integrable (fun z : ℝ => 1 + z * z) gau := (integrable_const _).add integrable_sq_gau
    have i2 : Integrable (fun z : ℝ => A₀ * σ * D * ((1 + z * z) / 2)) gau :=
      (i1.div_const 2).const_mul _
    refine (norm_integral_le_of_norm_le ((integrable_const _).add i2)
      (Filter.Eventually.of_forall ptw)).trans_eq ?_
    have e2 : ∫ z : ℝ, (1 + z * z) ∂gau = 2 := by
      rw [integral_add (integrable_const _) integrable_sq_gau, integral_sq_gau]; norm_num
    rw [integral_add' (integrable_const _) i2, integral_const_mul, integral_div, e2]
    simp; ring
  have h0 : G 0 = ∑ ω ∈ s, p ω * g (W ω) := by simp [hG]
  have h1 : G (Real.pi / 2) = ∫ z, g (σ * z) ∂gau := by
    simp only [hG, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]
    rw [← sum_mul, h.sum_one, one_mul]
  set E : ℝ := B / 2 * T + (A₁ + A₀ * σ) * D + A₀ * D1 with hE
  have hE0 : 0 ≤ E := by positivity
  have hmv := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hG' t).hasDerivWithinAt) (fun t _ => hbd t) (Set.mem_univ (Real.pi / 2))
    (Set.mem_univ 0)
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg,
    abs_of_pos (by positivity : 0 < Real.pi / 2)] at hmv
  refine hmv.trans ?_
  have := Real.pi_lt_d2
  nlinarith

end

variable {α : Type*} [DecidableEq α] {M : Finset α} {k : ℕ}

lemma smean_cs (k : ℕ) (F G : Finset α → ℝ) : smean M k (fun X => |F X| * |G X|) ≤
    √(smean M k fun X => F X ^ 2) * √(smean M k fun X => G X ^ 2) := by
  rw [← Real.sqrt_mul (smean_nonneg fun _ _ _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [smean_eq, smean_eq, smean_eq, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have := sum_mul_sq_le_sq_mul_sq (M.powersetCard k) (fun X => |F X|) (fun X => |G X|)
  simpa only [sq_abs] using this

/-- **Lemma 21 (a)** (smooth tests). `g` is twice differentiable, `g''` is Lipschitz with constant `B` and
`|g''(x)| ≤ A₁ + A₀ |x|`. The normal variable `σ Z` has the variance `σ² = vfac M k * ‖c‖²` of `c(X)`. -/
theorem slice_smooth (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {A₀ A₁ B : ℝ}
    (hA0 : 0 ≤ A₀) (hA1 : 0 ≤ A₁) (hB : 0 ≤ B) (hL : ∀ x y, |g2 x - g2 y| ≤ B * |x - y|)
    (hA : ∀ x, |g2 x| ≤ A₁ + A₀ * |x|) :
    |smean M k (fun X => g (∑ x ∈ X, c x)) - ∫ z, g (√(vfac M k * ∑ x ∈ M, c x ^ 2) * z) ∂gau| ≤
      8 * (A₁ + A₀ * √(∑ x ∈ M, c x ^ 2)) *
        (√(∑ x ∈ M, c x ^ 4) + (∑ x ∈ M, c x ^ 2) / M.card) + 4 * B * ∑ x ∈ M, |c x| ^ 3 := by
  set N2 : ℝ := ∑ x ∈ M, c x ^ 2 with hN2
  set C4 : ℝ := ∑ x ∈ M, c x ^ 4
  set C3 : ℝ := ∑ x ∈ M, |c x| ^ 3 with hC3
  have hN0 : 0 ≤ N2 := sum_nonneg fun _ _ => sq_nonneg _
  have hC3' : 0 ≤ C3 := sum_nonneg fun _ _ => by positivity
  have hRHS : 0 ≤ 8 * (A₁ + A₀ * √N2) * (√C4 + N2 / M.card) + 4 * B * C3 := by positivity
  have triv : vfac M k = 0 → (∀ X ⊆ M, X.card = k → ∑ x ∈ X, c x = 0) →
      |smean M k (fun X => g (∑ x ∈ X, c x)) - ∫ z, g (√(vfac M k * N2) * z) ∂gau| ≤
        8 * (A₁ + A₀ * √N2) * (√C4 + N2 / M.card) + 4 * B * C3 := by
    intro h1 h2
    have : smean M k (fun X => g (∑ x ∈ X, c x)) = g 0 :=
      (smean_congr fun X hX hXk => by rw [h2 X hX hXk]).trans (smean_const hk (g 0))
    rw [this, h1]; simpa using hRHS
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact triv (by simp [vfac]) fun X _ hX => by rw [card_eq_zero.1 hX, sum_empty]
  rcases hk.eq_or_lt with h | hk
  · exact triv (by simp [vfac, h]) fun X hX hXk => by
      rw [eq_of_subset_of_card_le hX (by omega), hc]
  have hv := vfac_pos hk0 hk
  have hv2 := vfac_le hk0 hk
  set v := vfac M k with hvd
  set σ : ℝ := √(v * N2) with hσ
  have hσ2 : σ ^ 2 = v * N2 := Real.sq_sqrt (by positivity)
  have hσ' : σ = √v * √N2 := Real.sqrt_mul hv.le _
  have hsv : √v ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hp := exPair hk0 hk hc 1
  have hT := sum_trip_cube hk0 hk c one_pos
  have hD := smean_abs_sV_sub hk0 hk hc
  set D : ℝ := √v * (√C4 + 4 * (N2 / M.card)) with hDd
  have hD0 : 0 ≤ D := by positivity
  have hD1 : smean M k (fun X => |sV M k c X - v * N2| * |∑ x ∈ X, c x|) ≤ D * σ := by
    refine (smean_cs k _ _).trans ?_
    rw [smean_sq' hk.le hc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨hD0, (smean_sV_sub_sq hk0 hk hc).trans ?_⟩
    rw [hDd, mul_pow, Real.sq_sqrt hv.le]
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    have h4 : 0 ≤ C4 := sum_nonneg fun _ _ => by positivity
    have h5 := Real.sq_sqrt h4
    have h6 : 0 ≤ √C4 * (N2 / M.card) := by positivity
    change 1 / 2 * C4 + 12 * (N2 / M.card) ^ 2 ≤ _
    nlinarith [sq_nonneg (N2 / M.card)]
  have key := hp.interp (g := g) hg hg1 hA0 hA1 hB hL hA (σ := σ) (T := 4 * v * C3 / 1 ^ 3)
    (D := D) (D1 := D * σ) (Real.sqrt_nonneg _) (by positivity) hT ?_ ?_
  · rw [sum_trip_fst hk0 hk (fun X => g ((∑ x ∈ X, c x) / 1))] at key
    simp only [div_one] at key
    refine key.trans ?_
    set n := √N2 with hn
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have hr0 : 0 ≤ √C4 := Real.sqrt_nonneg _
    have hq0 : 0 ≤ N2 / M.card := by positivity
    have hσn : σ ≤ 3 / 4 * n := by rw [hσ']; exact mul_le_mul_of_nonneg_right hsv hn0
    have hDn : D ≤ 3 * (√C4 + N2 / M.card) := by
      rw [hDd]
      calc _ ≤ 3 / 4 * (√C4 + 4 * (N2 / M.card)) := mul_le_mul_of_nonneg_right hsv (by positivity)
        _ ≤ _ := by linarith
    have h1 : (A₁ + 2 * (A₀ * σ)) * D ≤ (A₁ + 2 * (A₀ * (3 / 4 * n))) * (3 * (√C4 + N2 / M.card)) := by
      gcongr
    have h2 : B / 2 * (4 * v * C3 / 1 ^ 3) ≤ B * C3 := by
      have := mul_le_mul_of_nonneg_right hv2 (mul_nonneg hB hC3')
      norm_num; linarith
    have h3 : 0 ≤ A₁ * (√C4 + N2 / M.card) := by positivity
    have h4 : 0 ≤ A₀ * n * (√C4 + N2 / M.card) := by positivity
    have h5 : 0 ≤ B * C3 := by positivity
    linarith
  · rw [sum_trip_fst hk0 hk (fun X => |sV M k c X / 1 ^ 2 - σ ^ 2|), hσ2]
    simpa using hD
  · rw [sum_trip_fst hk0 hk (fun X => |sV M k c X / 1 ^ 2 - σ ^ 2| * |(∑ x ∈ X, c x) / 1|), hσ2]
    simpa using hD1

end LastTools
