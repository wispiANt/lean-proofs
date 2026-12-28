module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FixedProof.Scores.SplitA
public import FixedProof.Scores.SmoothB

@[expose] public section

/-! # Proposition 47, step (ii): the smooth cut-off -/

open Finset
namespace Last.Sc

/-- a smooth cut-off with its two derivatives -/
structure Cutf (k k1 k2 : ℝ → ℝ) (C : ℝ) : Prop where
  C1 : 1 ≤ C
  d1 : ∀ x, HasDerivAt k (k1 x) x
  d2 : ∀ x, HasDerivAt k1 (k2 x) x
  one : ∀ x, |x| ≤ 1 → k x = 1
  mem : ∀ x, 0 ≤ k x ∧ k x ≤ 1
  z0 : ∀ x, 2 ≤ |x| → k x = 0
  z1 : ∀ x, 2 ≤ |x| → k1 x = 0
  z2 : ∀ x, 2 ≤ |x| → k2 x = 0
  b1 : ∀ x, |k1 x| ≤ C
  b2 : ∀ x, |k2 x| ≤ C
  l0 : ∀ x y, |k x - k y| ≤ C * |x - y|
  l1 : ∀ x y, |k1 x - k1 y| ≤ C * |x - y|
  l2 : ∀ x y, |k2 x - k2 y| ≤ C * |x - y|

theorem exists_cutf : ∃ (k k1 k2 : ℝ → ℝ) (C : ℝ), Cutf k k1 k2 C := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have c0 : ContDiff ℝ 4 f := f.contDiff
  have s0 : HasCompactSupport f := f.hasCompactSupport
  have c1 : ContDiff ℝ 3 (deriv f) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (3 + 1) f by exact_mod_cast c0)).2.2
  have c2 : ContDiff ℝ 2 (deriv (deriv f)) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) (deriv f) by exact_mod_cast c1)).2.2
  have s1 := s0.deriv
  have s2 := s1.deriv
  obtain ⟨L0, l0⟩ := c0.lipschitzWith_of_hasCompactSupport s0 (by norm_num)
  obtain ⟨L1, l1⟩ := c1.lipschitzWith_of_hasCompactSupport s1 (by norm_num)
  obtain ⟨L2, l2⟩ := c2.lipschitzWith_of_hasCompactSupport s2 (by norm_num)
  obtain ⟨B1, b1⟩ := s1.exists_bound_of_continuous c1.continuous
  obtain ⟨B2, b2⟩ := s2.exists_bound_of_continuous c2.continuous
  have zz : ∀ x : ℝ, 2 ≤ |x| → f x = 0 := fun x hx => f.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  -- the derivatives vanish off the support, up to the boundary by continuity
  have van : ∀ g : ℝ → ℝ, Continuous (deriv g) → (∀ x : ℝ, 2 ≤ |x| → g x = 0) → ∀ x : ℝ, 2 ≤ |x| → deriv g x = 0 := by
    intro g hc hz
    have op : ∀ x : ℝ, 2 < |x| → deriv g x = 0 := fun x hx => by
      have : g =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (show x ∈ {x : ℝ | 2 < |x|} from hx)] with y hy
        exact hz y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    intro x hx
    have cl : x ∈ closure {x : ℝ | 2 < |x|} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have x0 : 0 < |x| := by linarith
      refine ⟨x * (1 + ε / (2 * |x|)), ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + ε / (2 * |x|))]
        have : |x| * (1 + ε / (2 * |x|)) = |x| + ε / 2 := by field_simp
        rw [this]; linarith
      · rw [Real.dist_eq, show x - x * (1 + ε / (2 * |x|)) = -(x * (ε / (2 * |x|))) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε / (2 * |x|))]
        have : |x| * (ε / (2 * |x|)) = ε / 2 := by field_simp
        rw [this]; linarith
    exact closure_minimal (t := {x | deriv g x = 0}) (fun y hy => op y hy) (isClosed_eq hc continuous_const) cl
  have z1 := van f c1.continuous zz
  have z2 := van (deriv f) c2.continuous z1
  have lp : ∀ {g : ℝ → ℝ} {l : NNReal}, LipschitzWith l g → ∀ C : ℝ, (l : ℝ) ≤ C → ∀ x y, |g x - g y| ≤ C * |x - y| := fun {g l} h C hC x y => by
    have := h.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by gcongr)
  have p0 := L0.coe_nonneg; have p1 := L1.coe_nonneg; have p2 := L2.coe_nonneg
  have q1 := abs_nonneg B1; have q2 := abs_nonneg B2
  refine ⟨f, deriv f, deriv (deriv f), 1 + L0 + L1 + L2 + |B1| + |B2|, by linarith, fun x => (c0.differentiable (by norm_num) x).hasDerivAt,
    fun x => (c1.differentiable (by norm_num) x).hasDerivAt, fun x hx => f.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx), fun x => ⟨f.nonneg, f.le_one⟩, zz, z1, z2,
    fun x => ?_, fun x => ?_, lp l0 _ (by linarith), lp l1 _ (by linarith), lp l2 _ (by linarith)⟩
  · have := b1 x; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B1]
  · have := b2 x; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B2]

/-- products with a function supported in `[-2, 2]` -/
theorem prod_lip {f k : ℝ → ℝ} {H Λ K₀ K₁ : ℝ} (hΛ : 0 ≤ Λ) (h0 : ∀ x, |x| ≤ 2 → |f x| ≤ H) (h1 : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |f x - f y| ≤ Λ * |x - y|)
    (k0 : ∀ x, |k x| ≤ K₀) (k1 : ∀ x y, |k x - k y| ≤ K₁ * |x - y|) (kz : ∀ x, 2 ≤ |x| → k x = 0) (x y : ℝ) :
    |f x * k x - f y * k y| ≤ (H * K₁ + Λ * K₀) * |x - y| := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (h0 0 (by simp))
  have K0 : 0 ≤ K₀ := (abs_nonneg _).trans (k0 0)
  have c := abs_nonneg (x - y)
  have one : ∀ x y, |x| ≤ 2 → 2 ≤ |y| → |f x * k x - f y * k y| ≤ (H * K₁ + Λ * K₀) * |x - y| := fun x y hx hy => by
    rw [kz y hy, mul_zero, ← mul_zero (f x), ← kz y hy, ← mul_sub, abs_mul]
    have := mul_le_mul (h0 x hx) (k1 x y) (abs_nonneg _) H0
    have : 0 ≤ Λ * K₀ * |x - y| := by positivity
    linarith
  rcases le_total |x| 2 with hx | hx <;> rcases le_total |y| 2 with hy | hy
  · rw [show f x * k x - f y * k y = f x * (k x - k y) + (f x - f y) * k y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (h0 x hx) (k1 x y) (abs_nonneg _) H0
    have b := mul_le_mul (h1 x y hx hy) (k0 y) (abs_nonneg _) (by positivity)
    linarith
  · exact one x y hx hy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact one y x hy hx
  · rw [kz x hx, kz y hy]; simp only [mul_zero, sub_zero, abs_zero]
    have : 0 ≤ K₁ * |x - y| := (abs_nonneg _).trans (k1 x y)
    have : 0 ≤ H * (K₁ * |x - y|) := mul_nonneg H0 this
    have : 0 ≤ Λ * K₀ * |x - y| := by positivity
    linarith

end Last.Sc
