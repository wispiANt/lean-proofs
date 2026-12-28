module

public import Joined.OverlapLift

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem uniform_rank_weight_nonneg (m k : ℕ) (X : Finset (Fin m)) :
    0 ≤ uniformRankWeight m k X := by unfold uniformRankWeight; split_ifs <;> positivity

private theorem weighted_product_sum {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (f : A × B → ℝ) :
    (∑ z, (μ z.1 * ν z.2) * f z) = ∑ x, μ x * ∑ y, ν y * f (x,y) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_assoc]

private theorem weighted_sum_swap {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (f : A → B → ℝ) :
    (∑ x, μ x * ∑ y, ν y * f x y) = ∑ y, ν y * ∑ x, μ x * f x y := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

private theorem weighted_pnorm_nonneg {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (p : ℝ) (f : A → ℝ) : 0 ≤ weightedPNorm μ p f :=
  Real.rpow_nonneg (sum_nonneg fun a _ => mul_nonneg (hμ a)
    (Real.rpow_nonneg (abs_nonneg _) _)) _

private theorem weighted_pnorm_combine {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (f : A → ℝ) (g : B → ℝ)
    (h : weightedPNorm μ p f ≤ C * weightedPNorm ν p g) :
    (∑ a, μ a * |f a|^p) ≤ C^p * ∑ b, ν b * |g b|^p := by
  have h' := Real.rpow_le_rpow (weighted_pnorm_nonneg μ hμ p f) h hp.le
  rwa [weighted_pnorm_pow μ hμ hp,Real.mul_rpow hC (weighted_pnorm_nonneg ν hν p g),
    weighted_pnorm_pow ν hν hp] at h'

/-- A blockwise operator bound and a marginal-preserving Markov contraction
on another block give the same operator bound on their product. -/
private theorem weighted_product_operator {A B U V : Type*}
    [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    (μ : A → ℝ) (ν : B → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (u : U → ℝ) (v : V → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (P : U → V → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y ≤ 1)
    (hcol : ∀ y, (∑ x, u x * P x y) ≤ v y)
    (f : B × V → ℝ) (T : A → V → ℝ)
    (hT : ∀ y, weightedPNorm μ p (fun a => T a y) ≤
      C * weightedPNorm ν p (fun b => f (b,y))) :
    weightedPNorm (fun z : A × U => μ z.1 * u z.2) p
      (fun z => ∑ y, P z.2 y * T z.1 y) ≤
        C * weightedPNorm (fun z : B × V => ν z.1 * v z.2) p f := by
  have hp' : 0 < p := by linarith
  have hrows (a : A) : (∑ x, u x * |∑ y, P x y * T a y|^p) ≤
      ∑ y, v y * |T a y|^p := by
    have h := weighted_submarkov_pnorm hp u v hu P hP hrow hcol (T a)
    have h' := Real.rpow_le_rpow (weighted_pnorm_nonneg u hu p _) h hp'.le
    rwa [weighted_pnorm_pow u hu hp',weighted_pnorm_pow v hv hp'] at h'
  let L := ∑ z : A × U, (μ z.1*u z.2) * |∑ y, P z.2 y*T z.1 y|^p
  let R := ∑ z : B × V, (ν z.1*v z.2) * |f z|^p
  have hL : 0 ≤ L := sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hμ z.1) (hu z.2))
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hR : 0 ≤ R := sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hν z.1) (hv z.2))
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound : L ≤ C^p * R := by
    have hleft : L = ∑ X, μ X * ∑ x, u x * |∑ y, P x y*T X y|^p :=
      weighted_product_sum μ u (fun z => |∑ y, P z.2 y*T z.1 y|^p)
    have hright : R = ∑ y, v y * ∑ Y, ν Y * |f (Y,y)|^p :=
      (weighted_product_sum ν v (fun z => |f z|^p)).trans
        (weighted_sum_swap ν v (fun Y y => |f (Y,y)|^p))
    rw [hleft, hright]
    calc
      _ ≤ ∑ X, μ X * ∑ y, v y * |T X y|^p :=
        sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hrows X) (hμ X)
      _ = ∑ y, v y * ∑ X, μ X * |T X y|^p :=
        weighted_sum_swap μ v (fun X y => |T X y|^p)
      _ ≤ ∑ y, v y * (C^p * ∑ Y, ν Y * |f (Y,y)|^p) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (weighted_pnorm_combine μ ν hμ hν hp' hC _ _ (hT y)) (hv y)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  change L^(1/p) ≤ C * R^(1/p)
  refine (Real.rpow_le_rpow hL hbound (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) hR, ← Real.rpow_mul hC,
    mul_one_div_cancel hp'.ne',Real.rpow_one]

/-- Higher-norm overlap on a rectangular product. -/
theorem overlap_pnorm_gain_product {m k l : ℕ} {p C : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hgain : ∀ f : Finset (Fin m) → ℝ, weightedPNorm (uniformRankWeight m k) p (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      C * weightedPNorm (uniformRankWeight m l) p f)
    {U V : Type*} [Fintype U] [Fintype V] (u : U → ℝ) (v : V → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (P : U → V → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y ≤ 1)
    (hcol : ∀ y, (∑ x, u x * P x y) ≤ v y)
    (f : Finset (Fin m) × V → ℝ) :
    weightedPNorm (fun z : Finset (Fin m) × U => uniformRankWeight m k z.1 * u z.2)
      p (fun z => ∑ y, P z.2 y *
        ((𝔼 Y ∈ rowOverlapSlice l 1 z.1, f (Y,y)) -
          (𝔼 Y ∈ rowOverlapSlice l 0 z.1, f (Y,y)))) ≤
      C * weightedPNorm (fun z : Finset (Fin m) × V =>
        uniformRankWeight m l z.1 * v z.2) p f := by
  let T (X : Finset (Fin m)) (y : V) :=
    (𝔼 Y ∈ rowOverlapSlice l 1 X, f (Y,y)) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f (Y,y))
  change weightedPNorm (fun z : Finset (Fin m) × U => uniformRankWeight m k z.1 * u z.2)
    p (fun z => ∑ y, P z.2 y * T z.1 y) ≤
    C * weightedPNorm (fun z : Finset (Fin m) × V => uniformRankWeight m l z.1 * v z.2) p f
  have hT (y : V) : weightedPNorm (uniformRankWeight m k) p (fun X => T X y) ≤
      C * weightedPNorm (uniformRankWeight m l) p (fun Y => f (Y,y)) := hgain (fun Y => f (Y,y))
  exact weighted_product_operator (uniformRankWeight m k) (uniformRankWeight m l)
    (uniform_rank_weight_nonneg m k) (uniform_rank_weight_nonneg m l)
    hp hC u v hu hv P hP hrow hcol f T hT

end WindowSlices
