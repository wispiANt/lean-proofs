module

public import Joined.Tree.CurvatureMean
public import Joined.Tree.GaussianCurvatureTest

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace WindowTree

variable {Ω : Type*}

/-- Quantitative Taylor step of §24.6 for the actual Gaussian
primitive. The residual pairing, normal approximation and cutoff
second moments are the probabilistic inputs. -/
theorem gaussian_curvature_mean_bound
    (S : Finset Ω) (μ T Z : Ω → ℝ) (P m c eGauss eProj V A : ℝ)
    (hP : 0 < P) (hc : 0 ≤ c) (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hnorm : (∑ x ∈ S, μ x) = 1)
    (hGauss : |P*(∑ x ∈ S, μ x * originPrimitive (curvaturePhi c) (Z x/P))| ≤ eGauss)
    (hProj : |∑ x ∈ S, μ x * ((T x-m-Z x)*curvaturePhi c (Z x/P))| ≤ eProj)
    (hVar : (∑ x ∈ S, μ x * (Z x/P)^2) ≤ V)
    (hA : (∑ x ∈ S, μ x * (T x-Z x)^2) ≤ A) :
    |P * (∑ x ∈ S, μ x * originPrimitive (curvaturePhi c) (T x/P)) - m| ≤
      eGauss + eProj + |m| *(c*V/2) + ((c+2)/P)*A := by
  have hexpr :
      1-(∑ x ∈ S, μ x * curvaturePhi c (Z x/P)) =
        ∑ x ∈ S, μ x * (1-curvaturePhi c (Z x/P)) := by
    conv_lhs => rw [← hnorm, ← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  have hnon : 0 ≤ 1-(∑ x ∈ S, μ x * curvaturePhi c (Z x/P)) := by
    rw [hexpr]
    exact sum_nonneg fun x hx => mul_nonneg (hμ x hx) (gaussian_curvature_one_sub c hc _).1
  have hone : |(∑ x ∈ S, μ x * curvaturePhi c (Z x/P))-1| ≤ c*V/2 := by
    rw [abs_sub_comm, abs_of_nonneg hnon, hexpr]
    calc
      _ ≤ ∑ x ∈ S, μ x * (c*(Z x/P)^2/2) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (gaussian_curvature_one_sub c hc _).2 (hμ x hx)
      _ = (c/2)*(∑ x ∈ S, μ x * (Z x/P)^2) := by
        rw [mul_sum]
        exact sum_congr rfl (fun x _ => by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hVar (by positivity)).trans_eq (by ring)
  have ht := curvature_mean_bound S μ T Z (originPrimitive (curvaturePhi c)) (curvaturePhi c)
    P m (c+2) hP hμ (gaussian_curvature_taylor c hc)
  exact ht.trans (add_le_add
    (add_le_add (add_le_add hGauss hProj) (mul_le_mul_of_nonneg_left hone (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left hA (by positivity)))


/-- A centered residual loses the constant in the exact Gaussian
inverse. This converts (24.7) into the projected pairing needed
for the Taylor estimate. -/
theorem gaussian_curvature_inverse_pairing (S : Finset Ω) (μ R v : Ω → ℝ)
    (var : NNReal) (a c : ℝ) (g : ℝ → ℝ)
    (hcenter : ∑ x ∈ S, μ x*R x = 0)
    (hinv : ∀ z, g z + gaussianCurvatureAverage var (-a) g z -
        2*gaussianCurvatureAverage var ((1-a)/2) g z =
        curvaturePhi c z - ∫ y, curvaturePhi c y ∂gaussianReal 0 var) :
    (∑ x ∈ S, μ x * (R x*(g (v x)+gaussianCurvatureAverage var (-a) g (v x) -
      2*gaussianCurvatureAverage var ((1-a)/2) g (v x)))) =
      ∑ x ∈ S, μ x * (R x*curvaturePhi c (v x)) := by
  let m := ∫ y, curvaturePhi c y ∂gaussianReal 0 var
  have hterm (x : Ω) : μ x*(R x*(g (v x)+gaussianCurvatureAverage var (-a) g (v x) -
      2*gaussianCurvatureAverage var ((1-a)/2) g (v x))) =
      μ x*(R x*curvaturePhi c (v x))-μ x*R x*m := by rw [hinv]; dsimp [m]; ring
  rw [sum_congr rfl (fun x _ => hterm x), sum_sub_distrib, ← sum_mul, hcenter, zero_mul, sub_zero]

end WindowTree
