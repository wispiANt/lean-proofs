module
public import OneSixteenth.SmallGap.Walsh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section


/-! The characteristic function of the thinned sum:
`𝔼 cos(tD) = ∏ᵢ (1 - p sin²(aᵢ t))`, `D = Σ_{i ∈ J} aᵢ (xᵢ - xᵢ')`. -/
namespace FangHuang
namespace SG
open Finset
variable {n : ℕ}

theorem sum_prod_ite' {M : Type*} [CommSemiring M] (u v : Fin n → M) :
    ∑ J : Finset (Fin n), ∏ i, (if i ∈ J then u i else v i) = ∏ i, (u i + v i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

theorem fact2 {M : Type*} [CommSemiring M] (G : Fin n → Bool → Bool → M) :
    ∑ x : Vertex n, ∑ x' : Vertex n, ∏ i, G i (x i) (x' i) = ∏ i, ∑ c, ∑ d, G i c d := by
  rw [Fintype.prod_sum (fun i c => ∑ d, G i c d)]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (fun i d => G i (x i) d)]

theorem fact3 {M : Type*} [CommSemiring M] (F : Fin n → Bool → Bool → Bool → M) :
    ∑ J : Finset (Fin n), ∑ x : Vertex n, ∑ x' : Vertex n, ∏ i, F i (decide (i ∈ J)) (x i) (x' i) =
      ∏ i, ∑ b, ∑ c, ∑ d, F i b c d := by
  have e (J : Finset (Fin n)) : ∑ x : Vertex n, ∑ x' : Vertex n, ∏ i, F i (decide (i ∈ J)) (x i) (x' i) =
      ∏ i, (if i ∈ J then ∑ c, ∑ d, F i true c d else ∑ c, ∑ d, F i false c d) := by
    rw [fact2 (fun i c d => F i (decide (i ∈ J)) c d)]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ J <;> simp [h]
  simp_rw [e]
  rw [sum_prod_ite']
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool (fun b => ∑ c, ∑ d, F i b c d), add_comm]

/-- `D = Σ_{i∈J} aᵢ (xᵢ - xᵢ')` in `±1` notation. -/
noncomputable def Dj (a : Fin n → ℝ) (J : Finset (Fin n)) (x x' : Vertex n) : ℝ :=
  ∑ i ∈ J, a i * (chi {i} x - chi {i} x')

theorem chi_single_sg (i : Fin n) (x : Vertex n) : chi {i} x = sg (x i) := by
  rw [chi_single]; rfl

theorem cos_prod (a : Fin n → ℝ) (p t : ℝ) :
    ∑ J : Finset (Fin n), wtJ p J * ex (fun x => ex (fun x' => Real.cos (t * Dj a J x x'))) =
      ∏ i, (1 - p * Real.sin (a i * t) ^ 2) := by
  set F : Fin n → Bool → Bool → Bool → ℂ := fun i b c d =>
    ((if b then p else 1 - p) / 4 : ℝ) * Complex.exp (((t * (if b then a i * (sg c - sg d) else 0) : ℝ) : ℂ) * Complex.I)
  have hF (J : Finset (Fin n)) (x x' : Vertex n) : ∏ i, F i (decide (i ∈ J)) (x i) (x' i) =
      ((wtJ p J / (2^n * 2^n) : ℝ) : ℂ) * Complex.exp (((t * Dj a J x x' : ℝ) : ℂ) * Complex.I) := by
    simp only [F]
    rw [prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · rw [← Complex.ofReal_prod]; congr 1
      unfold wtJ
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
        show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
      congr 1; refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ J <;> simp [h]
    · have hr : ∑ i, t * (if decide (i ∈ J) = true then a i * (sg (x i) - sg (x' i)) else 0) =
          t * Dj a J x x' := by
        rw [← mul_sum, Dj]; congr 1
        rw [← sum_filter, show (univ.filter fun i => decide (i ∈ J) = true) = J by ext; simp]
        exact sum_congr rfl fun i _ => by rw [chi_single_sg, chi_single_sg]
      rw [← sum_mul, ← Complex.ofReal_sum, hr]
  have hS (i : Fin n) : ∑ b, ∑ c, ∑ d, F i b c d = ((1 - p * Real.sin (a i * t) ^ 2 : ℝ) : ℂ) := by
    simp only [F, Fintype.sum_bool, sg]
    simp only [if_true, Bool.false_eq_true, if_false]
    have e1 : Complex.exp (((t * (a i * (-1 - 1)) : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((t * (a i * (1 - -1)) : ℝ) : ℂ) * Complex.I) = 2 * Complex.cos (((2 * (a i * t)) : ℝ) : ℂ) := by
      rw [Complex.two_cos, add_comm]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have e2 : Real.cos (2 * (a i * t)) = 1 - 2 * Real.sin (a i * t) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [← Complex.ofReal_cos, e2] at e1
    have : (((t * (a i * (-1 - -1))) : ℝ) : ℂ) = 0 := by push_cast; ring
    have : (((t * (a i * (1 - 1))) : ℝ) : ℂ) = 0 := by push_cast; ring
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self,
      neg_sub, sub_neg_eq_add] at *
    push_cast at e1 ⊢
    linear_combination (↑p / 4 : ℂ) * e1
  have hC := fact3 F
  simp_rw [hF, hS] at hC
  rw [← Complex.ofReal_prod] at hC
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [← hre]
  refine sum_congr rfl fun J _ => ?_
  rw [Complex.re_sum, ex_ex, mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum, mul_sum, sum_div]
  refine sum_congr rfl fun x' _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

end SG
end FangHuang
