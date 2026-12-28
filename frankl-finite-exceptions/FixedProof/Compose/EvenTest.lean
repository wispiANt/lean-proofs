module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Last

/-- The factor of score size in the change of an even test near zero. -/
theorem score_test_step {p : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hp : Differentiable ℝ p) (hb : ∀ x, |deriv p x| ≤ C * |x|) (x y : ℝ) :
    |p x - p y| ≤ C * |x - y| * (|x - y| + 2 * |y|) := by
  let I := Set.Icc (y - |x - y|) (y + |x - y|)
  have hy : y ∈ I := ⟨by linarith [abs_nonneg (x - y)], by linarith [abs_nonneg (x - y)]⟩
  have hx : x ∈ I := by
    have h := abs_le.mp (le_refl |x - y|)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hD : ∀ z ∈ I, ‖deriv p z‖ ≤ C * (|x - y| + |y|) := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine (hb z).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases hz with ⟨h₁, h₂⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hp z) hD (convex_Icc _ _) hy hx
  simp only [Real.norm_eq_abs] at h
  refine h.trans ?_
  have h' : C * |x - y| * (|x - y| + |y|) ≤
      C * |x - y| * (|x - y| + 2 * |y|) := by gcongr; linarith [abs_nonneg y]
  convert h' using 1; ring

theorem even_test_deriv_bound {p : ℝ → ℝ} {C : ℝ}
    (hp : Function.Even p) (hd : Differentiable ℝ (deriv p))
    (hb : ∀ x, |deriv (deriv p) x| ≤ C) (x : ℝ) :
    |deriv p x| ≤ C * |x| := by
  have eq : (fun x => p (-x)) = p := funext hp
  have hz : deriv p 0 = 0 := by
    have h := deriv_comp_neg (f := p) (x := (0 : ℝ))
    rw [eq, neg_zero] at h
    linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ (Set.univ : Set ℝ)) => hd z)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hb z) convex_univ
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, hz, sub_zero] using h

theorem gaussian_deriv_bound {a : ℝ} (ha : 0 ≤ a) :
    Differentiable ℝ (fun x : ℝ => Real.exp (-a * x ^ 2)) ∧
    ∀ x : ℝ, |deriv (fun y => Real.exp (-a * y ^ 2)) x| ≤ 2 * a * |x| := by
  have F (x : ℝ) : HasDerivAt (fun y => Real.exp (-a * y ^ 2))
      (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-a)).exp using 1 <;> simp
  refine ⟨fun x => (F x).differentiableAt, fun x => ?_⟩
  rw [(F x).deriv, abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 1 * (a * (2 * |x|)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))) (by positivity)
    _ = _ := by ring

end Last
