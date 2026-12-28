module

public import FixedProof.Scores.SplitA
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace Last.Sc

variable {p p₁ p₂ q q₁ q₂ : ℝ → ℝ} {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ}

theorem Tame.smul (t : Tame p p₁ p₂ A₁ A₂ A₃) (k : ℝ) :
    Tame (fun x => k * p x) (fun x => k * p₁ x) (fun x => k * p₂ x)
      (|k| * A₁) (|k| * A₂) (|k| * A₃) := by
  refine ⟨fun x => (t.d1 x).const_mul k, fun x => (t.d2 x).const_mul k, ?_, ?_, ?_⟩
  · intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (t.b1 x) (abs_nonneg _)
  · intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (t.b2 x) (abs_nonneg _)
  · intro x y
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.lip x y) (abs_nonneg _)

theorem Tame.add (t : Tame p p₁ p₂ A₁ A₂ A₃) (u : Tame q q₁ q₂ B₁ B₂ B₃) :
    Tame (fun x => p x + q x) (fun x => p₁ x + q₁ x) (fun x => p₂ x + q₂ x)
      (A₁ + B₁) (A₂ + B₂) (A₃ + B₃) := by
  refine ⟨fun x => (t.d1 x).add (u.d1 x), fun x => (t.d2 x).add (u.d2 x), ?_, ?_, ?_⟩
  · exact fun x => (abs_add_le _ _).trans (add_le_add (t.b1 x) (u.b1 x))
  · exact fun x => (abs_add_le _ _).trans (add_le_add (t.b2 x) (u.b2 x))
  · intro x y
    rw [show p₂ x + q₂ x - (p₂ y + q₂ y) = (p₂ x - p₂ y) + (q₂ x - q₂ y) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (t.lip x y) (u.lip x y)).trans_eq (by ring))

theorem Tame.div_input (t : Tame p p₁ p₂ A₁ A₂ A₃) {P : ℝ} (hP : 0 < P) :
    Tame (fun x => p (x / P)) (fun x => p₁ (x / P) / P) (fun x => p₂ (x / P) / P ^ 2)
      (A₁ / P) (A₂ / P ^ 2) (A₃ / P ^ 3) := by
  have hx (x : ℝ) : HasDerivAt (fun y : ℝ => y / P) (1 / P) x :=
    (hasDerivAt_id x).div_const P
  constructor
  · intro x
    have h := (t.d1 (x / P)).comp x (hx x)
    exact h.congr_deriv (by ring)
  · intro x
    have h := ((t.d2 (x / P)).comp x (hx x)).div_const P
    exact h.congr_deriv (by ring)
  · intro x
    rw [abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right (t.b1 _) hP.le
  · intro x
    rw [abs_div, abs_of_pos (by positivity : 0 < P ^ 2)]
    exact div_le_div_of_nonneg_right (t.b2 _) (by positivity)
  · intro x y
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < P ^ 2)]
    refine (div_le_div_of_nonneg_right (t.lip (x / P) (y / P)) (by positivity)).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hP]
    ring

end Last.Sc
