module
public import YoungCube.Defs
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real
open scoped ENNReal
namespace YoungCube

theorem small_real {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p ≤ 2) :
    p ≠ ⊤ ∧ 1 < p.toReal ∧ p.toReal ≤ 2 := by
  have hf := ne_top_of_le_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp2
  exact ⟨hf, by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hf).2 hp,
    by simpa using ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp2⟩

theorem coords_exp {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p ≤ 2) (t : ℝ) :
    pairSq p (exp (t/2)) (exp (-(t/2))) = D p.toReal t ∧
    exp (t/2)^2 + exp (-(t/2))^2 = 2 * cosh t ∧ exp (t/2)*exp (-(t/2)) = 1 := by
  obtain ⟨hf, -, -⟩ := small_real hp hp2
  constructor
  · rw [pairSq, ite_eq_right hf, ← exp_mul, ← exp_mul, D, cosh_eq,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      show t/2*p.toReal = p.toReal/2*t by ring,
      show -(t/2)*p.toReal = -(p.toReal/2*t) by ring]
  rw [sq, sq, ← exp_add, ← exp_add, ← exp_add, cosh_eq,
    show t/2+t/2 = t by ring, show -(t/2) + -(t/2) = -t by ring]
  simp; ring

theorem coords {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p ≤ 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 ≤ t ∧ a^2+b^2 = a*b*(2*cosh t) ∧ pairSq p a b = a*b*D p.toReal t := by
  obtain ⟨hf, hs, -⟩ := small_real hp hp2
  let t := log a - log b
  let w := exp ((log a + log b)/2)
  have hw : 0 < w := exp_pos _
  have ea : a = w * exp (t/2) := by
    unfold w t; rw [← exp_add, show (log a + log b)/2+(log a-log b)/2 = log a by ring, exp_log ha]
  have eb : b = w * exp (-(t/2)) := by
    unfold w t; rw [← exp_add, show (log a + log b)/2+ -((log a-log b)/2) = log b by ring, exp_log hb]
  have scale (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      pairSq p (w*x) (w*y) = w^2 * pairSq p x y := by
    simp only [pairSq, ite_eq_right hf, Real.mul_rpow hw.le hx, Real.mul_rpow hw.le hy,
      ← mul_add, Real.mul_rpow (Real.rpow_nonneg hw.le _) (add_nonneg
        (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)), ← Real.rpow_mul hw.le,
      mul_div_cancel₀ _ (show p.toReal ≠ 0 by linarith), Real.rpow_two]
  have he : D p.toReal |t| = D p.toReal t ∧ cosh |t| = cosh t := by
    rcases le_total 0 t with h|h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h, D]
  refine ⟨|t|, abs_nonneg _, ?_⟩
  obtain ⟨hn, hsum, hprod⟩ := coords_exp hp hp2 t
  have hab : a*b = w^2 := by rw [ea, eb]; linear_combination w^2 * hprod
  rw [he.1, he.2, hab, ea, eb, scale _ _ (exp_pos _).le (exp_pos _).le, hn]
  exact ⟨by linear_combination w^2 * hsum, rfl⟩

end YoungCube
