module

public import Nikiforov.Cloning
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
open Matrix Finset
namespace Nikiforov.Cloning

/-- The overlap formulation makes sense even at singular endpoints. -/
def row (g x y : ℝ) := ((g+1)*x*y-g*x^2)*|x|^g
def col (g x y : ℝ) := (2*x^2-x^3/y)*|y|^g

theorem compare {g : ℝ} (hg : 1 ≤ g) (x y : ℝ) :
    row g x y ≤ col g x y ∧ (x ≠ 0 → x*y ≤ 0 → row g x y < col g x y) := by
  have hp : 0 < g := by linarith
  by_cases hx : x = 0
  · simp [row,col,hx]
  by_cases hy : y = 0
  · have ht : row g x y < col g x y := by
      simp [row,col,hy,Real.zero_rpow hp.ne']
      positivity
    exact ⟨ht.le,fun _ _ => ht⟩
  have ha := Real.rpow_pos_of_pos (abs_pos.mpr hx) g
  have he : col g x y - row g x y =
      x^2*|x|^g * coefficient g (y/x) := by
    rw [col,row,coefficient,abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
    field_simp
    ring
  rcases (div_ne_zero hy hx).lt_or_gt with ht|ht
  · have H := sub_pos.mp (he.symm ▸ mul_pos (mul_pos (sq_pos_of_ne_zero hx) ha) (opposite hg ht) :
      0 < col g x y - row g x y)
    exact ⟨H.le,fun _ _ => H⟩
  · refine ⟨sub_nonneg.mp ?_,fun _ h => False.elim ?_⟩
    · rw [he]; exact mul_nonneg (by positivity) (same hg ht)
    have H := mul_pos (sq_pos_of_ne_zero hx) ht
    rw [show x^2 * (y/x) = x*y by field_simp] at H
    exact h.not_gt H

variable {ι : Type*} [Fintype ι]
variable (x y : ι → ℝ) (R H : Matrix ι ι ℝ)

structure Rules : Prop where
  mass (i : ι) : ∑ j, R i j ^ 2 = 1 + H i i
  first (i : ι) : ∑ j, y j * R i j ^ 2 = x i * (1 + 2*H i i)
  column (j : ι) : ∑ i, x i * R i j ^ 2 = y j
  third (j : ι) : ∑ i, x i * (x i-y j)^2 * R i j ^ 2 = 0

def tangent (g : ℝ) := ∑ i, |x i|^(g+2) * (1+(g+2)*H i i)

theorem rpow_split {g : ℝ} (hg : 1 ≤ g) (t : ℝ) :
    |t|^(g+2) = t^2*|t|^g := by
  rw [Real.rpow_add' (abs_nonneg _) (by linarith : g+2 ≠ 0), Real.rpow_two,sq_abs,mul_comm]

variable {x y R H} {g : ℝ} (hg : 1 ≤ g) (h : Rules x y R H)
include h hg

theorem row_sum :
    ∑ j, ∑ i, row g (x i) (y j) * R i j ^ 2 = tangent x H g := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he (j : ι) : row g (x i) (y j)*R i j^2 =
      (g+1)*x i*|x i|^g * (y j*R i j^2) - g*x i^2*|x i|^g * R i j^2 := by
    unfold row; ring
  simp_rw [he, sum_sub_distrib, ← mul_sum, h.first, h.mass, rpow_split hg]
  ring

theorem col_sum (j : ι) :
    ∑ i, col g (x i) (y j) * R i j ^ 2 = |y j|^(g+2) := by
  by_cases hy : y j = 0
  · simp [col, hy, Real.zero_rpow (by linarith : g ≠ 0),
      Real.zero_rpow (by linarith : g+2 ≠ 0)]
  have he (i : ι) : col g (x i) (y j)*R i j^2 =
      |y j|^g * (y j*(x i*R i j^2) - (x i*(x i-y j)^2*R i j^2)/y j) := by
    unfold col
    field_simp
    ring
  simp_rw [he, ← mul_sum, sum_sub_distrib, ← mul_sum, h.column, ← sum_div, h.third,
    zero_div,sub_zero,rpow_split hg]
  ring

theorem supporting (hne : ∃ i j, x i * (x i - y j) * R i j ≠ 0) :
    tangent x H g < ∑ j, |y j|^(g+2) := by
  rw [← row_sum hg h]
  simp_rw [← col_sum hg h]
  have hle (j i : ι) := mul_le_mul_of_nonneg_right (compare hg (x i) (y j)).1 (sq_nonneg (R i j))
  obtain ⟨a,b,hab⟩ := hne
  refine sum_lt_sum (fun j _ => sum_le_sum fun i _ => hle j i) ⟨b,mem_univ _,?_⟩
  have hbad : ∃ i, x i ≠ 0 ∧ x i * y b ≤ 0 ∧ R i b ≠ 0 := by
    by_contra! hgood
    have hp (i : ι) (hx : x i ≠ 0) (hr : R i b ≠ 0) : 0 < x i*y b :=
      lt_of_not_ge fun ht => hr (hgood i hx ht)
    have hn (i : ι) : 0 ≤ x i*y b*(x i-y b)^2 * R i b^2 := by
      by_cases hx : x i = 0
      · simp [hx]
      by_cases hr : R i b = 0
      · simp [hr]
      exact mul_nonneg (mul_nonneg (hp i hx hr).le (sq_nonneg _)) (sq_nonneg _)
    have hz : 0 < ∑ i, x i*y b*(x i-y b)^2 * R i b^2 := by
      obtain ⟨h₀,hr⟩ := mul_ne_zero_iff.mp hab
      obtain ⟨hx,hd⟩ := mul_ne_zero_iff.mp h₀
      exact sum_pos' (fun i _ => hn i) ⟨a,mem_univ _,
        mul_pos (mul_pos (hp a hx hr) (sq_pos_of_ne_zero hd)) (sq_pos_of_ne_zero hr)⟩
    have he := congrArg (fun t => y b * t) (h.third b)
    simp only [mul_sum,mul_zero] at he
    simp_rw [show ∀ x y r : ℝ, x*y*(x-y)^2*r^2 = y*(x*(x-y)^2*r^2) by intros; ring] at hz
    exact hz.ne' he
  obtain ⟨i,hx,ht,hr⟩ := hbad
  exact sum_lt_sum (fun k _ => hle b k) ⟨i,mem_univ _,
    mul_lt_mul_of_pos_right ((compare hg _ _).2 hx ht) (sq_pos_of_ne_zero hr)⟩

end Nikiforov.Cloning
