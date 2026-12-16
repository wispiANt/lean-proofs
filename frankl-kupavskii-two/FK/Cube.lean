module
public import FK.Basic

@[expose] public section

open Finset
noncomputable section
namespace FK.Cube

def f (b q x : ℝ) := max 0 (x-b) * (x+q)^2

def slope (b q x : ℝ) := if x ≤ b then 0 else (x+q)^2 + 2*(x-b)*(x+q)

variable {b q x y z : ℝ}

theorem slope_pos (hb : 0 ≤ b) (hq : 0 ≤ q) : 0 ≤ slope b q x := by
  unfold slope
  split
  · exact le_rfl
  · rename_i h
    have hx := hb.trans (le_of_not_ge h)
    have hxb : 0 ≤ x-b := by linarith
    positivity

theorem slope_mono (hb : 0 ≤ b) (hq : 0 ≤ q) (hxy : x ≤ y) :
    slope b q x ≤ slope b q y := by
  by_cases h : x ≤ b
  · rw [show slope b q x = 0 by simp [slope,h]]
    exact slope_pos hb hq
  have hy : ¬ y ≤ b := fun e => h (hxy.trans e)
  simp only [slope, ite_eq_right h, ite_eq_right hy]
  have hx : 0 ≤ x := by linarith
  have he : 0 ≤ x-b := by linarith
  gcongr; linarith

theorem support (hb : 0 ≤ b) (hq : 0 ≤ q) :
    slope b q x * (y-x) ≤ f b q y - f b q x := by
  by_cases h : x ≤ b
  · simp only [slope, ite_eq_left h, f, max_eq_left (sub_nonpos.mpr h), zero_mul, sub_zero]
    positivity
  simp only [slope, ite_eq_right h, f, max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  by_cases hy : y ≤ b
  · rw [max_eq_left (sub_nonpos.mpr hy)]
    have hx : 0 ≤ x := by linarith
    have hxb : 0 ≤ x-b := by linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (x+q))
    have h₂ : 0 ≤ (x-b)*(x+q)*(x-y) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by linarith))
    linarith
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hy))]
    linarith [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y + 2*x + 2*q - b by linarith)]

theorem majorize (hb : 0 ≤ b) (hq : 0 ≤ q) (hy : y ≤ x) (hz : z ≤ y)
    {u v w : ℝ} (h₁ : x ≤ u) (h₂ : x+y ≤ v) (h₃ : x+y+z ≤ w) :
    f b q x + f b q y + f b q z ≤ f b q u + f b q (v-u) + f b q (w-v) := by
  linarith only [support (x := x) (y := u) hb hq, support (x := y) (y := v-u) hb hq,
    support (x := z) (y := w-v) hb hq,
    mul_nonneg (sub_nonneg.mpr (slope_mono hb hq hy)) (sub_nonneg.mpr h₁),
    mul_nonneg (sub_nonneg.mpr (slope_mono hb hq hz)) (sub_nonneg.mpr h₂),
    mul_nonneg (slope_pos (x := z) hb hq) (sub_nonneg.mpr h₃)]

theorem convexF (hb : 0 ≤ b) (hq : 0 ≤ q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s+t = 1) (he : x = s*y+t*z) :
    f b q x ≤ s*f b q y + t*f b q z := by
  have e : s * (slope b q x * (y-x)) + t * (slope b q x * (z-x)) = 0 := by
    linear_combination -slope b q x * he - x * slope b q x * hst
  linarith only [e, mul_le_mul_of_nonneg_left (support (x := x) (y := y) hb hq) hs,
    mul_le_mul_of_nonneg_left (support (x := x) (y := z) hb hq) ht,
    congrArg (fun r => r * f b q x) hst]

theorem interpolate {l r a : ℝ} (hl : l ≤ a) (hr : a ≤ r) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t = 1 ∧ a = s*l+t*r := by
  rcases (hl.trans hr).eq_or_lt with e|e
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have := sub_pos.mpr e
  exact ⟨(r-a)/(r-l),(a-l)/(r-l),div_nonneg (by linarith) (by linarith),
    div_nonneg (by linarith) (by linarith), by rw [← add_div]; field_simp; ring,
    by field_simp; ring⟩

variable {n : ℕ} {c : Fin n → ℝ} {M Q : ℝ}

theorem estimate (hz : ∑ i, c i = 0) (hl : Q ≤ ∑ i, c i ^ 2)
    (hs : b ≤ M+2*q) :
    (∑ i, c i ^ 3) - M * (∑ i, c i ^ 2) ≤
      (b-2*q-M)*Q + n*b*q^2 + ∑ i, f b q (c i) := by
  have h : ∀ x, x^3 ≤ (b-2*q)*x^2 + (2*b*q-q^2)*x + b*q^2 + f b q x := by
    intro x
    unfold f
    linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 (x-b)) (sq_nonneg (x+q))]
  have e := sum_le_sum (s := univ) (fun i _ => h (c i))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hz,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  linarith only [e,mul_le_mul_of_nonpos_left hl (show b-2*q-M ≤ 0 by linarith)]


def B (H a : ℝ) := (29*H-19*a)/10

def One (n H M Q q a : ℝ) : Prop :=
  0 ≤ B H a ∧ B H a ≤ M + 2*q ∧
  (B H a-2*q-M)*Q + n*B H a*q^2 + 29/10*f H q a ≤ 0

theorem one {l r a H : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ q) (hl : l ≤ a) (hr : a ≤ r)
    (el : One n H M Q q l) (er : One n H M Q q r)
    (hz : ∑ i, c i = 0) (hw : Q ≤ ∑ i, c i ^ 2)
    (i : Fin n) (ha : c i ≤ a) (hh : H ≤ a) (ht : ∀ j, j ≠ i → c j ≤ B H a) :
    ∑ j, c j ^ 3 ≤ M * ∑ j, c j ^ 2 := by
  obtain ⟨s,t,hs,ht',hst,e⟩ := interpolate hl hr
  have eb : B H a = s * B H l + t * B H r := by
    unfold B
    linear_combination -19/10 * e - 29/10*H*hst
  have hbp : 0 ≤ B H a := by
    rw [eb]
    exact add_nonneg (mul_nonneg hs el.1) (mul_nonneg ht' er.1)
  have hbs : B H a ≤ M+2*q := by have := el.2.1; unfold B at this ⊢; linarith
  have he : (B H a-2*q-M)*Q + n*B H a*q^2 + 29/10*f H q a ≤ 0 := by
    have he' := convexF hH hq hs ht' hst e
    linear_combination s * el.2.2 + t * er.2.2 + 29/10 * he' + (Q+n*q^2)*eb -
      ((-2*q-M)*Q)*hst
  have ht₁ : (∑ j, f (B H a) q (c j)) = f (B H a) q (c i) := by
    refine sum_eq_single_of_mem i (mem_univ _) ?_
    intro j _ hj
    simp [f,max_eq_left (sub_nonpos.mpr (ht j hj))]
  have ht₂ : f (B H a) q (c i) ≤ f (B H a) q a := by
    linarith only [support (x := c i) (y := a) hbp hq,
      mul_nonneg (slope_pos (x := c i) hbp hq) (sub_nonneg.mpr ha)]
  have ht₃ : f (B H a) q a = 29/10*f H q a := by
    unfold f B
    rw [max_eq_right (by linarith : 0 ≤ a-(29*H-19*a)/10), max_eq_right (sub_nonneg.mpr hh)]
    ring
  have est := estimate hz hw hbs
  rw [ht₁] at est
  linarith only [est,ht₂,ht₃,he]

end FK.Cube
