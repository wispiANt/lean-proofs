module

public import EMC.SwapAvg

@[expose] public section

/-! The scalar estimate for the first two labels. We use the
rational upper bound B = (2 − α)/5 for the norm, and test the square of the
centered operator minus B times the centered indicator. This combines
Cauchy–Schwarz and the arithmetic-geometric mean inequality in one step. -/

namespace EMC

namespace MarkedScalar
open Finset

private lemma norm_bound {k a : ℝ} (hk : 3 ≤ k) (ha : a = k / (4*(2*k-1))) :
    0 ≤ a ∧ a ≤ 3/20 ∧
    (3*a)^2 * ((k-1)*(2*k-1)/(2*k^2)) ≤ ((2-a)/5)^2 := by
  have h₁ : 0 < k := by linarith
  have h₂ : 0 < 2*k-1 := by linarith
  subst a
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  rw [← sub_nonneg]
  convert (show 0 ≤ (195*(2*k-1)+1)/(1600*(2*k-1)^2) by positivity) using 1
  field_simp
  ring

private lemma pointwise {t v : ℝ} (m e : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ht : t = 0 ∨ t = 1) (hv : t = 1 → 1/2 ≤ v) :
    2*B*(1/2-m)*t ≤
      (v-m)^2 + (2*B*e)*v + (B^2*(1-2*e))*t + (B^2*e^2-2*B*e*m) := by
  have hl : 0 ≤ t*(v-1/2) := by
    rcases ht with rfl|rfl
    · simp
    simpa using sub_nonneg.mpr (hv rfl)
  have ht2 : t^2 = t := by rcases ht with rfl|rfl <;> norm_num
  linear_combination sq_nonneg (v-m-B*(t-e)) + 2*B*hl + B^2*ht2

private lemma centered_square {α : Type*} {A : Finset α} {T V : α → ℝ}
    {e m B : ℝ} (hB : 0 < B)
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1) (hV : ∀ X ∈ A, T X = 1 → 1/2 ≤ V X)
    (hTe : avg A T = e) (he : 0 < e) (hVm : avg A V = m) :
    2*B*(1/2-m)*e ≤ avg A (fun X => (V X - m)^2) + B^2*e*(1-e) := by
  have ha : A.Nonempty := by
    by_contra! ha
    simp [ha, avg] at hTe
    linarith
  have hs := avg_mono (A := A) fun X hX =>
    pointwise m e hB.le (hT X hX) (hV X hX)
  simp only [avg_add, avg_mul_left, avg_const ha, hTe, hVm] at hs
  linarith only [hs]

/-- The error from replacing e by r can absorb the change in the coefficient of x. -/
private lemma estimate {a B e r x : ℝ} (ha : a ≤ 3/20) (hB : B = (2-a)/5)
    (hr : r ≤ 25/96) (hre : r ≤ e) (hx : 0 ≤ x) (hxr : x ≤ r/2) :
    B * (r - x - r^2 + e*(1-e)) ≤
      2*e*(B*(1-r) - (1+a-B)*18*x/25) := by
  have hB' : 37/100 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hp : 2*(1+a-B)*18/25 ≤ 6/5 := by linarith
  have h₁ : 2*(1+a-B)*18/25 * r ≤ B := by
    linarith only [hB', hr, mul_le_mul_of_nonneg_right hp (show 0 ≤ r by linarith)]
  have h₂ : 2*(1+a-B)*18/25 * x ≤ B := by
    linarith only [hB', hr, hxr, mul_le_mul_of_nonneg_right hp hx]
  linear_combination x*h₁ + (e-r)*h₂ + B*sq_nonneg (e-r)

private lemma scalar {a B e r x : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 3/20)
    (hB : B = (2-a)/5) (he : 0 < e) (hre : r ≤ e) (hx : 0 ≤ x) (hxr : x ≤ r/2)
    (h : 2*B*(1/2-(1+a)*r)*e ≤ B^2*(r-x-r^2) + B^2*e*(1-e)) :
    1/6 ≤ r - 18*x/25 := by
  by_contra! hlt
  have hr : r ≤ 25/96 := by linarith
  have hB₀ : 0 < B := by linarith
  have hle : 2*(1/2-(1+a)*r)*e ≤ B*(r-x-r^2+e*(1-e)) := by
    apply le_of_mul_le_mul_left _ hB₀
    linarith only [h]
  have hbound := hle.trans (estimate ha hB hr hre hx hxr)
  have hmid : 1/2-(1+a)*r ≤ B*(1-r) - (1+a-B)*18*x/25 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*e by positivity)
    linarith only [hbound]
  have hpos : 0 < 1+a-B := by linarith
  linarith only [hmid, hB, mul_lt_mul_of_pos_left hlt hpos]

end MarkedScalar

open MarkedScalar in
theorem marked_scalar {α : Type*} {A : Finset α} {T k0 I : α → ℝ}
    {k : ℕ} {a e r x : ℝ} (hk : 3 ≤ k) (ha : a = (k : ℝ) / (4*(2*k-1)))
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1)
    (hK : ∀ X ∈ A, T X = 1 → 1/2 ≤ k0 X) (hI : ∀ X ∈ A, T X = 1 → I X = 0)
    (hTe : avg A T = e) (he : 0 < e) (hre : r ≤ e) (hx : 0 ≤ x) (hxr : x ≤ r/2)
    (hmean : avg A (fun X => k0 X + a * I X) = (1 + a)*r)
    (hvar : avg A (fun X => (k0 X + a * I X - (1+a)*r)^2)
      ≤ (3*a)^2 * (((k : ℝ)-1)*(2*k-1)/(2*k^2)) * (r-x-r^2)) :
    1/6 ≤ r - 18*x/25 := by
  obtain ⟨ha₀, ha₁, hnorm⟩ := norm_bound (k := (k:ℝ)) (by exact_mod_cast hk) ha
  let B := (2-a)/5
  have hB : 0 < B := by dsimp [B]; linarith
  have hV : ∀ X ∈ A, T X = 1 → 1/2 ≤ k0 X + a * I X := by
    intro X hX ht
    simpa only [hI X hX ht, mul_zero, add_zero] using hK X hX ht
  have hsq := centered_square hB hT hV hTe he hmean
  by_cases hr : 25/96 ≤ r
  · linarith
  have hvar₀ : 0 ≤ r - x - r^2 := by
    have hr₀ : 0 ≤ r := by linarith
    nlinarith
  apply scalar ha₀ ha₁ rfl he hre hx hxr
  exact hsq.trans (add_le_add_left (hvar.trans (mul_le_mul_of_nonneg_right hnorm hvar₀)) _)

end EMC
