module

public import EMC.Marked

@[expose] public section

/-! Adapted from EMC.MarkedScalar to allow an outside density deficit.
The scalar estimate for the first two labels. We use the
rational upper bound B = (2 − α)/5 for the norm, and test the square of the
centered operator minus B times the centered indicator. This combines
Cauchy–Schwarz and the arithmetic-geometric mean inequality in one step. -/

namespace FK
open EMC

namespace Mixed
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

private lemma pointwise {t v h : ℝ} (m e : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ht : t = 0 ∨ t = 1) (hv : t = 1 → h ≤ v) :
    2*B*(h-m)*t ≤
      (v-m)^2 + (2*B*e)*v + (B^2*(1-2*e))*t + (B^2*e^2-2*B*e*m) := by
  have hl : 0 ≤ t*(v-h) := by
    rcases ht with rfl|rfl
    · simp
    simpa using sub_nonneg.mpr (hv rfl)
  have ht2 : t^2 = t := by rcases ht with rfl|rfl <;> norm_num
  linear_combination sq_nonneg (v-m-B*(t-e)) + 2*B*hl + B^2*ht2

lemma centered_square {α : Type*} {A : Finset α} {T V : α → ℝ}
    {e m B h : ℝ} (hB : 0 < B)
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1) (hV : ∀ X ∈ A, T X = 1 → h ≤ V X)
    (hTe : avg A T = e) (he : 0 < e) (hVm : avg A V = m) :
    2*B*(h-m)*e ≤ avg A (fun X => (V X - m)^2) + B^2*e*(1-e) := by
  have ha : A.Nonempty := by
    by_contra! ha
    simp [ha, avg] at hTe
    linarith
  have hs := avg_mono (A := A) fun X hX =>
    pointwise m e hB.le (hT X hX) (hV X hX)
  simp only [avg_add, avg_mul_left, avg_const ha, hTe, hVm] at hs
  linarith only [hs]

/-- The error from replacing e by r can absorb the change in the coefficient of x. -/
private lemma estimate {a B e r x : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 3/20) (hB : B = (2-a)/5)
    (hr : r ≤ 25/96) (hre : r ≤ 121/120*e) (hx : 0 ≤ x) (hxr : x ≤ r/2) :
    B * (r - x - r^2 + e*(1-e)) ≤
      2*e*(B*(1-r+1/240) - (1+a-B)*18*x/25) := by
  have hB' : 37/100 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hp : 2*(1+a-B)*18/25 ≤ 6/5 := by linarith
  have h₁ : 2*(1+a-B)*18/25 * r ≤ B := by
    linarith only [hB', hr, mul_le_mul_of_nonneg_right hp (show 0 ≤ r by linarith)]
  have h₂ : 2*(1+a-B)*18/25 * x ≤ B := by
    linarith only [hB', hr, hxr, mul_le_mul_of_nonneg_right hp hx]
  rcases le_total r e with h|h
  · have he : 0 ≤ e := by linarith
    linear_combination x*h₁ + (e-r)*h₂ + B*sq_nonneg (e-r) + (B/120)*he
  · have hp' : 0 ≤ 2*(1+a-B)*18/25 := by linarith
    linear_combination x*h₁ + (r-e)*x*hp' + B*sq_nonneg (e-r) + B*hre

theorem large_scalar {α : Type*} {A : Finset α} {T k0 I : α → ℝ}
    {k : ℕ} {a e r x : ℝ} (hk : 3 ≤ k) (ha : a = (k : ℝ) / (4*(2*k-1)))
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1)
    (hK : ∀ X ∈ A, T X = 1 → 1/2 ≤ k0 X) (hI : ∀ X ∈ A, T X = 1 → I X = 0)
    (hTe : avg A T = e) (he : 0 < e) (hre : r ≤ e+1/40000) (hre' : r ≤ 12/7*e) (hx : 0 ≤ x) (hxr : x ≤ r/2)
    (hmean : avg A (fun X => k0 X + a * I X) = (1 + a)*r)
    (hvar : avg A (fun X => (k0 X + a * I X - (1+a)*r)^2)
      ≤ (3*a)^2 * (((k : ℝ)-1)*(2*k-1)/(2*k^2)) * (r-x-r^2)) :
    164/1000 ≤ r - 18*x/25 := by
  obtain ⟨ha₀, ha₁, hnorm⟩ := norm_bound (k := (k:ℝ)) (by exact_mod_cast hk) ha
  let B := (2-a)/5
  have hB : 0 < B := by dsimp [B]; linarith
  have hV : ∀ X ∈ A, T X = 1 → 1/2 ≤ k0 X + a * I X := by
    intro X hX ht
    simpa only [hI X hX ht, mul_zero, add_zero] using hK X hX ht
  have ha₂ : 1/8 ≤ a := by
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    rw [ha, le_div_iff₀ (by linarith : 0 < 4*(2*(k:ℝ)-1))]
    linarith
  have hB' : B ≤ 3/8 := by dsimp [B]; linarith
  by_contra! hlt
  have hr : r ≤ 25/96 := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hv : 0 ≤ r - x - r^2 := by nlinarith
  have hsq (b : ℝ) (hb : 0 < b) := (centered_square hb hT hV hTe he hmean).trans
    (add_le_add_left (hvar.trans (mul_le_mul_of_nonneg_right hnorm hv)) _)
  have he' : 3/1000 ≤ e := by
    by_contra! he'
    have hm : (1+a)*r ≤ 1/250 := by linarith [mul_le_mul_of_nonneg_right ha₁ hr₀]
    have hb : B^2 ≤ (3/8:ℝ)^2 := by gcongr
    have h := hsq (1/2) (by norm_num)
    change _ ≤ B^2 * _ + _ at h
    linarith only [h, mul_le_mul_of_nonneg_right hb hv, mul_le_mul_of_nonneg_right hm he.le,
      hre', he, hx, sq_nonneg r, sq_nonneg e]
  have hle : 2*(1/2-(1+a)*r)*e ≤ B*(r-x-r^2+e*(1-e)) := by
    apply le_of_mul_le_mul_left _ hB
    have h := hsq B hB
    change _ ≤ B^2 * _ + _ at h
    linarith only [h]
  have hbound := hle.trans (estimate ha₀ ha₁ (B := B) rfl hr (by linarith) hx hxr)
  have hmid : 1/2-(1+a)*r ≤ B*(1-r+1/240) - (1+a-B)*18*x/25 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*e by positivity)
    linarith only [hbound]
  have hpos : 0 < 1+a-B := by linarith
  linarith only [hmid, show B = (2-a)/5 from rfl, ha₂, mul_lt_mul_of_pos_left hlt hpos]

end Mixed
end FK
