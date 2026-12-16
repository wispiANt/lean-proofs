module

public import EK.SlopeCore
public import EK.SlopeScalar

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Slope
open Counting EK.Finite
variable {k : ℕ} {F : Family k}

private theorem combine {a b c D t q e A C α β ξ j r E G H u v : ℝ}
    (hα : 0 ≤ α) (hE : 0 ≤ E) (hH : 0 ≤ H) (hj : 1 ≤ j)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hb : t ≤ b)
    (hbudget : A+α*C+β*b+ξ*D ≤ a+α*c)
    (hflow : r*C+j*(c-C) ≤ a-E*q+G*t+H*e)
    (hq : 4*a-1+4*t ≤ 6*q) (he : e ≤ 2/3*(b-t)+2*D)
    (hξ : 2*α*H ≤ ξ) (hA : A+E*(1-4*A)/6 = r*C) (hid : 3*α-2*E*α = -1)
    (hu : (3*j-1)*u ≤ 3*j*β-3*α*(2*H/3))
    (hv : (3*j-1)*v ≤ 3*j*β-3*α*(G-2*E/3)) :
    A + u*(b-t) + v*t ≤ a := by
  have hj' : 0 < j := by linarith
  have hbt := sub_nonneg.mpr hb
  have hd : 2*α*H ≤ j*ξ :=
    hξ.trans (le_mul_of_one_le_left (le_trans (by positivity) hξ) hj)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 3*j-1)
  linear_combination 3*j*hbudget + 3*α*hflow + α*E/2*hq + 3*α*H*he +
    (b-t)*hu + t*hv + 3*D*hd + (a-A)*hid + 3*α*hA

theorem bound (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) (big : target k ≤ F.card)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X) :
    (A k : ℝ) + (s₀ k : ℝ)*(density (univ \ F) (k+1) - three (tri F)) +
      (s₁ k : ℝ)*three (tri F) ≤ density F k := by
  obtain ⟨budget,_,_,hc⟩ := Cap.improved hk hf hu big
  obtain ⟨j,hj,hf'⟩ := flow hk hu hy hc.le
  have h : (4:ℚ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ lam k := by
    unfold lam
    exact (one_le_div (by linarith : 0 < (k:ℚ)-2)).mpr (by linarith)
  have hj' : 1 ≤ j := by rcases hj with rfl|rfl <;> first | exact hl | exact le_rfl
  have hs (p : ℚ) : (3*j-1)*EK.Finite.F k p ≤ 3*j*beta k (height k) - 3*alpha k*p := by
    rw [← slope_iff hj']
    rcases hj with rfl|rfl
    · exact min_le_left _ _
    exact min_le_right _ _
  have hs₀ := Rat.cast_le (K := ℝ) |>.mpr (hs (2*EK.Finite.H k/3))
  have hs₁ := Rat.cast_le (K := ℝ) |>.mpr (hs (3*gamma k/5-2*E k/3))
  change (( (3*j-1)*s₀ k : ℚ) : ℝ) ≤ _ at hs₀
  change (( (3*j-1)*s₁ k : ℚ) : ℝ) ≤ _ at hs₁
  obtain ⟨ξ,A',id⟩ := slope_data hk
  have hξ := Rat.cast_le (K := ℝ) |>.mpr ξ
  have hA := congrArg (Rat.cast : ℚ → ℝ) A'
  have hid := congrArg (Rat.cast : ℚ → ℝ) id
  push_cast at hs₀ hs₁ hξ hA hid hf'
  have ha : 0 ≤ alpha k := by unfold alpha; positivity
  have he : 0 ≤ E k := by unfold E; positivity
  have hH : 0 ≤ EK.Finite.H k := by
    have : 0 ≤ lam k := by linarith
    unfold EK.Finite.H
    positivity
  have counts := counting (by omega) hf hu
  simp only [← density_avg] at counts
  obtain ⟨_,_,hp,_,_,hq,_,ht,hb,he',_,_⟩ := counts
  unfold Cap.Budget at budget
  exact combine (Rat.cast_nonneg.mpr ha) (Rat.cast_nonneg.mpr he) (Rat.cast_nonneg.mpr hH)
    (by exact_mod_cast hj' : (1:ℝ) ≤ j) (density_nonneg _ _) ht hb budget hf'
    (by linarith only [hp,hq]) he' hξ hA hid hs₀ hs₁

theorem weak_bound (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) (big : target k ≤ F.card)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X) :
    (A k : ℝ) + 1 * density (univ \ F) (k+1) ≤ density F k := by
  obtain ⟨h₀,h₁⟩ := unit_slopes hk
  obtain ⟨ht,hb,_,_⟩ := Cap.count hk hf hu
  have h₀' : (1:ℝ) ≤ s₀ k := by exact_mod_cast h₀
  have h₁' : (1:ℝ) ≤ s₁ k := by exact_mod_cast h₁
  linarith only [bound hk hf hu big hy, mul_le_mul_of_nonneg_right h₀' (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right h₁' ht]

theorem large_bound (hk : 64 ≤ k) (hf : NoFour F) (hu : Up F) (big : target k ≤ F.card)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X) :
    (A k : ℝ) + 276/100*(density (univ \ F) (k+1) - three (tri F)) +
      345/100*three (tri F) ≤ density F k := by
  obtain ⟨h₀,h₁⟩ := large_slopes hk
  have h : 4 ≤ k := by omega
  obtain ⟨ht,hb,_,_⟩ := Cap.count h hf hu
  have h₀' : (276:ℝ)/100 ≤ s₀ k := by simpa using (Rat.cast_le (K := ℝ) |>.mpr h₀)
  have h₁' : (345:ℝ)/100 ≤ s₁ k := by simpa using (Rat.cast_le (K := ℝ) |>.mpr h₁)
  exact le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h₀' (sub_nonneg.mpr hb)))
    (mul_le_mul_of_nonneg_right h₁' ht)) (bound h hf hu big hy)

theorem finite_bound (hk : 4 ≤ k) (hz : k ≤ 63) (hf : NoFour F) (hu : Up F)
    (big : target k ≤ F.card) (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X)
    (y : ℚ) (hy₀ : 0 ≤ y)
    (hyt : (y : ℝ)*density (univ \ F) (k+1) ≤ three (tri F)) :
    (A k : ℝ) + (EK.Finite.delta k y : ℝ)*density (univ \ F) (k+1) ≤ density F k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h₁,_⟩ := checks k hk hz
  have h₁' : (s₀ k : ℝ) ≤ s₁ k := by exact_mod_cast h₁
  have hd := Rat.cast_le (K := ℝ) |>.mpr (slope_lower k hk hz y hy₀)
  push_cast at hd
  linarith only [bound hk hf hu big hy, mul_le_mul_of_nonneg_right hd
    (density_nonneg (univ \ F) (k+1)), mul_le_mul_of_nonneg_left hyt (sub_nonneg.mpr h₁')]

end EK.Slope
