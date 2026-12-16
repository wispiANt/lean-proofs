module
public import FK.MixedRows

@[expose] public section
noncomputable section
namespace FK.Mixed
open EMC Finset

variable {e m h a B r x D E z : ℝ}

private theorem test_sq {α : Type*} {A : Finset α} {T V : α → ℝ}
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1) (hV : ∀ X ∈ A, T X = 1 → h ≤ V X)
    (hTe : avg A T = e) (he : 0 < e) (hVm : avg A V = m)
    (hm : m < h) (hv : avg A (fun X => (V X - m)^2) ≤ B) :
    e*(h-m)^2 ≤ (1-e)*B := by
  have hB : 0 ≤ B := le_trans (by
    rw [avg]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hv
  have hsq (b : ℝ) (hb : 0 < b) := (centered_square hb hT hV hTe he hVm).trans
    (add_le_add_left hv _)
  have hp := sub_pos.mpr hm
  have he' : e < 1 := by
    by_contra! hl
    let b := (B+1)/(2*(h-m)*e)
    have hb : 0 < b := by unfold b; positivity
    have heq : b*(2*(h-m)*e) = B+1 := div_mul_cancel₀ _ (by positivity)
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b^2*e by positivity)
      (sub_nonpos.mpr hl)
    linarith only [heq,hsq b hb,hn]
  have hp' := sub_pos.mpr he'
  have hc := hsq ((h-m)/(1-e)) (by positivity)
  field_simp at hc
  linarith only [hc]

private theorem cert_pos (hc : checks h a B D E z) (hx : 0 ≤ x)
    (hxr : x ≤ r/2) (hz : r - 18*x/29 < z) :
    0 < val h a B (max E (r-D)) r x := by
  obtain ⟨_,_,_,_,h₀,h₁,h₂⟩ := hc
  by_cases he : r ≤ D+E
  · obtain ⟨s,hs,hs',hr⟩ := interp_exists (show 0 ≤ r by linarith) he
    rw [max_eq_left (by linarith),hr]
    have h := region_pos h₀ hs hs' (x := x) (by simpa [interp]) (by rw [← hr]; exact hxr)
    rwa [show interp s E E = E by unfold interp; ring] at h
  rw [max_eq_right (by linarith)]
  by_cases hh : r ≤ z
  · obtain ⟨s,hs,hs',hr⟩ := interp_exists (not_le.mp he).le hh
    have h := region_pos h₁ hs hs' (x := x) (by simpa [interp]) (by rw [← hr]; exact hxr)
    rw [hr]
    rwa [show interp s E (z-D) = interp s (D+E) z-D by unfold interp; ring] at h
  obtain ⟨s,hs,hs',hr⟩ := interp_exists (not_le.mp hh).le (show r ≤ z*29/20 by linarith)
  have hl : interp s 0 (z*29/20/2) ≤ x := by
    unfold interp at hr ⊢
    linarith only [hr,hz]
  have h := region_pos h₂ hs hs' hl (by rw [← hr]; exact hxr)
  rw [hr]
  rwa [show interp s (z-D) (z*29/20-D) = interp s z (z*29/20)-D by unfold interp; ring] at h

theorem small_scalar {α : Type*} {A : Finset α} {T V : α → ℝ}
    (hc : checks h a B D E z)
    (hT : ∀ X ∈ A, T X = 0 ∨ T X = 1) (hV : ∀ X ∈ A, T X = 1 → h ≤ V X)
    (hTe : avg A T = e) (he : 0 < e) (hre : r ≤ e+D) (he' : E ≤ e)
    (hx : 0 ≤ x) (hxr : x ≤ r/2) (hm : m = r + (4*h-2)*x)
    (hVm : avg A V = (1+a)*m)
    (hv : avg A (fun X => (V X - (1+a)*m)^2) ≤ B*(m-4*h*(1-h)*x-m^2)) :
    z ≤ r - 18*x/29 := by
  by_contra! hz
  have hp := cert_pos hc hx hxr hz
  obtain ⟨ha,_,hb,hu,_⟩ := hc
  have hl : (1+a)*m < h := by
    apply lt_of_le_of_lt _ hu
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hr : r ≤ z*29/20 := by linarith
    linarith only [hm,hr,mul_le_mul_of_nonneg_left hxr hb,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 2*h by linarith)]
  have ht := test_sq hT hV hTe he hVm hl hv
  have hn : 0 ≤ B*(m-4*h*(1-h)*x-m^2) := le_trans (by
    rw [avg]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hv
  have hm' : max E (r-D) ≤ e := max_le he' (by linarith)
  unfold val pol at hp
  rw [← hm] at hp
  linarith only [hp, ht, mul_le_mul_of_nonneg_right hm' hn,
    mul_le_mul_of_nonneg_right hm' (sq_nonneg (h-(1+a)*m))]

end FK.Mixed
