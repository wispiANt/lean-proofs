module

public import GeneralPosition.Blend

@[expose] public section

namespace Cascade.Scalar

def overhead (c an ad U m P Q : ℕ) : Bool :=
  decide ((8 < c ∨ (1000*m+U)*grid + 1000000*P ≤ 1997000*grid) ∧
    ((1000*m+U)*an+1000000*(c+1)*ad)*grid + 1000000*Q*an ≤ 1997000*grid*an)

variable {c an ad U m P Q D N : ℕ} {t x : ℝ}

theorem overhead_sound (h : overhead c an ad U m P Q = true) (ha : 0 < an)
    (hx : 0 ≤ x) (hd : x ≤ D) (he : ad*x = an*t) (hfull : 8 < c → x = D) :
    (m:ℝ)*D/1000+blend D x P Q + (U:ℝ)*D/1000000 + ((c:ℝ)+1)*t ≤ 1.997*D := by
  simp only [overhead,decide_eq_true_eq] at h
  have hh : ((1000*(m:ℝ)+U)*an+1000000*((c:ℝ)+1)*ad)*grid + 1000000*Q*an ≤
      1997000*(grid:ℝ)*an := by exact_mod_cast h.2
  have h0 : ((1000*(m:ℝ)+U)*grid+1000000*P)*((D:ℝ)-x) ≤
      1997000*(grid:ℝ)*(D-x) := by
    rcases h.1 with hc|hp
    · rw [hfull hc,sub_self,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hd)
    exact_mod_cast hp
  have hg := grid_pos
  unfold blend
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < an by positivity)
  linarith only [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) an),
    mul_le_mul_of_nonneg_right hh hx,congrArg (fun z => ((c:ℝ)+1)*grid*z) he]

theorem fit (h : overhead c an ad U m P Q = true) (ha : 0 < an)
    (hx : 0 ≤ x) (hd : x ≤ D) (he : ad*x = an*t) (hfull : 8 < c → x = D)
    (hc : c ≤ 23) (hD : 400000 ≤ D)
    (hN : 1.998*D ≤ (N:ℝ)+(U:ℝ)*D/1000000+((c:ℝ)+1)*(13+t)) :
    (m:ℝ)*D/1000+blend D x P Q ≤ N := by
  have hc' : (c:ℝ) ≤ 23 := by exact_mod_cast hc
  have hD' : (400000:ℝ) ≤ D := by exact_mod_cast hD
  linarith only [hc',hD',hN,overhead_sound h ha hx hd he hfull]

end Cascade.Scalar
