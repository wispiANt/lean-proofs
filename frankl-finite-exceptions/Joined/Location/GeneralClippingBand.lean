module

public import Joined.Location.ClippingBand

@[expose] public section

namespace Window.Location

open Finset

/-- The central rank band on a general dilute mesh. In particular,
the original width need not be an exact multiple of d. -/
theorem clipping_band_general {L d B i : ℕ} (hL : 0 < d) (hd : 8*d ≤ L)
    (hB : 0 < B) (hi : 2*i ≤ B) (hs : 1 ≤ (d:ℝ)/L*B)
    (hE : let p := (d:ℝ)/L; let s := p*B
      4*(i*p)/s^(1/3:ℝ)+8*(i*p)^2/s ≤ 1/2) :
    let s := (d:ℝ)/L*B
    ∃ lo h : ℕ, h ≤ B-i ∧
      (∀ k, lo ≤ k → k < h → 4*(i:ℝ)*|(k:ℝ)-s|/B+
        8*((d:ℝ)/L)*(i:ℝ)^2/B ≤ 1/2) ∧
      (∀ k, lo ≤ k → k < h → 4*k ≤ B) ∧
      (∀ j ∈ range (d+1) \ Icc lo h, s^(2/3:ℝ) ≤ |(j:ℝ)-s|) := by
  intro s
  let p := (d:ℝ)/L
  let w := s^(2/3:ℝ)
  let lo := ⌈s-w⌉₊
  let h := ⌊s+w⌋₊
  have hd' : (0:ℝ) < d := by exact_mod_cast hL
  have hL₀ : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hP : 0 < p := div_pos hd' hL₀
  have hP' : p ≤ 1/8 := by
    apply (div_le_iff₀ hL₀).2
    have he : (8:ℝ)*d ≤ L := by exact_mod_cast hd
    linarith only [he]
  have hB₀ : (0:ℝ) < B := by exact_mod_cast hB
  have hS : 0 < s := zero_lt_one.trans_le hs
  have hW : 0 ≤ w := Real.rpow_nonneg hS.le _
  have hW' : w ≤ s := by
    exact (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hUpper : (h:ℝ) ≤ s+w := Nat.floor_le (by positivity)
  have hLower : s-w ≤ (lo:ℝ) := Nat.le_ceil _
  have hBs : (B:ℝ) = (1/p)*s := by
    change (B:ℝ) = (1/p)*(p*(B:ℝ))
    field_simp
  have hP₁ : (8:ℝ) ≤ 1/p := (le_div_iff₀ hP).2 (by linarith only [hP'])
  have hH : (4:ℝ)*h ≤ B :=
    by nlinarith only [hUpper,hW',hBs,mul_le_mul_of_nonneg_right hP₁ hS.le]
  have hH' : 4*h ≤ B := by exact_mod_cast hH
  refine ⟨lo,h,by omega,?_,?_,?_⟩
  · intro k hk hh
    have hk' : (lo:ℝ) ≤ k := by exact_mod_cast hk
    have hh' : (k:ℝ) ≤ h := by exact_mod_cast hh.le
    have hK : |(k:ℝ)-s| ≤ w := abs_le.mpr ⟨by linarith only [hLower,hk'],by linarith only [hUpper,hh']⟩
    have hp' : (0:ℝ) < 1/p := div_pos zero_lt_one hP
    have he : (B:ℝ)/(1/p) = s := by rw [hBs,mul_div_cancel_left₀ _ hp'.ne']
    have he' : (1:ℝ)/(1/p) = p := by field_simp
    have he'' : (i:ℝ)/(1/p) = i*p := by field_simp
    have hband := end_band_frequency_error (1/p) B i k hp' hB₀ (Nat.cast_nonneg _) (he.symm ▸ hK)
    rw [he,he',he''] at hband
    exact hband.trans hE
  · intro k _ hk
    exact (Nat.mul_le_mul_left 4 hk.le).trans hH'
  · intro j hj
    have hj' : j ∉ Icc lo h := (mem_sdiff.mp hj).2
    by_cases hj₀ : j < lo
    · have he : (j:ℝ) < s-w := Nat.lt_ceil.mp hj₀
      exact (by linarith only [he] : w ≤ -((j:ℝ)-s)).trans (neg_le_abs _)
    · have hj₁ : h < j := by
        by_contra! hh
        exact hj' (mem_Icc.mpr ⟨le_of_not_gt hj₀,hh⟩)
      have he := Nat.lt_of_floor_lt hj₁
      exact (by linarith only [he] : w ≤ (j:ℝ)-s).trans (le_abs_self _)

end Window.Location
