module

public import Joined.Location.EndBandScale

@[expose] public section

namespace Window.Location

open Finset

/-- On the clipping band the rank secant has its finite slope, and
the complement is outside the Bernstein cutoff. -/
theorem clipping_band_geometry {r d B i : ℕ} (hr : 8 ≤ r) (hd : 0 < d)
    (hB : 0 < B) (hi : 2*i ≤ B) (hs : 1 ≤ (B:ℝ)/r)
    (hE : 4*((i:ℝ)/r)/((B:ℝ)/r)^(1/3:ℝ)+8*((i:ℝ)/r)^2/((B:ℝ)/r) ≤ 1/2) :
    let s := (B:ℝ)/r
    ∃ lo h : ℕ, h ≤ B-i ∧
      (∀ k, lo ≤ k → k < h → 4*(i:ℝ)*|(k:ℝ)-s|/B+
        8*((d:ℝ)/(r*d:ℕ))*(i:ℝ)^2/B ≤ 1/2) ∧
      (∀ k, lo ≤ k → k < h → 4*k ≤ B) ∧
      (∀ j ∈ range (d+1) \ Icc lo h, s^(2/3:ℝ) ≤ |(j:ℝ)-s|) := by
  intro s
  let w := s^(2/3:ℝ)
  let lo := ⌈s-w⌉₊
  let h := ⌊s+w⌋₊
  have hS : 0 < s := zero_lt_one.trans_le hs
  have hW : 0 ≤ w := Real.rpow_nonneg hS.le _
  have hW' : w ≤ s := by
    exact (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hUpper : (h:ℝ) ≤ s+w := Nat.floor_le (by positivity)
  have hLower : s-w ≤ (lo:ℝ) := Nat.le_ceil _
  have hR : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hR' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hBs : (B:ℝ) = (r:ℝ)*s := by unfold s; field_simp
  have hH : (4:ℝ)*h ≤ B :=
    by nlinarith only [hUpper,hW',hBs,mul_le_mul_of_nonneg_right hR' hS.le]
  have hH' : 4*h ≤ B := by exact_mod_cast hH
  have hP : (d:ℝ)/(r*d:ℕ) = 1/(r:ℝ) := by
    have hD : (0:ℝ) < d := by exact_mod_cast hd
    push_cast
    field_simp
  refine ⟨lo,h,by omega,?_,?_,?_⟩
  · intro k hk hh
    have hk' : (lo:ℝ) ≤ k := by exact_mod_cast hk
    have hh' : (k:ℝ) ≤ h := by exact_mod_cast hh.le
    have hK : |(k:ℝ)-s| ≤ w := abs_le.mpr ⟨by linarith only [hLower,hk'],by linarith only [hUpper,hh']⟩
    rw [hP]
    have hS' : 1/(r:ℝ)*B = s := by unfold s; ring
    have hF := end_band_frequency_error r B i k hR (by exact_mod_cast hB) (by positivity) hK
    rw [hS'] at hF
    exact hF.trans hE
  · intro k _ hh
    exact (Nat.mul_le_mul_left 4 hh.le).trans hH'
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
