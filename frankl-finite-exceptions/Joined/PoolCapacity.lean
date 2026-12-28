module

public import Joined.ComplementLengths

@[expose] public section

open Window Finset

namespace WindowRanks

/-- Enough labels are available for equal-sized prescribed pools at both
parts of the moved split. The inside budget uses the exact short-target
excess, and the outside budget uses the central outside population. -/
theorem pool_capacity_of_short_targets (r K g m N s h j z R : ℕ)
    (hh : 0 < h) (hhr : h ≤ r) (hR : 0 < R)
    (hs : 1 ≤ s) (hsmall : 4 * R * s ≤ K) (hcount : 4 * R * h ≤ r)
    (hinside : r * K ≤ m) (houtside : r * g ≤ 2 * N)
    (hexcess : h * j = (r-h)*s + z) (hz : z ≤ r) :
    R * (K+j) ≤ m / h ∧ R * (g-j) ≤ N / h := by
  have hcount' : (4*R*h)*K ≤ r*K := Nat.mul_le_mul_right K hcount
  have hsmul : (4*R*s)*r ≤ K*r := Nat.mul_le_mul_right r hsmall
  have hj : h*j ≤ 2*r*s := by
    rw [hexcess]
    calc
      _ ≤ r*s + r*s := Nat.add_le_add (Nat.mul_le_mul_right s (Nat.sub_le ..))
        (hz.trans (by simpa using Nat.mul_le_mul_left r hs))
      _ = _ := by ring
  have hj' : (4*R)*(h*j) ≤ (4*R)*(2*r*s) := Nat.mul_le_mul_left (4*R) hj
  have hi : 4 * (R*(K+j)*h) ≤ 3*(r*K) := by
    have hx : 4 * (R*h*K) ≤ r*K := by simpa only [mul_assoc] using hcount'
    have hy : 4 * (R*h*j) ≤ 2*(r*K) := by
      calc
        _ = (4*R)*(h*j) := by ring
        _ ≤ (4*R)*(2*r*s) := hj'
        _ = 2*((4*R*s)*r) := by ring
        _ ≤ 2*(K*r) := Nat.mul_le_mul_left 2 hsmul
        _ = _ := by ring
    calc
      _ = 4*(R*h*K) + 4*(R*h*j) := by ring
      _ ≤ r*K + 2*(r*K) := Nat.add_le_add hx hy
      _ = _ := by ring
  have ho : 4*(R*(g-j)*h) ≤ 2*N := by
    calc
      _ = (4*R*h)*(g-j) := by ring
      _ ≤ (4*R*h)*g := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ ≤ r*g := Nat.mul_le_mul_right g hcount
      _ ≤ _ := houtside
  constructor
  · apply (Nat.le_div_iff_mul_le hh).mpr
    omega
  · apply (Nat.le_div_iff_mul_le hh).mpr
    omega

/-- Uniformly in j, the total entropy budget of the short targets is
at most 3cr, including the case where the ceiling makes h = 1. -/
theorem short_target_total_cost (r s j : ℕ) (hr : 4000 ≤ r) (hs : 1 ≤ s)
    (hj : 4000 * s ≤ j) (c A : ℝ) (hc : 0 ≤ c)
    (hA : A ≤ c * min ((j : ℝ) / s) r) :
    (shortTargetCount r s j : ℝ) * A ≤ 3 * c * r := by
  let h := shortTargetCount r s j
  obtain ⟨hh,_,_,_,_,hceil⟩ := upper_tail_target_numbers r s j hr hs hj
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h₁ : A ≤ c * ((j : ℝ) / s) := hA.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
  have h₂ : A ≤ c * r := hA.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
  have hmain : ((h : ℝ) - 1) * ((j : ℝ) / s) ≤ (1004 / 1000) * r := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hs').mpr
    exact hceil
  have hprod : ((h : ℝ) - 1) * A ≤ c * ((1004 / 1000) * r) := by
    calc
      _ ≤ ((h : ℝ) - 1) * (c * ((j : ℝ) / s)) :=
        mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hh')
      _ = c * (((h : ℝ) - 1) * ((j : ℝ) / s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain hc
  change (h : ℝ) * A ≤ 3 * c * r
  nlinarith only [hprod,h₂,mul_nonneg hc (Nat.cast_nonneg (α := ℝ) r)]

/-- The prescribed factor R can be arbitrarily large, by increasing the
cutoff coefficient C₀ independently of the remaining limits. -/
theorem short_target_count_small (r s j C R : ℕ)
    (hr : 4000 ≤ r) (hs : 1 ≤ s) (hj : C * s ≤ j)
    (hC : 4000 ≤ C) (hCR : 16 * R ≤ C) (hrR : 8 * R ≤ r) :
    4 * R * shortTargetCount r s j ≤ r := by
  have hj₀ := (Nat.mul_le_mul_right s hC).trans hj
  obtain ⟨hh,_,_,_,_,hceil⟩ := upper_tail_target_numbers r s j hr hs hj₀
  let h := shortTargetCount r s j
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hj' : (C : ℝ) * s ≤ j := by exact_mod_cast hj
  have hCR' : (16 : ℝ) * R ≤ C := by exact_mod_cast hCR
  have hrR' : (8 : ℝ) * R ≤ r := by exact_mod_cast hrR
  have h' : ((h : ℝ) - 1) * (C : ℝ) ≤ (1004 / 1000) * r := by
    apply le_of_mul_le_mul_right _ hs'
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hh')).trans hceil
  have h'' := (mul_le_mul_of_nonneg_left hCR' (sub_nonneg.mpr hh')).trans h'
  have hb : 4 * (R : ℝ) * (h : ℝ) ≤ r := by
    linarith only [show ((h : ℝ) - 1) * (16 * (R : ℝ)) ≤ (1004 / 1000) * r from h'',hrR',
      Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast hb

end WindowRanks
