module

public import CanonicalPrice

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b p L : ℝ}

def coeff (r : ℕ) (a b p : ℝ) := r * tilt0 r a b p / (a/b)

namespace Split
variable (s : Split a b)
include s

lemma tilt_le (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) : tilt0 r a b p ≤ a/b := by
  have ht := div_pos s.ha s.hb
  have hw := pow_pos (div_pos s.hb (sub_pos.mpr hp.2)) r
  have hd : 0 < (b/(1-p))^r+a/b-1 := by linarith [s.lo]
  unfold tilt0
  dsimp only
  rw [div_le_iff₀ (div_pos hd ht),mul_div_cancel₀ _ ht.ne']
  linarith [s.lo]

lemma tilt_ge (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) (h : a ≤ p) : 1 ≤ tilt0 r a b p := by
  have ht := div_pos s.ha s.hb
  have hw := one_le_pow₀ ((le_div_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith [s.sum]) :
    1 ≤ b/(1-p)) (n := r)
  have hd : 0 < (b/(1-p))^r+a/b-1 := by linarith
  unfold tilt0
  dsimp only
  rw [le_div_iff₀ (div_pos hd ht),one_mul,div_le_iff₀ ht]
  nlinarith [s.lo]

lemma coeff_bounds (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    coeff r a b p ∈ Icc (0:ℝ) r := by
  have ht := div_pos s.ha s.hb
  exact ⟨div_nonneg (mul_nonneg (by positivity) (s.canonical_eq r hp).1) ht.le,
    (div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left (s.tilt_le r hp) (by positivity))⟩

lemma gain (hL : 32 ≤ L) (hr : L^2 = r) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : a+b/(r*L) ≤ p) : 1+(a/b)*(1+a/b)/(13*L) ≤ tilt0 r a b p := by
  have hl : 0 < L := by linarith
  have hr' : 0 < (r:ℝ) := by nlinarith
  have hb := s.hb
  have ht := div_pos s.ha s.hb
  have hq := sub_pos.mpr hp.2
  have hpa : a ≤ p := (le_add_of_nonneg_right (by positivity : 0 ≤ b/(r*L))).trans h
  have hs : 1 + 1/(r*L) ≤ b/(1-p) := by
    rw [le_div_iff₀ hq,add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [s.sum,h,div_le_div_of_nonneg_right
      (show 1-p ≤ b by linarith [s.sum]) (by positivity : (0:ℝ) ≤ r*L)]
  have hw : 1+1/L ≤ (b/(1-p))^r := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs r)
    have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(r*L) by
      linarith [show (0:ℝ) ≤ 1/(r*L) by positivity]) r
    rwa [show (r:ℝ)*(1/(r*L)) = 1/L by field_simp] at he
  let w := (b/(1-p))^r
  have hx : 1 ≤ L*(w-1) := by
    rw [mul_comm,← div_le_iff₀ hl]
    linarith only [show 1+1/L ≤ w from hw]
  let t := a/b
  have ht0 : 4/3 ≤ t := s.lo
  have ht1 : t ≤ 2 := s.hi
  have ht2 := mul_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr ht1)
  have bound : t*(1+t)*(t+1/32) ≤ 13*(t-1) := by
    linarith only [ht0,ht2,mul_nonneg (show 0 ≤ t by linarith) ht2]
  have hd : 0 < w+t-1 := by linarith [show 1+1/L ≤ w from hw,one_div_pos.mpr hl]
  change 1+t*(1+t)/(13*L) ≤ w/((w+t-1)/t)
  have htpos : 0 < t := ht
  rw [le_div_iff₀ (div_pos hd htpos),← mul_div_assoc,div_le_iff₀ htpos]
  have hs1 : w-1 ≤ L*(w-1)/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL
      (show 0 ≤ w-1 by linarith [show 1+1/L ≤ w from hw,one_div_pos.mpr hl])]
  have hs2 : w+t-1 ≤ (t+1/32)*(L*(w-1)) := by
    linarith only [hs1,mul_le_mul_of_nonneg_left hx htpos.le]
  have hx' := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ t*(1+t))
  have hy := mul_le_mul_of_nonneg_right bound (show 0 ≤ L*(w-1) by linarith)
  field_simp
  linarith only [hx',hy]

lemma coeff_lower (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) (h : a ≤ p) :
    r*b*tilt0 r a b p ≤ p*coeff r a b p := by
  have ha := s.ha
  have hb := s.hb
  have hn := (s.canonical_eq r hp).1
  exact le_trans (le_of_eq (by unfold coeff; field_simp))
    (mul_le_mul_of_nonneg_right h (s.coeff_bounds r hp).1)

lemma high_slope (hL : 32 ≤ L) (hr : L^2 = r) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : a+b/(r*L) ≤ p) :
    (a/b)*L/13 ≤ p*coeff r a b p - (↑(r-1:ℕ):ℝ)*(1-p) := by
  have hl : 0 < L := by linarith
  have hb := s.hb
  have hpa : a ≤ p := (le_add_of_nonneg_right (by positivity : 0 ≤ b/(r*L))).trans h
  have h1 := (mul_le_mul_of_nonneg_left (s.gain hL hr hp h)
    (by positivity : (0:ℝ) ≤ r*b)).trans (s.coeff_lower r hp hpa)
  have h2 := mul_le_mul (show (↑(r-1:ℕ):ℝ) ≤ r by exact_mod_cast Nat.sub_le r 1)
    (show 1-p ≤ b by linarith [s.sum]) (sub_pos.mpr hp.2).le (Nat.cast_nonneg r)
  have he : (r:ℝ)*b*(1+(a/b)*(1+a/b)/(13*L)) = r*b+(a/b)*L/13 := by
    rw [← hr]
    field_simp
    linear_combination a*s.sum
  linarith only [h1,h2,he]

end Split
end AllColours.Large
