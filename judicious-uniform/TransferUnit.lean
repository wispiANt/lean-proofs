module

public import BlockCosts

@[expose] public section

/-! Normalize first: the large power in the transfer unit has base
4h(1-h), avoiding products of huge and tiny numbers in the checker. -/
namespace TwoColours.Cells.Quad
open Reduced Set

variable {r j L H : ℕ} {h : ℝ}

lemma unit_eq (hj : j < r-1) (hh : 0 < h) (hq : h < 1) :
    unit r j h =
      (4*h*(1-h))^r * ((r-1-1).choose j : ℝ) /
        ((↑(r-1:ℕ):ℝ)^j * (↑(r-1-j:ℕ):ℝ) * h^2 * (1-h)^(j+1)) := by
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hm : 0 < (↑(r-1-j:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1-j by omega)
  have hq' := sub_pos.mpr hq
  have he : h^r = h^(r-1-1)*h^2 := by rw [← pow_add,show r-1-1+2 = r by omega]
  have hf : (1-h)^r = (1-h)^(r-1-j-1)*(1-h)*(1-h)^(j+1) := by
    rw [← pow_succ,← pow_add,show r-1-j-1+1+(j+1) = r by omega]
  rw [unit,transferFactor,weight,mul_pow (4*h),mul_pow 4,he,hf]
  field_simp

def base (a : Fr) := ((Fr.nat 4).mul a).mul ((Fr.nat 1).sub a)

private lemma base_val {a : Fr} (ha : a.val ≤ 1) :
    (base a).val = 4*a.val*(1-a.val) := by
  simp [base,max_eq_right (sub_nonneg.mpr ha)]

def unitLo (L H j prec : ℕ) (a b : Fr) :=
  let p := ((base a).lo (base b)).powFloor (H+1) prec
  let d := (((Fr.nat H).pow j).mul (Fr.nat (H-j))).mul (b.pow 2)
  (p.mul (Fr.chooseFr (L-1) j)).div (d.mul (((Fr.nat 1).sub a).pow (j+1)))

theorem unitLo_ok {a b : Fr} (prec : ℕ) (hj : j < r-1)
    (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (hh : 0 < h) (hq : h < 1) (he : h ∈ Icc a.val b.val) (hb : b.val ≤ 1) :
    (unitLo L H j prec a b).val ≤ unit r j h := by
  have ha := he.1.trans hq.le
  have hq' := sub_pos.mpr hq
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hm : 0 < (↑(r-1-j:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1-j by omega)
  have hc : ((base a).lo (base b)).val ≤ 4*h*(1-h) := by
    rw [Fr.vlo,base_val ha,base_val hb]
    rcases le_total h (1/2) with h'|h'
    · exact min_le_of_left_le (by nlinarith [he.1,sq_nonneg (a.val-h)])
    · exact min_le_of_right_le (by nlinarith [he.2,sq_nonneg (h-b.val)])
  have hd := (Fr.powFloor_le ((base a).lo (base b)) (H+1) prec).trans
    ((pow_le_pow_left₀ (Fr.nn _) hc _).trans (pow_le_pow_of_le_one (by positivity)
      (by nlinarith [sq_nonneg (2*h-1)]) (show r ≤ H+1 by omega)))
  have hch := Nat.choose_le_choose j (show L-1 ≤ r-1-1 by omega)
  have := (((base a).lo (base b)).powFloor (H+1) prec).nn
  simp only [unitLo,Fr.vmul,Fr.vdiv,Fr.vpow,Fr.vsub,Fr.vnat,Nat.cast_one,Fr.chooseFr_val,
    max_eq_right (sub_nonneg.mpr ha),unit_eq hj hh hq]
  gcongr <;> first | exact he.1 | exact he.2

end TwoColours.Cells.Quad

namespace TwoColours.Cells.Quad
open Reduced Set

/-- Both transfer indices on one interval of 32,768 ranks. -/
theorem unit_pilot {r : ℕ} (hr : 32768 ≤ r) (hu : r ≤ 65535)
    {h : ℝ} (hh : h ∈ Icc (0.499:ℝ) 0.501) :
    1/20000 ≤ unit r 1 h ∧ 1/40000 ≤ unit r 2 h := by
  let a := Fr.frac 499 1000
  let b := Fr.frac 501 1000
  have ha : a.val = 0.499 := by norm_num [a,Fr.frac]
  have hb : b.val = 0.501 := by norm_num [b,Fr.frac]
  have he : h ∈ Icc a.val b.val := by rwa [ha,hb]
  have bound (j : ℕ) (hj : j ≤ 2) :=
    unitLo_ok (r := r) (L := 32767) (H := 65534) (j := j) (2^64)
      (by omega) (by omega) (by omega)
      (by linarith [hh.1] : 0 < h) (by linarith [hh.2]) he (by rw [hb]; norm_num)
  constructor
  · apply le_trans _ (bound 1 (by decide))
    have h1 : (Fr.frac 1 20000).le (unitLo 32767 65534 1 (2^64) a b) := by decide +kernel
    rw [Fr.vle,show (Fr.frac 1 20000).val = 1/20000 by norm_num [Fr.frac]] at h1
    exact h1
  · apply le_trans _ (bound 2 (by decide))
    have h2 : (Fr.frac 1 40000).le (unitLo 32767 65534 2 (2^64) a b) := by decide +kernel
    rw [Fr.vle,show (Fr.frac 1 40000).val = 1/40000 by norm_num [Fr.frac]] at h2
    exact h2

end TwoColours.Cells.Quad
