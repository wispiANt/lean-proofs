module

public import GeneralPosition.Upper
public import GeneralPosition.Blend

@[expose] public section

namespace Cascade.Failure
open Scalar
variable {d r k c an ad a m : ℕ} (f : Failure d r k) {x t : ℝ}

theorem middle_raw (hd : 0 < an) (he : ad*x = an*t)
    (hx : 0 ≤ x) (hu : x ≤ transverse f.X f.x)
    (hD : 400000 ≤ transverse f.X f.x) (hs : transverse f.X f.x ≤ 10^36*c^8)
    (ha : a*200*(10^36*c^8)*ad ≤ grid*an) :
    f.Credit c t (5*(transverse f.X f.x:ℝ)/1000) (amount a x*t) := by
  apply raw
  let D := transverse f.X f.x
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by unfold D; omega)
  have hh : a*200*D*ad ≤ grid*an :=
    (Nat.mul_le_mul_right ad (Nat.mul_le_mul_left _ hs)).trans ha
  have hl : (a:ℝ)*200*D*ad ≤ (grid:ℝ)*an := by exact_mod_cast hh
  have hg := grid_pos
  have hi : x^2 ≤ (D:ℝ)^2 := pow_le_pow_left₀ hx hu 2
  change _ ≤ 5*(D:ℝ)/1000
  unfold amount
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (an:ℝ)*D by positivity)
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ (grid:ℝ)*an by positivity),
    congrArg (fun z => (a:ℝ)*D*x*z) he]

theorem middle_tree (h : f.Tree) (hc : 7 ≤ c) (hs : 10^36*c^8 < transverse f.X f.x)
    (hd : 0 < ad) (he : ad*x = an*t) (ht : 0 ≤ t)
    (ht' : (transverse f.X f.x:ℝ) ≤ 64*(c:ℝ)^2*t)
    (ha : a*16384*an ≤ grid*c*ad) (hm : 2000 ≤ m*c) :
    f.Credit c t ((m:ℝ)*transverse f.X f.x/1000) (amount a x*t) := by
  intro J Y L hl hg hf hn hj hM
  have hm' : 2000 ≤ (m:ℝ)*c := by exact_mod_cast hm
  have hh : 2*(transverse f.X f.x:ℝ)/c ≤ (m:ℝ)*transverse f.X f.x/1000 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) (transverse f.X f.x))]
  apply le_trans _ (h c hc hs t ht ht' hl hg hf hn hj (hh.trans hM))
  apply mul_le_mul_of_nonneg_right _ ht
  have ha' : (a:ℝ)*16384*an ≤ (grid:ℝ)*c*ad := by exact_mod_cast ha
  have hp := grid_pos
  unfold amount
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (ad:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right ha' ht,congrArg (fun z => (a:ℝ)*z) he]

end Cascade.Failure
