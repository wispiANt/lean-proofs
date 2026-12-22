module

-- Adapted from erdos-frankl-cross EF.Steps (Apache-2.0). Local dependencies and above-half scope.
public import Many.WeightedSlots

@[expose] public section


/-! U §6. Scalar comparison for adjacent ratios in a complete group. -/
open Finset
namespace EF
namespace Steps

private theorem bern_pair (x y : ℝ) (X Y : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1-X*x-Y*y ≤ (1-x)^X * (1-y)^Y := by
  have h1 : 1-(X:ℝ)*x ≤ (1-x)^X := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) X
  have h2 : 1-(Y:ℝ)*y ≤ (1-y)^Y := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -y) (by linarith) Y
  have h3 : (1-y)^Y ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hy') (by linarith : 1-y ≤ 1)
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg (sub_nonneg.mpr hy') Y),
    h2,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (X:ℝ)*x)]

theorem scalar {E F A B a d : ℝ} {H j : ℕ}
    (hE : 0 < E) (e1 : E < 1) (f1 : F < 1)
    (ha : 0 ≤ a) (hd : 0 < d-a)
    (hA : A ≤ 1)
    (gap : 0 < A-B) (step : (A-B)*d ≤ 1)
    (mix : E*(1+(A-B)) = A) (fall : 0 ≤ B-F) (fall' : B-F ≤ 2*F*(A-B))
    (be : E*(d+1) ≤ a+1) (bf : F*(d+1) ≤ a)
    (num : (H:ℝ)*(a+1)+2*j*a+4 ≤ 2*(d-a)) :
    E*(1-E)^(H+1)*(1-F)^j < A*(1-A)^H*(1-B)^(j+1) := by
  let h := A-B
  let x := (A-E)/(1-E)
  let y := (B-F)/(1-F)
  have ep : 0 < 1-E := by linarith
  have fp : 0 < 1-F := by linarith
  have hp : 0 < h := gap
  have ae : A-E = E*h := by unfold h; linarith
  have x0 : 0 ≤ x := div_nonneg (by rw [ae];positivity) ep.le
  have x1 : x ≤ 1 := (div_le_one ep).mpr (by linarith)
  have y0 : 0 ≤ y := div_nonneg fall fp.le
  have y1 : y ≤ 1 := (div_le_one fp).mpr (by linarith)
  have xb : x*(d-a) ≤ h*(a+1) := by
    unfold x
    rw [div_mul_eq_mul_div,div_le_iff₀ ep,ae]
    linarith only [mul_le_mul_of_nonneg_left be hp.le]
  have yb : y*(d-a) ≤ 2*h*a := by
    unfold y
    rw [div_mul_eq_mul_div,div_le_iff₀ fp]
    change B-F ≤ 2*F*h at fall'
    linarith only [mul_le_mul_of_nonneg_right fall' hd.le,
      mul_le_mul_of_nonneg_left bf hp.le,mul_nonneg (mul_nonneg hp.le (by nlinarith : 0 ≤ F)) (by norm_num : (0:ℝ) ≤ 1)]
  have h3 : 3*h*(d-a) ≤ 4 := by
    change h*d ≤ 1 at step
    nlinarith
  have bound : H*x+j*y ≤ h*(2-3*h) := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left xb (Nat.cast_nonneg (α := ℝ) H),
      mul_le_mul_of_nonneg_left yb (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left num hp.le,mul_le_mul_of_nonneg_left h3 hp.le]
  have major : 1 < (1+h)^2*((1-x)^H*(1-y)^j) := by
    have h4 := bern_pair x y H j x0 x1 y0 y1
    have h5 : 1-h*(2-3*h) ≤ (1-x)^H*(1-y)^j := by linarith
    linarith only [mul_le_mul_of_nonneg_left h5 (sq_nonneg (1+h)),
      pow_pos hp 3,pow_pos hp 4]
  have b : 1-B = (1-E)*(1+h) := by unfold h; linarith
  have aeq : 1-A = (1-E)*(1-x) := by unfold x;rw [mul_sub,mul_div_cancel₀ _ ep.ne'];ring
  have beq : 1-B = (1-F)*(1-y) := by unfold y;rw [mul_sub,mul_div_cancel₀ _ fp.ne'];ring
  apply lt_of_lt_of_eq (lt_mul_of_one_lt_right (by positivity) major)
  rw [pow_succ (1-B),show (1-B)^j = ((1-F)*(1-y))^j by rw [← beq],b,aeq]
  change E*(1+h) = A at mix
  rw [← mix,mul_pow (1-E),mul_pow (1-F)]
  ring
end Steps
end EF
