module

public import EH26.GeoCauchy

@[expose] public section

namespace EH26.Geo.RealPlane
theorem small_product {x t M e : Rat} (hm : 0 < M)
    (lower : -M < x) (upper : x < M) (lo : -e < t) (hi : t < e) : x*t < M*e := by
  by_cases pos : 0 ≤ t
  · have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt upper) pos
    have b := Rat.mul_pos hm (show 0 < e-t by grind)
    grind
  · have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lower) (show 0 ≤ -t by grind)
    have b := Rat.mul_pos hm (show 0 < e+t by grind)
    grind

end EH26.Geo.RealPlane
