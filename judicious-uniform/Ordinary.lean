module

public import Signed

@[expose] public section

namespace AllColours

/-- Rewrite the signed derivative as (y/q) U_j, with C allowed
to be negative. No division by the tilt Y is used at its zeros. -/
theorem ordinary_eq (n j : ℕ) (Y η dY dη : ℝ → ℝ) (v : ℝ)
    {y q A C dh : ℝ} (hy : 0 < y) (hq : 0 < q)
    (ha : Y v = A*y) (hc : -q*dY v = C*y)
    (he : -q*dη v = 1-η v-dh) :
    ordinary n j Y η dY dη v = y/q *
      max 0 (A*(1-η v-dh)*η v^j*(1-η v)^(n-j-1) + C*TwoColours.primitive n j (η v)) := by
  rw [ordinary,mul_max_of_nonneg _ _ (div_nonneg hy.le hq.le),mul_zero]
  congr 1
  rw [ha,← he]
  have d : dY v = -(C*y)/q := (eq_div_iff hq.ne').mpr (by linarith)
  rw [d]
  field_simp
  ring

/-- The tilt and disjoint-pair constraints for the positive-part
choice in §3. The right condition is the canonical lower bound on y. -/
theorem canonical {t W y : ℝ} (ht : 1 ≤ t) (hw : 0 ≤ W) (hy : 0 < y) :
    max 0 (t-(t-1)*y)*W ≤ y ↔ t*W/(1+(t-1)*W) ≤ y := by
  have hd := mul_nonneg (sub_nonneg.mpr ht) hw
  rw [div_le_iff₀ (by linarith : 0 < 1+(t-1)*W),
    max_mul_of_nonneg _ _ hw,zero_mul,max_le_iff,and_iff_right hy.le]
  constructor <;> intro h <;> linarith only [h]

end AllColours
