module

public import FT.Basic

@[expose] public section

/-! The two-family quadratic estimate of informal-proof.md Appendix B with its
higher-layer bound. Completing the square in the second family
first avoids square roots of densities. -/
namespace FT

/-- `P` and `Q` are squared point- and high-layer norms of the first
centered indicator. The inner product with its own disjoint average is
nonnegative before centering, giving the constraint `hdiag`. -/
theorem two_family_scalar {U V H G a b P Q : ℝ}
    (hu : 0 < U) (hv : 0 < V) (hvu : V ≤ U) (hu' : U < 1/2)
    (hh : H = U / (1 - U)) (hg : G = V / (1 - V))
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hq : 0 ≤ Q) (hs : P + Q = a * (1 - a))
    (hdiag : 0 ≤ a^2 - H * P + (H / 2) * Q)
    (hmix : (a * b)^2 ≤ H * G * (P + Q / 4) * (b * (1 - b))) :
    a * b ≤ U * V ∧ (U * V ≤ a * b → a = U ∧ b = V ∧ Q = 0) := by
  have hu1 : 0 < 1 - U := by linarith
  have hv1 : 0 < 1 - V := by linarith
  have hp : 0 < H := by rw [hh]; exact div_pos hu hu1
  have hl : H < 1 := by rw [hh, div_lt_iff₀ hu1]; linarith
  let w := 1 - V / U
  have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_one hu).mpr hvu)
  have hw1 : w < 1 := sub_lt_self 1 (div_pos hv hu)
  have hc : (1 - V)^2 * (H * G) = U * V * (1 + w * H) := by
    unfold w
    rw [hh, hg]
    field_simp
    ring
  let t := (3/4 : ℝ) * (1 - w * H)
  have ht : 0 < t := by
    have : w * H < 1 := by nlinarith
    unfold t
    linarith
  have hgap :
      (1 + w * H) * (P + Q / 4) + t * Q ≤ a * (1 - V / U * a) := by
    have he := mul_nonneg hw hdiag
    rw [show V / U = 1 - w by unfold w; ring]
    unfold t
    linarith
  have hstep : a * b * (1 - V)^2 + U * V * t * Q * (1 - b) / a ≤
      U * V * (1 - V / U * a) * (1 - b) := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    have hx := mul_le_mul_of_nonneg_left hmix (sq_nonneg (1 - V))
    rw [← mul_assoc ((1 - V)^2) _ (b * _), ← mul_assoc ((1 - V)^2), hc] at hx
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap (mul_pos hu hv).le)
      (mul_nonneg hb.le (sub_nonneg.mpr hb'))
    rw [mul_add, show a * b * (U * V * t * Q * (1 - b) / a) =
        b * (U * V * t * Q * (1 - b)) by field_simp]
    linarith
  let D := U * V * t * Q * (1 - b) / a
  have hd : 0 ≤ D :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hb')) ha.le
  have hlin : (1 - 2 * V) * (a * b - U * V) + V * (V * a + U * b - 2 * U * V) + D ≤ 0 := by
    have he : U * V * (1 - V / U * a) * (1 - b) = (U * V - V^2 * a) * (1 - b) := by
      field_simp
    rw [he] at hstep
    unfold D
    linarith
  by_cases h : U * V ≤ a * b
  · have hpv : 0 < 1 - 2 * V := by linarith
    have hleft := mul_nonneg hpv.le (sub_nonneg.mpr h)
    have hsum : V * a + U * b ≤ 2 * U * V := by
      apply le_of_mul_le_mul_left _ hv
      linarith
    have hdiff : V * a = U * b := by
      have hsq := pow_le_pow_left₀ (by positivity) hsum 2
      have hprod := mul_le_mul_of_nonneg_left h (mul_pos hu hv).le
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      nlinarith only [hsq, hprod, sq_nonneg (V * a - U * b)]
    have haa : a = U := by
      have hal : a ≤ U := le_of_mul_le_mul_left (by linarith) hv
      have hbl : b ≤ V := le_of_mul_le_mul_left (by linarith) hu
      exact le_antisymm hal (le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left hbl ha.le)) hv)
    have hbb : b = V := by
      rw [haa] at hdiff
      exact mul_left_cancel₀ hu.ne' (by linarith : U * b = U * V)
    subst a b
    refine ⟨le_rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
    have hd' : D ≤ 0 := by linarith only [hlin]
    by_contra hne
    have hq' := lt_of_le_of_ne hq (Ne.symm hne)
    exact hd'.not_gt (by unfold D; positivity)
  · exact ⟨(not_le.mp h).le, fun h' => (h h').elim⟩
end FT
