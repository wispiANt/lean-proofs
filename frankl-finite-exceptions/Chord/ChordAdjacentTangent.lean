module

public import Chord.ChordTangent
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Chord

theorem roundingUpper_slope_tangent {n k : ℕ} (hk : k < n) (p : ℝ)
    {x z : ℝ} (hx : x ∈ Set.Ioo 0 ((n+1 : ℕ) : ℝ))
    (hz : z ∈ Set.Ioo 0 ((n+1 : ℕ) : ℝ)) (hne : x ≠ z) :
    roundingUpper n k p z +
      (quotaGap n k p z - (z/(n+1 : ℕ))*quotaSlope n k z)*(x-z) <
      roundingUpper n k p x := by
  have hc := roundingUpper_strictConvex hk p
  have hd := hasDerivAt_roundingUpper hk.le p hz.1 hz.2
  rcases hne.lt_or_gt with h | h
  · have hq := hc.slope_lt_of_hasDerivAt hx hz h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hq
    linarith
  · have hq := hc.lt_slope_of_hasDerivAt hz hx h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hq
    linarith

theorem roundingUpper_at_own_quantile {n k : ℕ} (z : ℝ) :
    let p := binCDF (n+1) k (z/(n+1 : ℕ))
    roundingUpper n k p z = quotaVariance (n+1) z*quotaSlope n k z ∧
      quotaGap n k p z - (z/(n+1 : ℕ))*quotaSlope n k z =
        -(z/(n+1 : ℕ))*quotaSlope n k z := by
  simp [roundingUpper, quotaGap, neg_mul]

theorem roundingUpper_at_adjacent_quantile {n k : ℕ} (hk : k < n) (z : ℝ) :
    let d := n+1
    let p := binCDF d (k+1) (z/d)
    roundingUpper n k p z = quotaVariance d z*quotaSlope n (k+1) z ∧
      quotaGap n k p z - (z/d)*quotaSlope n k z = (1-z/d)*quotaSlope n (k+1) z := by
  let d := n+1
  let u := z/(d : ℝ)
  let p := binCDF d (k+1) u
  let A := (d.choose (k+1) : ℝ)*u^(k+1)*(1-u)^(d-(k+1))
  let L := quotaSlope n k z
  let L' := quotaSlope n (k+1) z
  have hd : (d : ℝ) ≠ 0 := by dsimp [d]; positivity
  have hu : (d : ℝ)*u = z := by dsimp [u]; field_simp
  have hQ : quotaGap n k p z = A := by
    change binCDF d (k+1) u - binCDF d k u = A
    simp only [A, binCDF]
    rw [Finset.sum_range_succ (n := k+1)]
    ring
  have hC : (d : ℝ)*n.choose k = (d.choose (k+1) : ℝ)*(k+1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hC' : (d : ℝ)*n.choose (k+1) = (d.choose (k+1) : ℝ)*(n-k : ℕ) := by
    have he := (mul_comm (n+1) (n.choose (k+1))).trans (Nat.choose_mul_succ_eq n (k+1))
    rw [Nat.succ_sub_succ_eq_sub] at he
    exact_mod_cast he
  have heL : (d : ℝ)*u*L = ((k+1 : ℕ) : ℝ)*A := by
    change (d : ℝ)*u*(n.choose k*u^k*(1-u)^(n-k)) = _
    dsimp [A, d]
    rw [Nat.succ_sub_succ_eq_sub, pow_succ u k]
    linear_combination u^(k+1)*(1-u)^(n-k)*hC
  have heL' : (d : ℝ)*(1-u)*L' = (n-k : ℕ)*A := by
    change (d : ℝ)*(1-u)*(n.choose (k+1)*u^(k+1)*(1-u)^(n-(k+1))) = _
    dsimp [A, d]
    rw [Nat.succ_sub_succ_eq_sub, show n-k = (n-(k+1))+1 by omega, pow_succ (1-u)]
    rw [show (n-(k+1))+1 = n-k by omega] at ⊢
    linear_combination u^(k+1)*(1-u)^(n-(k+1))*(1-u)*hC'
  have hs : (1-u)*L' = A-u*L := by
    apply (mul_right_inj' hd).mp
    rw [mul_sub, ← mul_assoc _ u L, ← mul_assoc _ (1-u) L', heL, heL']
    rw [Nat.cast_sub hk.le]
    dsimp [d]
    push_cast
    ring
  have hV : quotaVariance d z = z*(1-u) := rfl
  change roundingUpper n k p z = quotaVariance d z*L' ∧ quotaGap n k p z-u*L = (1-u)*L'
  rw [hQ]
  refine ⟨?_, hs.symm⟩
  rw [roundingUpper, hQ, hV]
  change z*(1-u)*L+(z-((k : ℝ)+1))*A = z*(1-u)*L'
  rw [mul_assoc z (1-u) L']
  rw [hs]
  rw [hu] at heL
  push_cast at heL
  linear_combination heL

end Chord
