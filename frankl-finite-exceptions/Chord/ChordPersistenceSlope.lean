module

public import Chord.ChordAdjacentTangent
public import Chord.ChordLowerTangent
public import Chord.ChordSlopeComparison

@[expose] public section

namespace Chord

theorem roundingUpper_adjacent_tangent {n k : ℕ} (hk : k < n) {x v : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n+1 : ℕ) : ℝ))
    (hv : v ∈ Set.Ioo 0 ((n+1 : ℕ) : ℝ)) :
    let d := n+1
    let p := binCDF d (k+1) (v/d)
    let T := quotaVariance d x-(v-x)*x/d
    let H := roundingUpper n k p x/quotaSlope n (k+1) v
    T ≤ H ∧ (x ≠ v → T < H) := by
  dsimp only
  have hs := quotaSlope_pos (show k+1 ≤ n by omega) hv.1 hv.2
  have ht : ∀ h : x ≠ v, quotaVariance (n+1) x-(v-x)*x/(n+1 : ℕ) <
      roundingUpper n k (binCDF (n+1) (k+1) (v/(n+1 : ℕ))) x/quotaSlope n (k+1) v := by
    intro h
    have hr := roundingUpper_slope_tangent hk (binCDF (n+1) (k+1) (v/(n+1 : ℕ))) hx hv h
    obtain ⟨h₁,h₂⟩ := roundingUpper_at_adjacent_quantile hk v
    rw [h₁, h₂] at hr
    apply (lt_div_iff₀ hs).mpr
    convert hr using 1
    unfold quotaVariance
    simp only [div_eq_mul_inv]
    ring
  refine ⟨?_,ht⟩
  by_cases he : x = v
  · subst x
    rw [(roundingUpper_at_adjacent_quantile hk v).1, sub_self, zero_mul, zero_div, sub_zero,
      mul_div_cancel_right₀ _ hs.ne']
  · exact (ht he).le

theorem chord_inverse_slope_lt {n k : ℕ} (hk : k < n) {p u v x f V L : ℝ}
    (hu : 0 < u) (hku : (k : ℝ) ≤ u) (huv : u < v) (hvd : v < (n+1 : ℕ))
    (hux : u ≤ x) (hxd : x < (n+1 : ℕ)) (hf : 0 ≤ f) (hf₁ : f < 1)
    (hchord : (1-f)*u+f*v ≤ x)
    (hp₀ : p = binCDF (n+1) k (u/(n+1 : ℕ)))
    (hp₁ : p = binCDF (n+1) (k+1) (v/(n+1 : ℕ)))
    (hV : 0 < V) (hL : 0 < L)
    (hH : L*V ≤ roundingUpper n k p x)
    (hQ : 0 ≤ quotaGap n k p x)
    (hround : quotaSlope n k x*V+(x-((k : ℝ)+f))*quotaGap n k p x ≤ L*V)
    (hVR : V ≤ quotaVariance (n+1) x-(1-f)*quotaExcessRatio n k p x)
    (hdef : 0 ≤ x-((k : ℝ)+f))
    (hstrict_round : f = 0 →
      quotaSlope n k x*V+(x-((k : ℝ)+f))*quotaGap n k p x < L*V) :
    1/L < (1-f)/quotaSlope n k u+f/quotaSlope n (k+1) v := by
  let H := roundingUpper n k p x
  let Vc := quotaVariance (n+1) x-(1-f)*quotaExcessRatio n k p x
  have hHpos : 0 < H := (mul_pos hL hV).trans_le hH
  have hleft := roundingUpper_lower_tangent hk hu hku hux hxd
  have hright := roundingUpper_adjacent_tangent hk ⟨hu.trans_le hux,hxd⟩ ⟨hu.trans huv,hvd⟩
  dsimp only at hleft hright
  rw [← hp₀] at hleft
  rw [← hp₁] at hright
  have ht := chord_tangent_average (hu.trans_le hux) (show (0 : ℝ) < (n+1 : ℕ) by positivity)
    huv hf hf₁ hchord hleft hright.1 hright.2
  have he : H = quotaSlope n k x*Vc+(x-((k : ℝ)+f))*quotaGap n k p x := by
    have hs := quotaSlope_pos hk.le (hu.trans_le hux) hxd
    dsimp [H,Vc,roundingUpper,quotaExcessRatio]
    field_simp [hs.ne']
    ring
  refine inverse_slope_lt_of_rounding_tangents hL hV hQ hdef hHpos hVR hround he ?_
  by_cases hf₀ : f = 0
  · exact Or.inr ⟨ht.1,hstrict_round hf₀⟩
  · exact Or.inl (ht.2 (lt_of_le_of_ne hf (Ne.symm hf₀)))

end Chord
