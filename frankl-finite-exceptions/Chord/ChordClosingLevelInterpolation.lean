module

public import Chord.ChordReciprocalConvexity
public import Chord.FirstLevelContact

@[expose] public section

/-! Step 3 of the finite chord reduction, in terms of the two
variance branches of the level and the derivative comparison. -/

open Set

namespace Chord

theorem chord_closing_interp_of_level {G D : ℝ → ℝ} {u x v θ δ : ℝ}
    (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v)
    (hθ : θ ∈ Icc 0 1) (hrec : x⁻¹ = (1-θ)*u⁻¹+θ*v⁻¹)
    (hD : ∀ t ∈ Icc u v, HasDerivAt G (D t) t)
    (hpositive : ∀ a b : ℝ, a ∈ Icc u v → b ∈ Icc u v → a ≤ b →
      0 < a^2*D a → a^2*D a ≤ b^2*D b)
    (hx : δ < G x) (huv : u < v)
    (hbranch : G u < G x ∨ (δ = 1 ∧ ∀ t ∈ Icc u v, 1 ≤ G t → 0 < D t)) :
    δ < (1-θ)*G u+θ*G v := by
  have huv' : v⁻¹ < u⁻¹ := (inv_lt_inv₀ (hu.trans huv) hu).mpr huv
  rcases hux.eq_or_lt with rfl | hux'
  · have h : θ*(u⁻¹-v⁻¹) = 0 := by nlinarith only [hrec]
    have hθ₀ := (mul_eq_zero.mp h).resolve_right (sub_pos.mpr huv').ne'
    simpa [hθ₀] using hx
  rcases hxv.eq_or_lt with rfl | hxv'
  · have h : (1-θ)*(u⁻¹-x⁻¹) = 0 := by nlinarith only [hrec]
    have hθ₁ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_pos.mpr huv').ne')
    simpa [← hθ₁] using hx
  apply hx.trans_le (reciprocal_variance_interpolation hu hux' hxv' hθ hrec hD hpositive ?_)
  rcases hbranch with h | ⟨hδ,hSign⟩
  · exact Or.inl h
  by_cases hux : G u < G x
  · exact Or.inl hux
  have hstart : 1 < G u := (hδ ▸ hx).trans_le (le_of_not_gt hux)
  have hneg (t : ℝ) (ht : t ∈ Icc u x) : HasDerivAt (fun y => -G y) (-D t) t :=
    (hD t ⟨ht.1,ht.2.trans hxv'.le⟩).neg
  have hcont : ContinuousOn (fun y => -G y) (Icc u x) :=
    fun t ht => (hneg t ht).continuousAt.continuousWithinAt
  have hbar : ∀ t ∈ Icc u x, -G t < -1 := by
    apply lt_level_on_Icc_of_deriv_neg_at_level hcont (neg_lt_neg hstart)
    intro t ht he
    have he' : 1 ≤ G t := by linarith only [he]
    exact ⟨_,neg_lt_zero.mpr (hSign t ⟨ht.1.le,ht.2.trans hxv'.le⟩ he'),hneg t ⟨ht.1.le,ht.2⟩⟩
  exact Or.inr (fun t ht =>
    hSign t ⟨ht.1.le,ht.2.le.trans hxv'.le⟩ (by linarith only [hbar t ⟨ht.1.le,ht.2.le⟩]))

end Chord
