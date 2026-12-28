module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

theorem chord_tangent_average {x u v f h V H L₁ L₂ d : ℝ}
    (hx : 0 < x) (hd : 0 < d) (huv : u < v) (hf : 0 ≤ f) (hf₁ : f < 1)
    (hchord : (1-f)*u+f*v ≤ x)
    (hleft : H/L₁+h ≥ V+(x-u)*x/d)
    (hright : H/L₂ ≥ V-(v-x)*x/d)
    (hright_strict : x ≠ v → H/L₂ > V-(v-x)*x/d) :
    let A := (1-f)/L₁+f/L₂
    V-(1-f)*h ≤ H*A ∧ (0 < f → V-(1-f)*h < H*A) := by
  let A := (1-f)/L₁+f/L₂
  let X := (1-f)*u+f*v
  have hgap : 0 ≤ (x-X)*(x/d) := mul_nonneg (sub_nonneg.mpr hchord) (div_nonneg hx.le hd.le)
  have h₁ : 0 ≤ (1-f)*((H/L₁+h)-(V+(x-u)*x/d)) :=
    mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hleft)
  have h₂ : 0 ≤ f*(H/L₂-(V-(v-x)*x/d)) := mul_nonneg hf (sub_nonneg.mpr hright)
  have he : (1-f)*((H/L₁+h)-(V+(x-u)*x/d)) + f*(H/L₂-(V-(v-x)*x/d)) =
      H*A+(1-f)*h-V-(x-X)*(x/d) := by
    dsimp [A, X]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨by linarith only [h₁,h₂,he,hgap], fun hfp => ?_⟩
  by_cases h : x = v
  · have hXX : 0 < x-X := by
      have hpos := mul_pos (sub_pos.mpr hf₁) (sub_pos.mpr huv)
      have he' : x-X = (1-f)*(v-u) := by rw [h]; dsimp [X]; ring
      exact he'.symm ▸ hpos
    have hstrict := mul_pos hXX (div_pos hx hd)
    linarith only [hstrict,h₁,h₂,he]
  · have h₂' := mul_pos hfp (sub_pos.mpr (hright_strict h))
    linarith only [h₁,h₂',he,hgap]

theorem inverse_slope_lt_of_rounding_tangents {L L₀ V Vc δ Q H A : ℝ}
    (hL : 0 < L) (hV : 0 < V) (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hH : 0 < H)
    (hVcap : V ≤ Vc) (hround : L₀*V+δ*Q ≤ L*V)
    (hiden : H = L₀*Vc+δ*Q)
    (htangent : Vc < H*A ∨ (Vc ≤ H*A ∧ L₀*V+δ*Q < L*V)) :
    1/L < A := by
  have hVc : 0 < Vc := hV.trans_le hVcap
  have he : V*H ≤ Vc*(L₀*V+δ*Q) := by
    rw [hiden]
    nlinarith only [mul_le_mul_of_nonneg_right hVcap (mul_nonneg hδ hQ)]
  have hbound : H ≤ Vc*L := by
    apply (mul_le_mul_iff_of_pos_left hV).mp
    have h₂ := mul_le_mul_of_nonneg_left hround hVc.le
    nlinarith only [he,h₂]
  have h : H < H*A*L := by
    rcases htangent with h | ⟨h₁,h₂⟩
    · exact hbound.trans_lt (mul_lt_mul_of_pos_right h hL)
    · have hx := he.trans_lt (mul_lt_mul_of_pos_left h₂ hVc)
      have hstrict : H < Vc*L := by
        apply (mul_lt_mul_iff_of_pos_left hV).mp
        nlinarith only [hx]
      exact hstrict.trans_le (mul_le_mul_of_nonneg_right h₁ hL.le)
  have h₁ : 1 < A*L := (mul_lt_mul_iff_of_pos_left hH).mp (by simpa [mul_assoc] using h)
  exact (div_lt_iff₀ hL).mpr h₁

end Chord
