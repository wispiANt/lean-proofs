module

public import Joined.NodeOuterAbsorb
public import Joined.NodeStripErrors

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_rank_envelope (d p i P S A C s θ c D b F v V tail Z : ℝ) (J : ℕ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hP : 0 < P) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hc : 2*θ ≤ c) (hs : 4*(C+1) ≤ s*θ*P^2)
    (hstrip : d ≤ A/P*Real.exp (C*(i/P)^2))
    (htail : 10*P ≤ |i| → d ≤ Real.exp (-s*i^2/4))
    (hD : 0 ≤ D) (hD' : A/P*Real.exp (100*(C+1)+1) ≤ D^(1+θ))
    (hb : 0 < b) (hF : 0 ≤ F) (hZ : 0 ≤ Z)
    (hS : 0 < S) (hv : 0 ≤ v) (hV : v*V ≤ b/4) (hgap : C/P^2+1/S^2 ≤ v*b/4)
    (hinner : |i| ≤ P → d ≤ D → p ≤ 4*(b^2*(2*d^(5/4:ℝ))) +
      16*b^2*(F*d^(1+c)/b + d/b^(J+1)) + tail)
    (houter : P ≤ |i| → p ≤ 4*(b^2*(2*d^(5/4:ℝ))) +
      2*b*(d*Real.exp ((v*i)^2*V - v*(b*i^2/2)) + Z) + tail) :
    p ≤ ((8*b^2+16*b*F)*(A/P*Real.exp (100*(C+1)+1)*D^θ) +
      16*b^2/b^(J+1)*(A/P*Real.exp (C+1)))*Real.exp (-|i|/P) +
      2*b*(A/P*Real.exp 1)*Real.exp (-|i|/S) + (2*b*Z+tail) := by
  obtain ⟨hmax,hh,hg,hj⟩ := node_strip_errors d i P A C s θ c D hd hd' hP hA hC hθ hθ'
    hc hs hstrip htail hD hD'
  let R := A/P*Real.exp (100*(C+1)+1)*D^θ*Real.exp (-|i|/P)
  let W := A/P*Real.exp (C+1)*Real.exp (-|i|/P)
  let Y := A/P*Real.exp 1*Real.exp (-|i|/S)
  have hr : 0 ≤ R := by unfold R;positivity
  have hw : 0 ≤ W := by unfold W;positivity
  have hy : 0 ≤ Y := by unfold Y;positivity
  suffices p ≤ 4*(b^2*(2*R)) + 16*b^2*(F*R/b + W/b^(J+1)) + 2*b*(Y+Z) + tail by
    refine this.trans_eq ?_
    unfold R W Y
    rw [show 16*b^2*(F*(A/P*Real.exp (100*(C+1)+1)*D^θ*Real.exp (-|i|/P))/b +
        A/P*Real.exp (C+1)*Real.exp (-|i|/P)/b^(J+1)) =
        16*b*F*(A/P*Real.exp (100*(C+1)+1)*D^θ*Real.exp (-|i|/P)) +
        16*b^2/b^(J+1)*(A/P*Real.exp (C+1)*Real.exp (-|i|/P)) by field_simp]
    ring
  rcases le_total |i| P with hi|hi
  · refine (hinner hi hmax).trans (add_le_add (le_trans ?_ (le_add_of_nonneg_right
      (by positivity : 0 ≤ 2*b*(Y+Z)))) le_rfl)
    have hw' : d ≤ W := hj hi
    change d^(5/4:ℝ) ≤ R at hh
    change d^(1+c) ≤ R at hg
    gcongr
  · refine (houter hi).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 16*b^2*(F*R/b + W/b^(J+1))))
      change d^(5/4:ℝ) ≤ R at hh
      gcongr
    · exact mul_le_mul_of_nonneg_left (add_le_add (node_outer_absorb d i A P C S b v V
        hA hP hS hv hV hgap hstrip) le_rfl) (by positivity)

end Window.Pairs
