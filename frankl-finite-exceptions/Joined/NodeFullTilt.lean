module

public import Joined.NodeTiltedEvent
public import Joined.Tree.MarkedPoolGeometry

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_full_tilt {n k i j r b g L : ℕ}
    (hr : 0 < r) (hg : 0 < g) (hb : 5*b ≤ 3*r) (hb' : 0 < b)
    (hL : 20*L ≤ g) (hn : 19*(r*g) ≤ 20*n) (hk₀ : b*(g-L) ≤ k) (hk₁ : k ≤ b*(g+L))
    (w : Fin n → ℝ) (ε osc B : ℝ) (he : 0 < ε) (ho : 0 ≤ osc)
    (hw : ∀ x, ε ≤ w x) (hwidth : ∀ x y, |w x-w y| ≤ osc) :
    let η := max ((i:ℝ)/k) (((j+i:ℕ):ℝ)/n)
    let τ₂ := η^2*(∑ x,(w x-1)^2)/(r:ℝ)
    η ≤ 1/6 → 2*(8*η/ε)*osc ≤ B →
    NodeTiltBound k j i w (12*(1+Real.exp B+B)*(16/ε)^2*b*τ₂) := by
  intro η τ₂ hη hB
  obtain ⟨hkn,hrest,_,hexp⟩ := nonroot_tilt_pool_room r b g L n k hr hg hb hL hn hk₀ hk₁
  have hkp : 0 < k := (Nat.mul_pos hb' (by omega : 0 < g-L)).trans_le hk₀
  have hnp := hkp.trans_le hkn
  have hη₀ : 0 ≤ η := le_trans (by positivity) (le_max_left _ _)
  have hi : (i:ℝ) ≤ η*k := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have hj : (j:ℝ) ≤ η*n := by
    have h : ((j+i:ℕ):ℝ) ≤ η*n := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    push_cast at h
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h₁ : 6*i ≤ k := by
    have hh : 6*(i:ℝ) ≤ k := by nlinarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg k)]
    exact_mod_cast hh
  have h₂ : 6*j ≤ n := by
    have hh : 6*(j:ℝ) ≤ n := by nlinarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n)]
    exact_mod_cast hh
  refine ⟨ε,η,osc,B,he,hη₀,ho,hw,hwidth,by omega,by omega,hrest,by omega,by omega,
    hi,hj,by simpa only [Nat.cast_ofNat] using hB,?_⟩
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  simp only [Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
    (show 0 ≤ ∑ x,(w x-1)^2 by positivity)).trans_eq ?_
  unfold τ₂
  ring

end Window.Pairs
