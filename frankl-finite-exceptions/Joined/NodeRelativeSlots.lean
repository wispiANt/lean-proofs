module

public import Joined.NodeLeafPools

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_relative_slots {r g s : ℕ} (hr : 0 < r) (P D Y : ℝ)
    (hp : 0 < P) (hd : 1 ≤ D) (hy : 2 ≤ Y) (hg : P^2 ≤ Y*g)
    (hs : (s:ℝ)*P^2 ≤ r*g*D) (hsmall : 16*Y*D ≤ P^2) :
    let W := 4*Y*D*g/P^2
    D ≤ W ∧ (s:ℝ) ≤ r*W ∧
    ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g ∧ (↑(s/b+1:ℕ):ℝ) ≤ W := by
  intro W
  have hr' : 0 < (r:ℝ) := by positivity
  have hd' : 0 < D := by linarith
  have hu : D*P^2 ≤ Y*D*g := by nlinarith only [mul_le_mul_of_nonneg_left hg hd'.le]
  have h₁ : 0 ≤ Y*D*g := by positivity
  have h₂ : (r:ℝ)*g*D ≤ r*(Y*D*g) := by
    nlinarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ (r:ℝ)*g*D by positivity),
      show 0 ≤ (r:ℝ)*g*D by positivity]
  have h₃ : (s:ℝ)*P^2 ≤ r*(Y*D*g) := hs.trans h₂
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),?_,?_⟩
  · unfold W
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h₃,mul_nonneg hr'.le h₁]
  intro b hb
  have hb' : 0 < b := by omega
  have hi : (↑(s/b:ℕ):ℝ)*r ≤ 3*s := by
    exact_mod_cast (show s/b*r ≤ 3*s by
      nlinarith [Nat.div_mul_le_self s b, Nat.mul_le_mul_left (s/b) hb])
  have h : (↑(s/b+1:ℕ):ℝ) ≤ W := by
    unfold W
    rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_right _ hr'
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg P),h₃,
      mul_le_mul_of_nonneg_left (le_trans (by nlinarith : P^2 ≤ D*P^2) hu) hr'.le]
  refine ⟨?_,h⟩
  have hw : 4*W ≤ g := by
    unfold W
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg g : (0:ℝ) ≤ g)]
  exact_mod_cast (show 4*(↑(s/b+1:ℕ):ℝ) ≤ g by linarith only [hw,h])

end Window.Pairs
