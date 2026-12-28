module

public import Joined.NodeLeafPools

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_relative_population {r g s z N l : ℕ} (hr : 0 < r) (P D Y : ℝ)
    (hp : 0 < P) (hd : 1 ≤ D) (hy : 2 ≤ Y) (hg : P^2 ≤ Y*g)
    (hs : ((s:ℝ)+z)*P^2 ≤ r*g*D) (hsmall : 72*Y*D ≤ P^2)
    (hn : N+s+z = r*g) (hl : l+s = N) :
    let W := 4*Y*D*g/P^2
    let α := 2*Y*D/P^2
    19*(r*g) ≤ 20*N ∧ 4*(r*g) ≤ 5*l ∧
    |(N:ℝ)-r*g| ≤ r*W ∧ P^2*r ≤ (2*Y)*l ∧
    |(l:ℝ)-r*g| ≤ r*W ∧ W*P^2 ≤ (2*Y)*(4*D)*((l:ℝ)/r) ∧
    (s:ℝ)+r ≤ α*(r*g) ∧ α ≤ 1/36 := by
  intro W α
  have hd' : 0 < D := by linarith
  have hD : 20*D ≤ P^2 := by nlinarith
  have hh : (20:ℝ)*(s+z) ≤ r*g := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [hs,mul_le_mul_of_nonneg_left hD (show 0 ≤ (s:ℝ)+z by positivity)]
  have h : 20*(s+z) ≤ r*g := by exact_mod_cast hh
  have h₁ : 19*(r*g) ≤ 20*N := by omega
  have h₂ : 4*(r*g) ≤ 5*l := by omega
  have h₃ : (r:ℝ)*g ≤ 2*l := by exact_mod_cast (show r*g ≤ 2*l by omega)
  have he : (N:ℝ)+s+z = r*g := by exact_mod_cast hn
  have he' : (l:ℝ)+s = N := by exact_mod_cast hl
  have hu : 2*((s:ℝ)+z) ≤ r*W := by
    unfold W
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_right hy (show 0 ≤ (r:ℝ)*g*D by positivity),
      show 0 ≤ (r:ℝ)*g*D by positivity]
  refine ⟨h₁,h₂,abs_le.mpr (by constructor <;> linarith),?_,
    abs_le.mpr (by constructor <;> linarith),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg r : (0:ℝ) ≤ r),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Y by linarith)]
  · unfold W
    rw [div_mul_cancel₀ _ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Y*D by positivity),
      show 0 ≤ Y*D*(l:ℝ) by positivity]
  · unfold α
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he₀ : (r:ℝ)*P^2 ≤ r*(Y*g)*D :=
      (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ r)).trans
        (le_mul_of_one_le_right (by positivity) hd)
    linarith only [he₀,hs,mul_le_mul_of_nonneg_right hy (show 0 ≤ (r:ℝ)*g*D by positivity),
      show 0 ≤ (r:ℝ)*g*D by positivity,show 0 ≤ (z:ℝ)*P^2 by positivity]
  · unfold α
    rw [div_le_iff₀ (by positivity)]
    linarith

end Window.Pairs
