module

public import Joined.FiniteEnergyIncrease
public import Joined.FiniteLeafPower

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem finite_leaf_risk {Ω : Type*} (s : Finset Ω) (mass : Ω → ℝ)
    (Λ : Ω → Type*) [∀ x, Fintype (Λ x)] (w G : ∀ x, Λ x → ℝ)
    (h c t A P : ℝ) (hh : 2 ≤ h) (ht : h ≤ t) (hc : 0 ≤ c) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hm : ∀ x ∈ s, 0 ≤ mass x) (hu : ∑ x ∈ s, mass x = 1)
    (hw : ∀ x ∈ s, (∀ y, 0 ≤ w x y) ∧ ∑ y, w x y = 1)
    (hb : ∑ x ∈ s, mass x*(∑ y, w x y * |G x y|^t) ≤ A*P^t) :
    ∑ x ∈ s, mass x * finiteEnergy univ (w x) (G x) h c ≤
      4*(1+c)*A^(2/t)*P^2 := by
  have ht' : 0 < t := by linarith
  let Z (x) := ∑ y, w x y * |G x y|^t
  have hz (x) (hx : x ∈ s) : 0 ≤ Z x :=
    sum_nonneg fun y _ => mul_nonneg ((hw x hx).1 y) (by positivity)
  have hj := (Real.concaveOn_rpow (by positivity : 0 ≤ 2/t)
    ((div_le_one ht').mpr (hh.trans ht))).le_map_sum (t := s) (w := mass) (p := Z) hm hu hz
  simp only [smul_eq_mul] at hj
  have hn := hj.trans (Real.rpow_le_rpow (sum_nonneg fun x hx =>
    mul_nonneg (hm x hx) (hz x hx)) hb (by positivity))
  rw [Real.mul_rpow hA (by positivity),← Real.rpow_mul hP,show t*(2/t) = 2 by field_simp,
    Real.rpow_two] at hn
  rw [mul_assoc (4*(1+c))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4*(1+c)))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm (4*(1+c))]
  apply mul_le_mul_of_nonneg_left _ (hm x hx)
  have hp := finite_leaf_power univ (w x) (G x) 2 t (fun y _ => (hw x hx).1 y)
    (hw x hx).2 (by norm_num) (hh.trans ht)
  have hq := finite_leaf_power univ (w x) (G x) h t (fun y _ => (hw x hx).1 y)
    (hw x hx).2 (by linarith) ht
  norm_num only [finiteEnergy,Nat.cast_ofNat]
  unfold Z
  linarith only [hp,mul_le_mul_of_nonneg_left hq hc]

end Window.Pairs
