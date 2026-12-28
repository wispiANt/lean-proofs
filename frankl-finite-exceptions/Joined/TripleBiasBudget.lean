module

public import Joined.TriplePartitionMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_bias_budget (L V : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y z m n P e : ℝ), 1 ≤ P →
    0 ≤ x → 0 ≤ y → 0 ≤ z →
    let U (b : ℝ) := (Nat.factorial 16:ℝ)*(1+Real.exp (2*b+4*V*Real.exp (2*L)))
    m ≤ 2^16*(x+y) + U (e+e)*P^16 → n ≤ 2^16*(m+z) + U (3*e)*P^16 →
    let t := x+y+z+Real.exp (6*e)*P^16
    n ≤ C*(P^16+t) ∧
    ∃ R : ℝ, 1 ≤ R ∧ 2^16*(x+y) ≤ R^4*P^16 ∧ 2^16*(m+z) ≤ R^4*P^16 ∧
      R^2 ≤ C*(1+t/P^16) := by
  let D := (Nat.factorial 16:ℝ)*(1+Real.exp (4*V*Real.exp (2*L)))
  let C := (2:ℝ)^32 + 2^16*D+D
  have hD : 0 ≤ D := by unfold D; positivity
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hc,?_⟩
  intro x y z m n P e hp hx hy hz U hm hn t
  have hP : 0 < P := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hxyz : x+y+z ≤ t := le_add_of_nonneg_right (by positivity)
  have he₀ : Real.exp (6*e)*P^16 ≤ t := le_add_of_nonneg_left (by positivity)
  have hu (b : ℝ) (hb : 2*b ≤ 0 ∨ 2*b ≤ 6*e) : U b*P^16 ≤ D*(P^16+t) := by
    have he : Real.exp (2*b) ≤ 1+Real.exp (6*e) :=
      hb.elim (fun h => (Real.exp_le_one_iff.mpr h).trans (by linarith [Real.exp_pos (6*e)]))
        (fun h => (Real.exp_le_exp.mpr h).trans (by linarith))
    unfold U D
    rw [Real.exp_add]
    calc
      _ ≤ (Nat.factorial 16:ℝ)*(1+Real.exp (4*V*Real.exp (2*L)))*(1+Real.exp (6*e))*P^16 := by
        rw [mul_assoc (Nat.factorial 16:ℝ) _ (1+Real.exp (6*e))]
        gcongr
        nlinarith only [Real.exp_pos (6*e),mul_le_mul_of_nonneg_right he
          (Real.exp_pos (4*V*Real.exp (2*L))).le]
      _ ≤ _ := by rw [mul_assoc _ (1+_),add_mul,one_mul]; gcongr
  have h₁ : 2^16*(x+y) ≤ C*(P^16+t) := by
    calc
      _ ≤ 2^32*(P^16+t) := by linarith [show 0 < P^16 by positivity]
      _ ≤ _ := by gcongr; unfold C; linarith
  have h₂ : 2^16*(m+z)+U (3*e)*P^16 ≤ C*(P^16+t) := by
    unfold C
    linarith only [hm,hx,hy,hz,hxyz,hu (e+e) (by by_cases h : e ≤ 0;left;linarith;right;linarith),
      hu (3*e) (by right;linarith),show 0 < P^16 by positivity]

  let B := C*(1+t/P^16)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hc
    (le_add_of_nonneg_right (by unfold t; positivity))
  have he : B*P^16 = C*(P^16+t) := by unfold B; field_simp
  have hr : (Real.sqrt B)^4*P^16 ≥ C*(P^16+t) := by
    rw [← he,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by linarith : 0 ≤ B)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine ⟨hn.trans h₂,Real.sqrt B,Real.one_le_sqrt.mpr hB,h₁.trans hr,?_,?_⟩
  · exact (le_add_of_nonneg_right (by unfold U; positivity : 0 ≤ U (3*e)*P^16)).trans (h₂.trans hr)
  · exact (Real.sq_sqrt (by linarith : 0 ≤ B)).le

end Window.Pairs
