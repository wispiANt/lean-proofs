module
public import Critical.SteinOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def hit (z x : ℝ) : ℝ := if x < z then 1 else 0

theorem leftStep (h : x ≤ y) (b : y ≤ z) :
    sol z y-sol z x ≤ (drift z y+1-Φ z)*(y-x) := by
  rw [onLeft b,onLeft (h.trans b)]
  rcases h.eq_or_lt with rfl|l
  · simp
  obtain ⟨t,g,e⟩ := exists_hasDerivAt_eq_slope (left z) (fun v => v*left z v+(1-Φ z)) l
    (fun v _ => (leftDeriv z v).continuousAt.continuousWithinAt) (fun v _ => leftDeriv z v)
  apply (div_le_iff₀ (sub_pos.mpr l)).mp
  rw [← e,drift,onLeft b]
  linarith only [show t*left z t ≤ y*left z y from leftMono z g.2.le]

theorem rightStep (h : x ≤ y) (b : z ≤ x) :
    sol z y-sol z x ≤ (drift z y-Φ z)*(y-x) := by
  rw [onRight (b.trans h),onRight b]
  rcases h.eq_or_lt with rfl|l
  · simp
  obtain ⟨t,g,e⟩ := exists_hasDerivAt_eq_slope (right z) (fun v => v*right z v-Φ z) l
    (fun v _ => (rightDeriv z v).continuousAt.continuousWithinAt) (fun v _ => rightDeriv z v)
  apply (div_le_iff₀ (sub_pos.mpr l)).mp
  rw [← e,drift,onRight (b.trans h)]
  exact sub_le_sub (rightMono z g.2.le) le_rfl

theorem increment (h : x ≤ y) (z : ℝ) :
    sol z y-sol z x ≤ (drift z y+hit z x-Φ z)*(y-x) := by
  unfold hit
  split_ifs with l
  · rcases le_total y z with u|u
    · exact leftStep h u
    linarith only [leftStep l.le le_rfl,rightStep u le_rfl,
      mul_le_mul_of_nonneg_right (drift_mono z u) (sub_nonneg.mpr l.le),u]
  rw [add_zero]
  exact rightStep h (le_of_not_gt l)

theorem weighted_step (hs : 0 < s) (q z : ℝ) (n j : ℕ) :
    s*(sol z (W q s n (j+1))-sol z (W q s n j)) ≤
      drift z (W q s n (j+1))+hit z (W q s n j)-Φ z := by
  have l : W q s n j ≤ W q s n (j+1) := by rw [step hs]; exact le_add_of_nonneg_right (by positivity)
  have v := increment l z
  rw [show W q s n (j+1)-W q s n j = 1/s by rw [step hs,add_sub_cancel_left],
    ← mul_div_assoc,mul_one,le_div_iff₀ hs,mul_comm] at v
  exact v
end Critical.Berry
