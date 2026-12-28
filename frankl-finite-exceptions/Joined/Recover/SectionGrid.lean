module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Joined.Recover.SectionData

@[expose] public section

namespace Window.Recover

theorem endCut_floor (r B j : ℕ) :
    endCut r B j = ⌊(j : ℝ)*r/B⌋₊ := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rfl

theorem endCut_last {r B : ℕ} (hB : 0 < B) :
    endCut r B (B^2)=B*r := by
  unfold endCut
  rw [show B^2*r = (B*r)*B by ring,Nat.mul_div_cancel _ hB]

theorem endCut_left_bracket {r B y : ℕ} (hr : 0 < r) (hB : 0 < B)
    (hy : y ≤ B*r) :
    ∃ j ≤ B^2, endCut r B j ≤ y ∧ (y : ℝ)-endCut r B j ≤ (r : ℝ)/B+1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  let q := (y : ℝ)*B/r
  let j := ⌊q⌋₊
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : q ≤ (B : ℝ)^2 := by
    apply (div_le_iff₀ hr').mpr
    exact_mod_cast (show y*B ≤ B^2*r by
      have h := Nat.mul_le_mul_right B hy
      simpa only [pow_two, mul_right_comm] using h)
  refine ⟨j,by exact_mod_cast (Nat.floor_le hq).trans hq₂,?_ ,?_⟩
  have hlo : (j : ℝ)*r/B ≤ y := by
    apply (div_le_iff₀ hB').mpr
    exact ((le_div_iff₀ hr').mp (Nat.floor_le hq))
  · rw [endCut_floor]
    exact_mod_cast (Nat.floor_le (show 0 ≤ (j : ℝ)*r/B by positivity)).trans hlo
  · have hhi := (Nat.lt_floor_add_one q)
    have h := (div_lt_iff₀ hr').mp hhi
    have hf := Nat.lt_floor_add_one ((j : ℝ)*r/B)
    rw [← endCut_floor] at hf
    apply le_of_mul_le_mul_right _ hB'
    have h₁ := (div_lt_iff₀ hB').mp hf
    have h₂ : ((r : ℝ)/B+1)*B=r+B := by field_simp [hB'.ne']
    rw [h₂]
    linarith only [h,h₁]

theorem endCut_right_bracket {r B y : ℕ} (hr : 0 < r) (hB : 0 < B)
    (hy : y ≤ B*r) :
    ∃ j ≤ B^2, y ≤ endCut r B j ∧ (endCut r B j : ℝ)-y ≤ (r : ℝ)/B+1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  let q := (y : ℝ)*B/r
  let j := ⌈q⌉₊
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : q ≤ (B^2 : ℕ) := by
    apply (div_le_iff₀ hr').mpr
    exact_mod_cast (show y*B ≤ B^2*r by
      have h := Nat.mul_le_mul_right B hy
      simpa only [pow_two, mul_right_comm] using h)
  refine ⟨j,Nat.ceil_le.mpr hq₂,?_ ,?_⟩
  · rw [endCut_floor]
    apply Nat.le_floor
    exact (le_div_iff₀ hB').mpr ((div_le_iff₀ hr').mp (Nat.le_ceil q))
  · have h₁ : (j : ℝ)*r < (y : ℝ)*B+r := by
      have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq) hr'
      change (j : ℝ)*r < (q+1)*r at hh
      rw [add_mul,one_mul,show q*(r : ℝ)=(y : ℝ)*B by unfold q; field_simp [hr'.ne']] at hh
      exact hh
    rw [endCut_floor]
    have hh := Nat.floor_le (show 0 ≤ (j : ℝ)*r/B by positivity)
    apply le_of_mul_le_mul_right _ hB'
    have h₂ := mul_le_mul_of_nonneg_right hh hB'.le
    rw [div_mul_cancel₀ _ hB'.ne'] at h₂
    have h₃ : ((r : ℝ)/B+1)*B=r+B := by field_simp [hB'.ne']
    rw [h₃]
    linarith only [h₁,h₂,hB']

end Window.Recover
