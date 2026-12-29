module
public import Critical.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace Critical.Gap
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
variable {v x y : ℝ}

def remainder (v y s : ℝ) := (1-s)*v*(v-1)*(1+s*(y-1))^(v-2)
def E (v y : ℝ) := ∫ s in (0 : ℝ)..1, remainder v y s
def H (v y : ℝ) := v + (y-1)*E v y

theorem path_pos (hy : 0 < y) {s : ℝ} (hs : s ∈ J) : 0 < 1+s*(y-1) := by
  rcases hs.1.eq_or_lt with h|h
  · simp [← h]
  nlinarith [hs.2]

theorem rem_cont (v : ℝ) (hy : 0 < y) : ContinuousOn (remainder v y) J := by
  unfold remainder
  apply ContinuousOn.mul (by fun_prop)
  exact ContinuousOn.rpow_const (by fun_prop) fun s hs => .inl (path_pos hy hs).ne'

theorem E_mono (hv : v ∈ I) : StrictMonoOn (E v) (Ioi 0) := by
  intro x hx y hy l
  have lt (s) (hs : s ∈ I) : remainder v x s < remainder v y s := by
    have neg := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hs.2) hv.1) (sub_neg.mpr hv.2)
    exact mul_lt_mul_of_neg_left (rpow_lt_rpow_of_neg (path_pos hx (Ioo_subset_Icc_self hs))
      (by nlinarith [hs.1] : 1+s*(x-1) < 1+s*(y-1)) (by linarith [hv.2])) neg
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (rem_cont v hx) (rem_cont v hy)
  · intro s hs
    rcases hs.2.eq_or_lt with e|h
    · simp [e,remainder]
    exact (lt s ⟨hs.1,h⟩).le
  exact ⟨1/2,by constructor <;> norm_num,lt _ (by constructor <;> norm_num)⟩

theorem E_cont_one (v : ℝ) : ContinuousAt (E v) 1 := by
  let f := fun y s : ℝ => (1-s)*v*(v-1)*(max (1/2 : ℝ) (1+s*(y-1)))^(v-2)
  have cf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    apply Continuous.mul (by fun_prop)
    exact Continuous.rpow_const (by fun_prop) fun z => .inl (ne_of_gt (lt_of_lt_of_le
      (by norm_num : (0 : ℝ) < 1/2) (le_max_left _ _)))
  have c : Continuous (fun y => ∫ s in (0 : ℝ)..1, f y s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cf continuous_const
  apply c.continuousAt.congr
  filter_upwards [lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)] with y hy
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have a : (1/2 : ℝ) ≤ 1+s*(y-1) := by
    nlinarith [hs.2,mul_nonneg hs.1 (sub_nonneg.mpr (le_of_lt hy))]
  simp only [f,remainder,max_eq_right a]

theorem E_identity (v : ℝ) (hy : 0 < y) :
    (y-1)^2 * E v y = y^v - 1 - v*(y-1) := by
  let p := fun s => 1+s*(y-1)
  let f := fun s => v*(y-1)*(1-s)*(p s)^(v-1)+(p s)^v
  have d (s) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt f ((y-1)^2 * remainder v y s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have h : 0 < p s := path_pos hy hs
    have dp : HasDerivAt p (1*(y-1)) s := ((hasDerivAt_id' s).mul_const (y-1)).const_add 1
    have df := (((hasDerivAt_id' s).const_sub 1).const_mul (v*(y-1))).mul
      (dp.rpow_const (p := v-1) (.inl h.ne'))
    convert df.add (dp.rpow_const (p := v) (.inl h.ne')) using 1
    simp only [remainder,p,show v-1-1 = v-2 by ring]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((rem_cont v hy).intervalIntegrable_of_Icc zero_le_one).const_mul _)
  rw [intervalIntegral.integral_const_mul] at e
  unfold E
  rw [e]
  simp [f,p]
  ring

theorem H_eq (v : ℝ) (hy : 0 < y) (ne : y ≠ 1) : H v y = (y^v-1)/(y-1) := by
  rw [H,eq_div_iff (sub_ne_zero.mpr ne)]
  linear_combination E_identity v hy

theorem H_inv (v : ℝ) (hy : 0 < y) :
    H v y = y^v/y * (v+(y⁻¹-1)*E v y⁻¹) := by
  by_cases h : y = 1
  · simp [h,H]
  change H v y = y^v/y * H v y⁻¹
  rw [H_eq v hy h,H_eq v (inv_pos.mpr hy) (by simpa),inv_rpow hy.le]
  have P := rpow_pos_of_pos hy v
  have N := sub_ne_zero.mpr h
  rw [show y⁻¹-1 = -(y-1)/y by field_simp; ring]
  field_simp
  ring

theorem H_deriv (v : ℝ) (hy : 0 < y) :
    HasDerivAt (H v) (y^v / y^2 * E v y⁻¹) y := by
  by_cases h : y = 1
  · subst y
    simp only [one_rpow,one_pow,div_one,one_mul,inv_one]
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (E_cont_one v).continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have n : z ≠ 1 := hz
    rw [slope_def_field,H,H]
    field_simp [sub_ne_zero.mpr n]
    ring
  have d := (((hasDerivAt_id' y).rpow_const (p := v) (.inl hy.ne')).sub_const 1).div
    ((hasDerivAt_id' y).sub_const 1) (sub_ne_zero.mpr h)
  have D : HasDerivAt (H v) ((1*v*y^(v-1)*(y-1) - (y^v-1)*1)/(y-1)^2) y := by
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy, isOpen_ne.mem_nhds h] with x hx hn
    exact H_eq v hx hn
  have he := H_inv v hy
  rw [H_eq v hy h] at he
  convert D using 1
  rw [rpow_sub_one hy.ne']
  have hn := sub_ne_zero.mpr h
  field_simp at he ⊢
  linear_combination he

theorem H_mem (hv : v ∈ I) (hy : 0 < y) : H v y ∈ J := by
  rcases lt_trichotomy y 1 with h|h|h
  · rw [H_eq v hy h.ne]
    have le := rpow_le_one hy.le h.le hv.1.le
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr h.le),
      (div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith [self_le_rpow_of_le_one hy.le h.le hv.2.le])⟩
  · simp [h,H,hv.1.le,hv.2.le]
  rw [H_eq v hy h.ne']
  have le := one_le_rpow h.le hv.1.le
  have hi := rpow_le_rpow_of_exponent_le h.le hv.2.le
  rw [rpow_one] at hi
  exact ⟨div_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h.le),
    (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)⟩

end Critical.Gap
