module

public import Mathlib.Algebra.BigOperators.Field
public import Trace

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- Theorem 2 of the draft. A single index family suffices, with zero
weights for traces missing from either system. -/
def Weighted (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w z : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) → (∀ S ∈ T, 0 ≤ z S) →
    (∑ S ∈ T, ∑ U ∈ T, w S * z U *
      (1 - (if Disjoint S U then 0 else 1) / 128)) ≤ 1 →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      2^r * traceLoad r T w x p ≤ 1 ∧
      2^r * traceLoad r T z (blue x) (1-p) ≤ 1

theorem common_of_weighted {r : ℕ} (h : Weighted r) : CommonTrace r := by
  intro V _ _ T w ht hw
  let m := ∑ S ∈ T, w S
  have hm : 0 ≤ m := sum_nonneg hw
  rcases hm.eq_or_lt with hz | hp
  · have hzero : ∀ S ∈ T, w S = 0 := (sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    have vanishes (x : V → ℝ) (p : ℝ) : traceLoad r T w x p = 0 :=
      sum_eq_zero fun S hS => by rw [hzero S hS, zero_mul]
    refine ⟨fun _ => 0, 0, fun _ => Or.inl rfl, by simp, ?_, ?_⟩ <;>
      rw [vanishes, sum_eq_zero hzero, mul_zero]
  let v := fun S => w S / m
  have hv : ∀ S ∈ T, 0 ≤ v S := fun S hS => div_nonneg (hw S hS) hp.le
  have total : ∑ S ∈ T, v S = 1 := by
    unfold v
    rw [← sum_div]
    exact div_self hp.ne'
  obtain ⟨x,p,hx,hp',ha,hb⟩ := h V T v v ht hv hv (by
    calc
      _ ≤ ∑ S ∈ T, ∑ U ∈ T, v S * v U := by
        refine sum_le_sum fun S hS => sum_le_sum fun U hU => ?_
        exact mul_le_of_le_one_right (mul_nonneg (hv S hS) (hv U hU))
          (sub_le_self _ (by split <;> norm_num))
      _ = 1 := by simp_rw [← mul_sum, total, mul_one, total])
  have scale (y : V → ℝ) (q : ℝ) (hb : 2^r * traceLoad r T v y q ≤ 1) :
      traceLoad r T w y q ≤ 1 / 2^r * m := by
    have he : traceLoad r T w y q = traceLoad r T v y q * m := by
      unfold traceLoad
      rw [sum_mul]
      refine sum_congr rfl fun S _ => ?_
      unfold v
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr hb) hp.le
  exact ⟨x,p,hx,hp',scale _ _ ha,scale _ _ hb⟩

theorem of_weighted {r : ℕ} (hr : 1 ≤ r) (h : Weighted r) : Balanced r :=
  of_common hr (common_of_weighted h)

end TwoColours
