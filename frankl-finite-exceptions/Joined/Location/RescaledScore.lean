module

public import Joined.Location.StepMesh

@[expose] public section

namespace Window.Location

open Finset

noncomputable def upwardMeshScore {l L : ℕ} (hl : 0 < l) (u : Fin l → ℝ) : Fin L → ℝ :=
  targetMeshMean (l := l) (refineStep hl L u)

theorem upward_mesh_score_mono {l L : ℕ} (hl : 0 < l) (u : Fin l → ℝ) (hu : Monotone u) :
    Monotone (upwardMeshScore (L := L) hl u) := by
  intro x y hxy
  unfold upwardMeshScore targetMeshMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun j _ => refine_step_monotone hl L u hu ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hxy) _

theorem upward_mesh_score_bound {l L : ℕ} (hl : 0 < l) (u : Fin l → ℝ)
    (A : ℝ) (_hA : 0 ≤ A) (hu : ∀ x, |u x| ≤ A) :
    ∀ j, |upwardMeshScore (L := L) hl u j| ≤ A := by
  intro j
  have hL : (0:ℝ) < l := by exact_mod_cast hl
  unfold upwardMeshScore targetMeshMean
  rw [abs_div,abs_of_pos hL,div_le_iff₀ hL]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin l, A := sum_le_sum fun _ _ => hu _
    _ = _ := by simp [mul_comm]

theorem upward_mesh_score_norm_gap {l L k : ℕ} (hl : 0 < l) (hL : l ≤ L)
    (hk : 0 < k) (u : Fin l → ℝ) (hu : Monotone u)
    (hNorm : (k:ℝ)/l*(∑ i, u i^2) = 1) :
    let v := upwardMeshScore (L := L) hl u
    (1-√((k:ℝ)/L*(∑ j, v j^2)))^2 ≤ 12*((L-l:ℕ):ℝ)/l := by
  intro v
  have hL₀ : 0 < L := hl.trans_le hL
  let w := refineStep hl L u
  have h := embedding_mesh_norm_comparison hl hL w (refine_step_monotone hl L u hu)
  change (√((∑ i : Fin l, (sourceMeshMean (M := L) w i)^2)/l)-
      √((∑ j : Fin L, v j^2)/L))^2 ≤ _ at h
  have hSource (i : Fin l) : sourceMeshMean (M := L) w i = u i :=
    source_mesh_of_step hl hL₀ u i
  simp_rw [hSource] at h
  rw [refine_step_sum hl hL₀ u (fun x => x^2)] at h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hL' : (0:ℝ) < L := by exact_mod_cast hL₀
  have hW : ((L:ℝ)*(∑ i, u i^2))/((l*L:ℕ):ℝ) = 1/(k:ℝ) := by
    push_cast
    field_simp
    have h := hNorm
    field_simp at h
    nlinarith only [h]
  have h := mul_le_mul_of_nonneg_left h hk'.le
  rw [hW] at h
  have hEq (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
      (k:ℝ)*(√U-√V)^2 = (√((k:ℝ)*U)-√((k:ℝ)*V))^2 := by
    rw [Real.sqrt_mul hk'.le,Real.sqrt_mul hk'.le,← mul_sub,mul_pow,Real.sq_sqrt hk'.le]
  rw [hEq _ _ (by positivity) (by positivity)] at h
  have hFirst : (k:ℝ)*((∑ i, u i^2)/l) = 1 := by calc
    _ = (k:ℝ)/l*(∑ i, u i^2) := by ring
    _ = _ := hNorm
  have hSecond : (k:ℝ)*((∑ j, v j^2)/L) = (k:ℝ)/L*(∑ j, v j^2) := by ring
  rw [hFirst,hSecond,Real.sqrt_one] at h
  exact h.trans_eq (by field_simp)

end Window.Location
