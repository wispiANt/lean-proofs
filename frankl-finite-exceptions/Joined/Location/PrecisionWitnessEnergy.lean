module

public import Joined.Location.PrecisionRescaledWitness

@[expose] public section

namespace Window.Location

open Finset

private theorem squared_mean_comparison {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (√A-√B)^2 ≤ A/4) : A/4 ≤ B ∧ B ≤ 4*A := by
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have h₁ : √A/2 ≤ √B := by
    by_contra! hc
    have hd : √A/2 < √A-√B := by linarith only [hc]
    nlinarith only [h,hA,mul_pos (sub_pos.mpr hd)
      (show 0 < (√A-√B)+√A/2 by linarith only [hd,Real.sqrt_nonneg A])]
  have h₂ : √B ≤ 2*√A := by
    by_contra! hc
    have hd : √A/2 < √B-√A := by linarith only [hc,Real.sqrt_nonneg A]
    nlinarith only [h,hA,mul_pos (sub_pos.mpr hd)
      (show 0 < (√B-√A)+√A/2 by linarith only [hd,Real.sqrt_nonneg A])]
  exact ⟨by nlinarith only [hA,hB,pow_le_pow_left₀ (by positivity : 0 ≤ √A/2) h₁ 2],
    by nlinarith only [hA,hB,pow_le_pow_left₀ (Real.sqrt_nonneg B) h₂ 2]⟩

private theorem mesh_sum_comparison {l M : ℝ} (hl : 0 < l) (hM : 0 < M)
    (hRatio : l/2 ≤ M ∧ M ≤ 2*l) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : (√(A/l)-√(B/M))^2 ≤ (A/l)/4) : A/8 ≤ B ∧ B ≤ 8*A := by
  obtain ⟨h₁,h₂⟩ := squared_mean_comparison (div_nonneg hA hl.le) (div_nonneg hB hM.le) h
  have h₃ := mul_le_mul_of_nonneg_left hRatio.1 (div_nonneg (div_nonneg hA hl.le) (by norm_num : (0:ℝ) ≤ 4))
  have h₄ := mul_le_mul_of_nonneg_left hRatio.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (div_nonneg hA hl.le))
  constructor
  · apply ((show A/8 = (A/l/4)*(l/2) by field_simp; ring).le.trans h₃).trans
    exact (le_div_iff₀ hM).mp h₁
  · exact ((div_le_iff₀ hM).mp h₂).trans (h₄.trans_eq (by field_simp; ring))

theorem upward_mesh_sum_comparison {l M : ℕ} (hl : 0 < l) (hM : l ≤ M)
    (hRatio : ((M-l:ℕ):ℝ)/l ≤ 1/48) (v : Fin l → ℝ) (hv : Monotone v) :
    let A := ∑ x,(v x)^2
    let B := ∑ y : Fin M,(upwardMeshScore hl v y)^2
    A/8 ≤ B ∧ B ≤ 8*A := by
  intro A B
  have hL := hl.trans_le hM
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hL' : (0:ℝ) < M := by exact_mod_cast hL
  have h₁ : l/2 ≤ (M:ℝ) ∧ (M:ℝ) ≤ 2*l := by
    rw [Nat.cast_sub hM] at hRatio
    have h := (div_le_iff₀ hl').mp hRatio
    have hm : (l:ℝ) ≤ M := by exact_mod_cast hM
    constructor <;> linarith only [h,hm,hl']
  have h := embedding_mesh_norm_comparison hl hM (refineStep hl M v) (refine_step_monotone hl M v hv)
  have he : sourceMeshMean (M := M) (refineStep hl M v) = v := funext (source_mesh_of_step hl hL v)
  rw [he,refine_step_sum hl hL v (fun z => z^2),Nat.cast_mul] at h
  change (√(A/l)-√(B/M))^2 ≤ 12*((M-l:ℕ):ℝ)/l*((M:ℝ)*A/((l:ℝ)*M)) at h
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  rw [show (M:ℝ)*A/((l:ℝ)*M) = A/l by field_simp] at h
  apply mesh_sum_comparison hl' hL' h₁ hA hB
  refine h.trans ?_
  have h₂ : 12*((M-l:ℕ):ℝ)/l ≤ 1/4 := by rw [mul_div_assoc]; linarith only [hRatio]
  exact (mul_le_mul_of_nonneg_right h₂ (div_nonneg hA hl'.le)).trans_eq (by ring)

theorem downward_mesh_sum_comparison {l M : ℕ} (hl : 0 < l) (hM : l ≤ M)
    (hRatio : ((M-l:ℕ):ℝ)/l ≤ 1/48) (v : Fin M → ℝ) (hv : Monotone v) :
    let A := ∑ y,(v y)^2
    let B := ∑ x : Fin l,(downwardMeshScore (hl.trans_le hM) v x)^2
    A/8 ≤ B ∧ B ≤ 8*A := by
  intro A B
  have hL := hl.trans_le hM
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hL' : (0:ℝ) < M := by exact_mod_cast hL
  have h₁ : (M:ℝ)/2 ≤ l ∧ (l:ℝ) ≤ 2*M := by
    rw [Nat.cast_sub hM] at hRatio
    have h := (div_le_iff₀ hl').mp hRatio
    have hm : (l:ℝ) ≤ M := by exact_mod_cast hM
    constructor <;> linarith only [h,hm,hl']
  have h := embedding_mesh_norm_comparison hl hM (refineStep hL l v) (refine_step_monotone hL l v hv)
  have he : targetMeshMean (l := l) (refineStep hL l v) = v := funext (target_mesh_of_step hl hL v)
  rw [he,mul_comm l M,refine_step_sum hL hl v (fun z => z^2),Nat.cast_mul] at h
  change (√(B/l)-√(A/M))^2 ≤ 12*((M-l:ℕ):ℝ)/l*((l:ℝ)*A/((M:ℝ)*l)) at h
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  rw [show (l:ℝ)*A/((M:ℝ)*l) = A/M by field_simp] at h
  apply mesh_sum_comparison hL' hl' h₁ hA hB
  rw [show (√(A/M)-√(B/l))^2 = (√(B/l)-√(A/M))^2 by ring]
  refine h.trans ?_
  have h₂ : 12*((M-l:ℕ):ℝ)/l ≤ 1/4 := by rw [mul_div_assoc]; linarith only [hRatio]
  exact (mul_le_mul_of_nonneg_right h₂ (div_nonneg hA hL'.le)).trans_eq (by ring)

end Window.Location
