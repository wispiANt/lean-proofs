module

public import Joined.Location.MeshNorm

@[expose] public section

namespace Window.Location

open Finset

/-- The common refinement of a mesh of n labels with a mesh whose size
is m repeats each original value m times. -/
def refineStep {n : ℕ} (hn : 0 < n) (m : ℕ) (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  v ⟨min (j/m) (n-1), (min_le_right _ _).trans_lt (by omega)⟩

theorem refine_step_monotone {n : ℕ} (hn : 0 < n) (m : ℕ) (v : Fin n → ℝ)
    (hv : Monotone v) : Monotone (refineStep hn m v) := by
  intro i j hij
  apply hv
  exact min_le_min_right _ (Nat.div_le_div_right hij)

theorem refine_step_at {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → ℝ)
    (i : Fin n) (j : Fin m) :
    refineStep hn m v (m*i.val+j.val) = v i := by
  have h : (m*i.val+j.val)/m = i.val := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt,add_zero]
  unfold refineStep
  congr 1
  apply Fin.ext
  change min ((m*i.val+j.val)/m) (n-1) = i.val
  rw [h,min_eq_left]
  exact Nat.le_sub_one_of_lt i.isLt

theorem source_mesh_of_step {l M : ℕ} (hl : 0 < l) (hM : 0 < M) (v : Fin l → ℝ)
    (i : Fin l) :
    sourceMeshMean (M := M) (refineStep hl M v) i = v i := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold sourceMeshMean
  simp only [refine_step_at hl hM,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_div_cancel_left₀ _ hm]

theorem target_mesh_of_step {l M : ℕ} (hl : 0 < l) (hM : 0 < M) (v : Fin M → ℝ)
    (i : Fin M) :
    targetMeshMean (l := l) (refineStep hM l v) i = v i := by
  have hm : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold targetMeshMean
  simp only [refine_step_at hM hl,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_div_cancel_left₀ _ hm]

theorem refine_step_sum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → ℝ) (F : ℝ → ℝ) :
    ∑ j ∈ range (n*m), F (refineStep hn m v j) = (m:ℝ)*∑ i : Fin n, F (v i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hh := Fintype.sum_equiv (@finProdFinEquiv n m).symm
    (fun j => F (refineStep hn m v j.val))
    (fun p : Fin n × Fin m => F (v p.1))
    (fun j => by
      let p := (@finProdFinEquiv n m).symm j
      have he : m*p.1.val+p.2.val = j.val := by
        have h := congrArg Fin.val ((@finProdFinEquiv n m).apply_symm_apply j)
        change p.2.val + m*p.1.val = j.val at h
        omega
      rw [← he,refine_step_at hn hm])
  rw [hh,Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_sum]

end Window.Location
