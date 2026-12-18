module

public import Nikiforov.Secular

public section
open Matrix SimpleGraph Finset Nikiforov.Balanced
open scoped Classical
namespace Nikiforov.Completion
variable {r n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin r} {k : Fin r}

theorem radius (h : G ≤ complete c) (hz : ∀ i, 0 < sizes c i)
    (hk : 0 < lam (sizes c) k) (i : Fin n) : |eig G i| ≤ lam (sizes c) k := by
  let ρ := lam (sizes c) k
  let u := fun j => 1/(ρ+sizes c (c j))
  have hu (j) : 0 < u j := one_div_pos.mpr (add_pos hk (hz _))
  have hs (j) : ∑ l, (complete c).adjMatrix ℝ l j * u l = ρ*u j := by
    have he (l) : (complete c).adjMatrix ℝ l j * u l =
        u l - (if c l = c j then u j else 0) := by
      rw [adjMatrix_apply]
      by_cases hl : c l = c j
      · simp [show ¬(complete c).Adj l j from not_not.mpr hl,u,hl]
      simp [show (complete c).Adj l j from hl,hl]
    have ht : ∑ l, u l = 1 := by
      rw [← univ.sum_fiberwise c]
      refine Eq.trans ?_ (secular hz hk)
      apply sum_congr rfl
      intro a _
      rw [sum_congr rfl (g := fun _ => 1/(ρ+sizes c a))
        (fun l hl => by dsimp [u]; rw [(mem_filter.mp hl).2])]
      simp [sizes,ρ,div_eq_mul_inv]
    simp_rw [he,sum_sub_distrib,ht,← sum_filter,sum_const,nsmul_eq_mul]
    change 1-sizes c (c j)*(1/(ρ+sizes c (c j))) = ρ*(1/(ρ+sizes c (c j)))
    have hp : 0 < ρ+sizes c (c j) := add_pos hk (hz _)
    field_simp
    ring
  let v : Fin n → ℝ := (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i
  have hn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hp : 0 < ∑ l, u l * |v l| := sum_pos' (fun l _ =>
    mul_nonneg (hu l).le (abs_nonneg _)) ⟨j,mem_univ _,mul_pos (hu j) (abs_pos.mpr hj)⟩
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ l, u l * |∑ j, G.adjMatrix ℝ l j * v j| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      have hev : G.adjMatrix ℝ *ᵥ v = eig G i • v :=
        (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i
      rw [show ∑ j, G.adjMatrix ℝ l j * v j = eig G i*v l from congrFun hev l,abs_mul,mul_left_comm]
    _ ≤ ∑ l, ∑ j, (complete c).adjMatrix ℝ l j * u l * |v j| := by
      apply sum_le_sum
      intro l _
      apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hu l).le)
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [adjMatrix_apply,adjMatrix_apply]
      by_cases he : G.Adj l j
      · simp [he,h he]
      simp only [ite_eq_right he,zero_mul,abs_zero,mul_zero]
      split <;> simp [mul_nonneg (hu l).le (abs_nonneg _)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul,hs,mul_assoc,← mul_sum]
      rfl

theorem upper {q d w : ℝ} (hn : r ≤ n) (hn' : 0 < (n:ℝ)) (hq : 0 < q)
    (h : G < complete c) (hz : ∀ i, 0 < sizes c i) (hk : 0 < lam (sizes c) k)
    (hd : 0 < d) (hle : lam (sizes c) k ≤ n*d) (hw : w*n^2 ≤ 1) :
    energy (2+q) G ≤ (n:ℝ)^(2+q)*(d^(1+q)*(1-2*w/d)) := by
  have he : edges G+1 ≤ edges (complete c) := by
    unfold edges
    exact_mod_cast card_lt_card (edgeFinset_strict_mono h)
  have hl : 2*edges G ≤ (n:ℝ)^2*(d-2*w) := by
    linarith [average hn hz hk,mul_le_mul_of_nonneg_left hle hn'.le]
  calc
    _ ≤ ∑ i, eig G i ^ 2 * ((n:ℝ)*d)^q := by
      apply sum_le_sum
      intro i _
      change |eig G i|^(2+q) ≤ _
      rw [Real.rpow_add' (abs_nonneg _) (by linarith : (2:ℝ)+q ≠ 0),Real.rpow_two,sq_abs]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) ((radius h.le hz hk i).trans hle) hq.le) (sq_nonneg _)
    _ = 2*edges G*((n:ℝ)*d)^q := by rw [← sum_mul,second]
    _ ≤ (n:ℝ)^2*(d-2*w)*((n:ℝ)*d)^q := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      rw [Real.rpow_add hn',Real.rpow_two,Real.rpow_add hd,Real.rpow_one,Real.mul_rpow hn'.le hd.le]
      field_simp

end Nikiforov.Completion
