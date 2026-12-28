module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Joined.Projection

@[expose] public section

/-! The squared coordinate mass on the ends is bounded by the end
projection of the centered score vector (§6.2, Step 3). -/

open Finset Set
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

private def incPrefix {M : ℕ} (i : Fin M) : Vec M :=
  prefixVec M (i.val+1)-prefixVec M i.val

private theorem incPrefix_coord {M : ℕ} (i j : Fin M) :
    incPrefix i j = (if i=j then 1 else 0)-(1 : ℝ)/M := by
  change (((if j.val < i.val+1 then 1 else 0) : ℝ) - (i.val+1 : ℕ)/(M:ℝ)) -
      (((if j.val < i.val then 1 else 0) : ℝ) - (i.val:ℝ)/M) = _
  push_cast
  rcases lt_trichotomy j i with h|rfl|h
  · have h' : j.val < i.val+1 := by omega
    simp only [ite_eq_left (show j.val < i.val from h),ite_eq_left h',ite_eq_right (ne_of_gt h)]
    ring
  · simp only [Nat.lt_succ_self,lt_self_iff_false,↓reduceIte]
    ring
  · have h' : ¬ j.val < i.val+1 := by omega
    simp only [ite_eq_right (show ¬ j.val < i.val from not_lt_of_ge h.le),ite_eq_right h',ite_eq_right (ne_of_lt h)]
    ring

private theorem incPrefix_mem {M L : ℕ} (i : Fin M)
    (h : i.val+1 ≤ L ∨ M-i.val ≤ L) : incPrefix i ∈ endPrefixSpan M L := by
  apply Submodule.sub_mem
  · apply Submodule.subset_span
    use i.val+1
    refine ⟨⟨i.isLt,?_⟩,rfl⟩
    rcases h with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by omega)
  · apply Submodule.subset_span
    use i.val
    refine ⟨⟨i.isLt.le,?_⟩,rfl⟩
    rcases h with h|h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans h

theorem endPrefix_coordinate_energy {M L : ℕ} (hM : 0 < M) (v : Vec M)
    (hv : ∑ i : Fin M, v i = 0) (J : Finset (Fin M))
    (hJ : ∀ i ∈ J, i.val+1 ≤ L ∨ M-i.val ≤ L) :
    (∑ i ∈ J, (v i)^2) ≤ ‖(endPrefixSpan M L).starProjection v‖^2 := by
  classical
  let V := endPrefixSpan M L
  let z : Vec M := ∑ i ∈ J, v i • incPrefix i
  let q : Vec M := WithLp.toLp 2 (fun i : Fin M => if i ∈ J then v i else 0)
  let t : ℝ := (∑ i ∈ J, v i)/M
  let c : Vec M := WithLp.toLp 2 (fun _ : Fin M => t)
  let E := ∑ i ∈ J, (v i)^2
  have hzV : z ∈ V := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (incPrefix_mem i (hJ i hi))
  have hz : z = q-c := by
    ext j
    change (∑ i ∈ J, v i • incPrefix i) j = (if j ∈ J then v j else 0)-t
    rw [show ((∑ i ∈ J, v i • incPrefix i) : Vec M) j =
      ∑ i ∈ J, v i * incPrefix i j by
        simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]]
    simp_rw [incPrefix_coord,mul_sub,mul_ite,mul_one,mul_zero]
    rw [sum_sub_distrib,sum_ite_eq',← sum_mul]
    dsimp [t]
    ring
  have hEq : ⟪v,z⟫ = E := by
    rw [hz,inner_sub_right]
    have hq : ⟪v,q⟫ = E := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply',conj_trivial]
      change (∑ j : Fin M, v j * (if j ∈ J then v j else 0)) = _
      simp_rw [mul_ite,mul_zero]
      rw [← sum_filter,filter_mem_eq_inter,Finset.univ_inter]
      exact sum_congr rfl fun _ _ => by ring
    have hc : ⟪v,c⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply',conj_trivial]
      change (∑ j : Fin M, v j*t) = 0
      rw [← sum_mul,hv,zero_mul]
    rw [hq,hc,sub_zero]
  have hnorm : ‖z‖^2 ≤ E := by
    have hqnorm : ‖q‖^2 = E := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ j : Fin M, (if j ∈ J then v j else 0)^2) = _
      simp_rw [ite_pow,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [← sum_filter,filter_mem_eq_inter,Finset.univ_inter]
    have hqsum : (∑ j : Fin M, q j) = ∑ j ∈ J, v j := by
      change (∑ j : Fin M, if j ∈ J then v j else 0) = _
      rw [← sum_filter,filter_mem_eq_inter,Finset.univ_inter]
    have hqc : ⟪q,c⟫ = (M:ℝ)*t^2 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply',conj_trivial]
      change (∑ j : Fin M, q j*t) = _
      rw [← sum_mul,hqsum]
      have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
      dsimp [t]
      field_simp [hM']
    have hcn : ‖c‖^2 = (M:ℝ)*t^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ _j : Fin M,t^2) = _
      simp [nsmul_eq_mul]
    rw [hz,norm_sub_sq_real,hqnorm,hqc,hcn]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg t)]
  have hs : ⟪V.starProjection v,z⟫ = E := by
    have h := V.inner_orthogonalProjectionOnto_eq_of_mem_right (u := ⟨z,hzV⟩) v
    exact h.trans hEq
  have hc := real_inner_le_norm (V.starProjection v) z
  rw [hs] at hc
  have hE : 0 ≤ E := sum_nonneg fun i _ => sq_nonneg (v i)
  have hp : E^2 ≤ ‖V.starProjection v‖^2*‖z‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hE hc 2
  have h' := hp.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg ‖V.starProjection v‖))
  change E ≤ ‖V.starProjection v‖^2
  by_cases h₀ : E = 0
  · simpa only [h₀] using sq_nonneg ‖V.starProjection v‖
  · have hh : 0 < E := lt_of_le_of_ne hE (Ne.symm h₀)
    apply le_of_mul_le_mul_right _ hh
    simpa only [pow_two] using h'

end Diffuse
