module

public import Zhang.Norm
public import Zhang.Positive

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section

lemma sum_half {n K : Type*} [RCLike K] (P E Q F : Mat n K) :
    half P E + half Q F + half Q (-F) + half P (-E) = P+Q := by
  unfold half
  module

theorem attain_lower {r : ℝ} (hr : Root r) :
    ∃ A B C D : Mat (Fin 3) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D = 1 ∧
      ‖block A B C D‖ = f r / 4 ∧ -f r ∈ spectrum ℝ ((4:ℝ) • block A B C D) := by
  obtain ⟨P,E,Q,F,d,s,e⟩ := negative_model hr
  obtain ⟨a,b,g,h,_,w⟩ := d.recover
  refine ⟨_,_,_,_,a,b,g,h,(sum_half P E Q F).trans s,?_,?_⟩
  · have t := (d.norm_eq hr).mpr ⟨![1,0,0],by simp,e⟩
    rw [← w,norm_real] at t
    norm_num at t
    linarith
  · rw [w,mem_iff]
    exact ⟨![1,0,0],by simp,by rw [neg_smul]; exact e⟩

theorem attain_upper :
    ∃ A B C D : Mat (Fin 4) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D ≤ 1 ∧
      ‖A+B+C+D‖ = 1 ∧ c ∈ spectrum ℝ ((4:ℝ) • block A B C D) := by
  obtain ⟨P,E,Q,F,d,e,s⟩ := positive_model
  obtain ⟨a,b,g,h,u,w⟩ := d.recover
  refine ⟨_,_,_,_,a,b,g,h,u,?_,?_⟩
  · have i := add_nonneg d.pp d.qq
    rw [sum_half] at u ⊢
    have l : (1:ℝ) ∈ spectrum ℝ (P+Q) := mem_iff.mpr ⟨![0,1,0,0],by simp,by simpa using s⟩
    have j := eig_le i.posSemidef.isHermitian l
    refine le_antisymm ?_ (by simpa using j)
    rw [norm_eig i.posSemidef.isHermitian,pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have m := i.posSemidef.isHermitian.eigenvalues_mem_spectrum_real x
    rw [Function.comp_apply,RCLike.norm_ofReal,abs_of_nonneg (i.posSemidef.eigenvalues_nonneg x)]
    exact (le_algebraMap_iff_spectrum_le (show IsSelfAdjoint (P+Q) from
      i.posSemidef.isHermitian)).mp (by simpa using u) _ m
  · rw [w,mem_iff]
    exact ⟨![1,0,0,0],by simp,e⟩
