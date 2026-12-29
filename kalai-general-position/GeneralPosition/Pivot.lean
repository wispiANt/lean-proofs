module

public import GeneralPosition.Limit

@[expose] public section

namespace Cascade.Degree
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {M N : Mat I} {j : I}

lemma coord_col (hm : M.det ≠ 0) (i j : I) :
    coord M i (M.col j) = if i = j then 1 else 0 := by
  rw [← mulVec_single_one,coord_mul _ hm]
  by_cases h : i = j <;> simp [h]

lemma pivot_det (hm : M.det ≠ 0) (hn : N.det ≠ 0) (h : Agree M N j) :
    N.det = -(M.det * coord M j (-N.col j)) := by
  have he := coord_det h hm hn (N.col j)
  rw [coord_col hn,ite_eq_left rfl,mul_one] at he
  rw [map_neg,mul_neg,neg_neg,he]

lemma pivot_coeff (hm : M.det ≠ 0) (hn : N.det ≠ 0) (h : Agree M N j) (i : I) :
    coord M j (-N.col j) * coord N i (-M.col j) =
      if i = j then 1 else coord M i (-N.col j) := by
  by_cases hi : i = j
  · subst i
    have he := coord_det h hm hn (-M.col j)
    rw [map_neg,coord_col hm,ite_eq_left rfl,pivot_det hm hn h] at he
    rw [ite_eq_left rfl]
    apply mul_left_cancel₀ hm
    linarith
  let z := - N.col j - coord M j (-N.col j) • M.col j
  have hz : coord M j z = 0 := by simp [z,coord_col hm]
  have he := on_wall h hm hn hz i
  simp only [z,map_sub,map_smul,smul_eq_mul,map_neg,coord_col hn,coord_col hm,
    ite_eq_right hi] at he
  rw [ite_eq_right hi,map_neg,map_neg,map_neg]
  linarith

lemma pivot_zero (hm : M.det ≠ 0) (hn : N.det ≠ 0) (h : Agree M N j)
    (i : I) (hi : i ≠ j) (hz : coord M i (-N.col j) = 0) (x : I → ℝ) :
    coord M i x = coord N i x := by
  let z := x - coord M j x • M.col j
  have he := on_wall h hm hn (z := z) (by simp [z,coord_col hm]) i
  have hne : coord M j (-N.col j) ≠ 0 := by
    intro hh
    exact hn (by rw [pivot_det hm hn h,hh,mul_zero,neg_zero])
  have h0 := pivot_coeff hm hn h i
  rw [ite_eq_right hi,hz] at h0
  have hh := (mul_eq_zero.mp h0).resolve_left hne
  rw [map_neg,neg_eq_zero] at hh
  simpa [z,coord_col hm,hh,hi] using he

lemma pivot_near (hm : M.det ≠ 0) (hn : N.det ≠ 0) (h : Agree M N j)
    {J : Finset I} (hj : j ∈ J) {x : I → ℝ} (hc : near J M (-N.col j) x) :
    near J N (-M.col j) x := by
  have hp : 0 < coord M j (-N.col j) := (hc j hj).resolve_right (fun hh => hn
    (by rw [pivot_det hm hn h,hh.1,mul_zero,neg_zero]))
  intro i hi
  have he := pivot_coeff hm hn h i
  split at he
  · exact Or.inl ((mul_pos_iff_of_pos_left hp).mp (he.trans_gt one_pos))
  rename_i hij
  rcases hc i hi with ha|⟨ha,hb⟩
  · exact Or.inl ((mul_pos_iff_of_pos_left hp).mp (he.trans_gt ha))
  exact Or.inr ⟨(mul_eq_zero.mp (he.trans ha)).resolve_left hp.ne',
    hb.trans_eq (pivot_zero hm hn h i hij ha x)⟩

theorem pivot_term (h : Agree M N j) (he : M.det ≠ 0 ↔ N.det ≠ 0)
    {J : Finset I} (hj : j ∈ J) (x : I → ℝ) :
    localTerm J N (-M.col j) x = localTerm J M (-N.col j) x * coord M j (-N.col j) := by
  classical
  by_cases hm : M.det = 0
  · have hn : N.det = 0 := by by_contra hn; exact he.mpr hn hm
    simp [localTerm,hm,hn]
  have hn := he.mp hm
  have hh : near J M (-N.col j) x ↔ near J N (-M.col j) x :=
    ⟨pivot_near hm hn h hj,pivot_near hn hm (fun k hk u => (h k hk u).symm) hj⟩
  by_cases hc : near J M (-N.col j) x
  · have hp : 0 < coord M j (-N.col j) := (hc j hj).resolve_right (fun he => hn
      (by rw [pivot_det hm hn h,he.1,mul_zero,neg_zero]))
    simp only [localTerm,ite_eq_left hc,ite_eq_left (hh.mp hc),pivot_det hm hn h,
      abs_neg,abs_mul,abs_of_pos hp]
  simp [localTerm,hh,mt hh.mpr hc]

end
end Cascade.Degree
