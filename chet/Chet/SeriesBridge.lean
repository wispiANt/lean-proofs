module

public import Chet.Corner

@[expose] public section

namespace Chet
noncomputable section
open PowerSeries Finset

def SeriesWitness (m : ℕ) (r : ℝ) (H A : Series) : Prop :=
  coeff 0 H = r ∧ coeff 0 A = 1 ∧ H*A = H-D H + A*X ∧
  Through m (H^m*A) (C (r^m)*weight) ∧ r^m*((m:ℝ)+1)=1 ∧
  (∀ i<m, 0 < coeff i H) ∧
  (∀ i<m, 0 < 1-∑ j ∈ range (i+1), coeff j H) ∧
  0 < 1-∑ i ∈ range m, (1-∑ j ∈ range (i+1), coeff j H)

theorem series_bridge {S G : Series} {m : ℕ} {a r : ℝ}
    (hm : 0 < m) (ha : 0 < a) (ra : r*a = 1)
    (s0 : coeff 0 S = 1) (g0 : coeff 0 G = 1)
    (gn : ∀ k, 0 < k → k < m → coeff k G < 0)
    (root : RootEq m (m-1) S G)
    (eq : Identity m m a S G ∨ Identity m (m-1) a S G ∧ r^m*((m:ℝ)+1)=1) :
    ∃ H A : Series, SeriesWitness m r H A := by
  obtain ⟨H,h0,hm0,hg⟩ := exists_H hm g0 r
  have rp : 0 < r := pos_of_mul_pos_left (by rw [ra]; exact one_pos) ha.le
  have hr : 0 < coeff 0 H := h0.symm ▸ rp
  obtain ⟨A,a0,hA⟩ := aux_exists hr.ne'
  have hp := root_power hm s0 g0 root hg
  have bridge := normal_iff_identity hr.ne' rp.ne' ra hg hp (le_refl m)
  have full : Normal m m r H := by
    rcases eq with e | ⟨e,b⟩
    · exact bridge.mpr e
    have low := (normal_iff_identity hr.ne' rp.ne' ra hg hp (Nat.sub_le m 1)).mpr e
    exact (residue hm hr.ne' a0 hA low).mpr b
  have low : Normal m (m-1) r H := fun i hi => full i (by omega)
  have hs := pos_H hr g0 hg gn
  have sp : 0 < coeff (m-1) S := by
    have p := coeff_pow_pos hs m hm (m-1) (by omega)
    rw [hp _ le_rfl,coeff_C_mul] at p
    exact pos_of_mul_pos_right p (pow_nonneg rp.le _)
  have wp := W_pos hm ha (bridge.mp full) sp gn
  have bp : ∀ i<m, 0 < 1-∑ j ∈ range (i+1), coeff j H := by
    intro i hi
    rw [← border_eq hg ra i hi,convolution]
    apply sum_pos
    · intro j hj
      exact mul_pos (hs j (by simp at hj; omega)) (wp _ (by omega))
    · exact ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨H,A,h0,a0,hA,(normal_iff hm hr.ne' hA).mp full,
    (residue hm hr.ne' a0 hA low).mp full,hs,bp,?_⟩
  rw [corner_diff hm hm0]
  apply add_pos_of_pos_of_nonneg (bp _ (by omega))
  apply nonneg_of_mul_nonneg_right _ (show 0 < ((m:ℝ)+1)*r^m by positivity)
  rw [corner_coeff hm hr.ne' full]
  apply coeff_pow_nonneg _ _ _ le_rfl
  intro k hk
  rcases hk.eq_or_lt with e | e
  · rw [e,hm0]
  exact (hs k e).le

theorem recurrence_bridge {s g : ℕ → ℝ} {m : ℕ} {a r : ℝ}
    (hm : 0 < m) (ha : 0 < a) (ra : r*a = 1) (har : a^m = (m:ℝ)+1)
    (h : Recurrence m a s g) (gn : ∀ k, 0 < k → k < m → g k < 0) :
    ∃ H A : Series, SeriesWitness m r H A := by
  have e : Recurrence m a (fun k => coeff k (PowerSeries.mk s))
      (fun k => coeff k (PowerSeries.mk g)) := by
    simpa only [coeff_mk] using h
  obtain ⟨low,root⟩ := from_recurrence e
  have rr : r^m*((m:ℝ)+1) = 1 := by rw [← har,← mul_pow,ra,one_pow]
  apply series_bridge hm ha ra e.1 e.2.1 _ root (.inr ⟨low,rr⟩)
  simpa only [coeff_mk] using gn

end
end Chet
