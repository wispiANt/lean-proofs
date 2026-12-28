module

public import Chord.PoissonChordTransfer

@[expose] public section

/-! Inversion of the two-rank Poisson chord at a prescribed total mean. -/

open Set

namespace Chord

theorem poisCDF_mem_Ioo (k : ℕ) {x : ℝ} (hx : 0 < x) : poisCDF k x ∈ Ioo 0 1 := by
  have h₀ : poisCDF k 0 = 1 := by
    unfold poisCDF
    rw [neg_zero,Real.exp_zero,one_mul,Finset.sum_eq_single 0]
    · norm_num
    · intro j hj hne
      rw [zero_pow hne,zero_div]
    · simp
  refine ⟨?_,by simpa only [h₀] using
    poisCDF_strictAntiOn k (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx.le) hx⟩
  unfold poisCDF
  apply mul_pos (Real.exp_pos _)
  apply Finset.sum_pos'
    (fun j _ => div_nonneg (pow_nonneg hx.le _) (Nat.cast_nonneg (j.factorial : ℕ)))
  exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem poisCDF_rank_succ (k : ℕ) {x : ℝ} (hx : 0 < x) : poisCDF k x < poisCDF (k+1) x := by
  unfold poisCDF
  rw [Finset.sum_range_succ (n := k+1)]
  exact mul_lt_mul_of_pos_left
    (lt_add_of_pos_right _ (div_pos (pow_pos hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))) (Real.exp_pos _)

theorem poisQuantile_eq_of_cdf (k : ℕ) {p x : ℝ}
    (hp : p ∈ Ioo 0 1) (hx : 0 < x) (he : poisCDF k x = p) :
    poisQuantile k p = x :=
  (poisCDF_strictAntiOn k).injOn (mem_Ici.mpr (poisQuantile_spec k hp).1.le) (mem_Ici.mpr hx.le)
    ((poisQuantile_spec k hp).2.trans he.symm)

theorem poissonChord_strictAntiOn {k : ℕ} {f : ℝ} (hf : f ∈ Ico 0 1) :
    StrictAntiOn (poissonChord k f) (Ioo 0 1) := by
  intro p hp q hq hpq
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (poisQuantile_strictAntiOn k hp hq hpq) (sub_pos.mpr hf.2))
    (mul_le_mul_of_nonneg_left ((poisQuantile_strictAntiOn (k+1) hp hq hpq).le) hf.1)

theorem continuousAt_poissonChord {k : ℕ} {f p : ℝ} (hp : p ∈ Ioo 0 1) :
    ContinuousAt (poissonChord k f) p :=
  ((continuousAt_poisQuantile k hp).const_mul (1-f)).add
    ((continuousAt_poisQuantile (k+1) hp).const_mul f)

theorem exists_poissonChordLevel {k : ℕ} {f x : ℝ}
    (hf : f ∈ Ico 0 1) (hx : 0 < x) :
    ∃ p ∈ Ioo (0 : ℝ) 1, poissonChord k f p = x := by
  let p := poisCDF k x
  let q := poisCDF (k+1) x
  have hp : p ∈ Ioo (0 : ℝ) 1 := poisCDF_mem_Ioo k hx
  have hq : q ∈ Ioo (0 : ℝ) 1 := poisCDF_mem_Ioo (k+1) hx
  have hpq : p < q := poisCDF_rank_succ k hx
  have he₀ := poisQuantile_eq_of_cdf k hp hx (show poisCDF k x=p from rfl)
  have he₁ := poisQuantile_eq_of_cdf (k+1) hq hx (show poisCDF (k+1) x=q from rfl)
  have hV := poisQuantile_strictAntiOn (k+1) hp hq hpq
  have hU := poisQuantile_strictAntiOn k hp hq hpq
  rw [he₁] at hV
  rw [he₀] at hU
  have hLo : poissonChord k f q ≤ x := by
    unfold poissonChord
    rw [he₁]
    have hh := add_le_add (mul_le_mul_of_nonneg_left hU.le (sub_nonneg.mpr hf.2.le)) (le_refl (f*x))
    rwa [show (1-f)*x+f*x=x by ring] at hh
  have hHi : x ≤ poissonChord k f p := by
    unfold poissonChord
    rw [he₀]
    have hh := add_le_add (le_refl ((1-f)*x)) (mul_le_mul_of_nonneg_left hV.le hf.1)
    rwa [show (1-f)*x+f*x=x by ring] at hh
  have hCon : ContinuousOn (poissonChord k f) (Icc p q) := fun t ht =>
    (continuousAt_poissonChord ⟨hp.1.trans_le ht.1,ht.2.trans_lt hq.2⟩).continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hpq.le hCon (show x ∈ Icc _ _ from ⟨hLo,hHi⟩)
  exact ⟨r,⟨hp.1.trans_le hr.1,hr.2.trans_lt hq.2⟩,he⟩

noncomputable def poissonChordLevel (k : ℕ) {f : ℝ} (hf : f ∈ Ico 0 1) (x : ℝ) : ℝ :=
  if hx : 0 < x then (exists_poissonChordLevel (k := k) hf hx).choose else 0

theorem poissonChordLevel_spec {k : ℕ} {f x : ℝ} (hf : f ∈ Ico 0 1) (hx : 0 < x) :
    poissonChordLevel k hf x ∈ Ioo 0 1 ∧ poissonChord k f (poissonChordLevel k hf x) = x := by
  rw [poissonChordLevel,dite_eq_left hx]
  exact (exists_poissonChordLevel hf hx).choose_spec

end Chord
