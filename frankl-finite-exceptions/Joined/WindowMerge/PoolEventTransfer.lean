module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem sum_event_fibers {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
    (obs : Ω → B) (w : Ω → ℝ) (E : B → Prop) [DecidablePred E] :
    (∑ u, if E u then (∑ x, if obs x = u then w x else 0) else 0) =
      ∑ x, if E (obs x) then w x else 0 := by
  classical
  have h (u : B) :
      (if E u then (∑ x, if obs x = u then w x else 0) else 0) =
      ∑ x, if obs x = u then (if E u then w x else 0) else 0 := by
    by_cases hu : E u <;> simp [hu]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (obs x)]
  · simp only [ite_true]
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

/-- The squared mass of an event under a density is bounded by its
reference mass times the reference second moment of that density. -/
theorem pool_event_transfer {K : ℕ} {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)] (v : Fin M → ℝ)
    (c l : ℝ) (hl : 0 < l) (hK : ⌊l+l⌋₊ ≤ K)
    (hv : ∀ i, 2*c^2*(v i)^2 ≤ 1)
    (E : Finset (Fin M) → Prop) [DecidablePred E] :
    let F := fun U => if E U then (1 : ℝ) else 0
    (tiltedPoolExpect (K := K) (I := I) (O := O) v l (c*l) F)^2 ≤
      (poolExpect (K := K) (I := I) (O := O) F 1) *
        Real.exp (16*l*c^2*((∑ i, (v i)^2)/M)) := by
  intro F
  let P := PoolPositions K I O ≃ Fin M
  let D := Fin (⌊l+l⌋₊+1) × P
  let w (z : D) := resetCountMass l z.1/(Fintype.card P : ℝ)
  let f (z : D) := ∏ j ∈ Finset.range z.1.val, (1 + c*poolSlot v j z.2)
  let o (z : D) := referencePool z.2
  let mass (U : Finset (Fin M)) := ∑ z, if o z = U then w z else 0
  let num (U : Finset (Fin M)) := ∑ z, if o z = U then w z*f z else 0
  let ρ (U : Finset (Fin M)) := num U/mass U
  have hw (z : D) : 0 ≤ w z := div_nonneg (reset_count_mass_nonneg l hl.le _) (Nat.cast_nonneg _)
  have hm (U : Finset (Fin M)) : 0 ≤ mass U :=
    Finset.sum_nonneg fun z _ => by split <;> first | exact hw z | rfl
  have hnum (U : Finset (Fin M)) : mass U * ρ U = num U := by
    by_cases h0 : mass U = 0
    · have hterm (z : D) : (if o z = U then w z else 0) = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun i _ => by split <;> first | exact hw i | rfl)).mp h0
        simp
      have hzero : num U = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : o z = U
        · have hn := hterm z
          rw [ite_eq_left hz] at hn
          simp [hz, hn]
        · simp [hz]
      rw [h0, zero_mul, hzero]
    · unfold ρ
      field_simp
  have href : (∑ U, if E U then mass U else 0) =
      poolExpect (K := K) (I := I) (O := O) F 1 := by
    rw [sum_event_fibers o w E]
    have h := poisson_pool_joint_expectation (K := K) (I := I) (O := O) v l 0 F
    change (∑ z : D, w z * (F (o z) * _)) = _ at h
    simp [F, tiltedPoolExpect] at h
    simpa [mul_comm] using h
  have htilt : (∑ U, if E U then num U else 0) =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (c*l) F := by
    rw [sum_event_fibers o (fun z => w z*f z) E]
    have h := poisson_pool_joint_expectation (K := K) (I := I) (O := O) v l (c*l) F
    rw [show c*l/l = c by field_simp [hl.ne']] at h
    change (∑ z : D, w z * (F (o z)*f z)) = _ at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : E (o z) <;> simp [F, hz]
  have hL2 : (∑ U, mass U*(ρ U)^2) ≤
      Real.exp (16*l*c^2*((∑ i, (v i)^2)/M)) :=
    poisson_pool_density_L2 hM v c l hl.le hK hv
  have hsq : (∑ U, if E U then num U else 0)^2 ≤
      (∑ U, if E U then mass U else 0)*(∑ U, mass U*(ρ U)^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro U _
      split <;> first | exact hm _ | rfl
    · intro U _
      exact mul_nonneg (hm U) (sq_nonneg _)
    · intro U _
      by_cases h : E U
      · simp only [h, ite_true, ← hnum U, mul_pow]
        exact le_of_eq (by ring)
      · simp [h]
  rw [← htilt, ← href]
  exact hsq.trans (mul_le_mul_of_nonneg_left hL2 (Finset.sum_nonneg fun U _ => by
    split <;> first | exact hm _ | rfl))

end
end WindowMerge
