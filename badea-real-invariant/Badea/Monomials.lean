module

public import Badea.StageTransfer

@[expose] public section

/-! Strong products and real monomials with changing degrees.
The estimates at the birth stage control the action on the old stage.
Subsequent transfer estimates control the action in the completion. -/

open Filter Topology

namespace Badea

/-- Products pass to strong limits. Only the outer maps require a uniform bound. -/
theorem strong_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : ℕ → E →L[ℝ] E} {T C : E →L[ℝ] E} {M : ℝ}
    (hu : ∀ n, ‖U n‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (T x)))
    (hc : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (C x))) (x : E) :
    Tendsto (fun n => (U n * V n) x) atTop (𝓝 ((T * C) x)) := by
  have ha : Tendsto (fun n => U n (V n x - C x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => M * ‖V n x - C x‖)
    · intro n
      exact ((U n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))
    · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (hc x)).const_mul M
  simpa only [mul_apply_eq_comp, map_sub, sub_add_cancel, zero_add] using ha.add (ht (C x))

variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℝ (K n)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluating a fixed positive power and scaling by a fixed real coefficient
commutes with passage to the strong limit. -/
theorem fixed_monomial
    (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n)
    (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
    (U : ∀ n, K n →L[ℝ] K n) (T : H →L[ℝ] H)
    (hu : ∀ n, ‖U n‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (U n) x) atTop (𝓝 (T x)))
    (a : ℝ) (k : ℕ) (hk : 0 < k) (x : H) :
    Tendsto (fun n => extendStage (J n) (P n) (a • (U n) ^ k) x)
      atTop (𝓝 ((a • T ^ k) x)) := by
  let A := fun n => extendStage (J n) (P n) (U n)
  have hA (n : ℕ) : ‖A n‖ ≤ 1 := by
    unfold A
    rw [extendStage_norm _ _ (hp n) (hP n)]
    exact hu n
  apply ((strong_pow A T hA ht k x).const_smul a).congr'
  apply Eventually.of_forall
  intro n
  change a • (A n ^ k) x = extendStage (J n) (P n) (a • U n ^ k) x
  rw [map_smul, extendStage_pow _ _ (hp n) _ _ hk]
  rfl

/-- Approximate a strong limit by a sequence of real monomials. The
uniform bound and the dense-subset convergence follow from separate
parts of the finite step. -/
theorem varying_monomials [CompleteSpace H]
    (V : ∀ n, K n →ₗᵢ[ℝ] K (n+1))
    (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hd : Dense (⋃ n, Set.range (J n)))
    (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
    (U B : ∀ n, K n →L[ℝ] K n) (T Q : H →L[ℝ] H)
    (hu : ∀ n, ‖U n‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (U n) x) atTop (𝓝 (T x)))
    (hq : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (B n) x) atTop (𝓝 (Q x)))
    (a : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ n, 0 < k n)
    (δ : ℕ → ℝ) (hδ : Summable δ) (hpos : ∀ n, 0 ≤ δ n)
    (hb : ∀ n, ‖a n • (U (n+1)) ^ k n‖ ≤ 4)
    (he : ∀ n x, ‖(a n • (U (n+1)) ^ k n) (V n x) - V n (B n x)‖ ≤ δ n * ‖x‖)
    (hn : ∀ n, ∀ m ≥ n+1,
      ‖a n • (U (m+1)) ^ k n‖ ≤ ‖a n • (U m) ^ k n‖ + δ m)
    (hi : ∀ n, ∀ m ≥ n+1, ∀ x,
      ‖(a n • (U (m+1)) ^ k n) (V m x) - V m ((a n • (U m) ^ k n) x)‖ ≤ δ m * ‖x‖) :
    ∀ x, Tendsto (fun n => a n • (T ^ k n) x) atTop (𝓝 (Q x)) := by
  let A := fun n => a n • T ^ k n
  let D := fun n => ∑' m, δ (m+(n+1))
  have bounds (n : ℕ) := stage_transfer_bounds V J P hJ hd hP hp
    (fun m => a n • (U m) ^ k n) (n+1) δ hδ hpos (hn n) (hi n) (A n)
    (fixed_monomial J P hP hp U T hu ht (a n) (k n) (hk n))
  have hA (n : ℕ) : ‖A n‖ ≤ 4 + ∑' m, δ m := by
    apply (bounds n).1.trans
    refine add_le_add (hb n) ?_
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hpos i)).trans_eq
      (hδ.sum_add_tsum_nat_add (n+1))
  have hlocal (n : ℕ) (y : K n) :
      ‖A n (J n y) - J n (B n y)‖ ≤ (D n + δ n) * ‖J n y‖ := by
    rw [← hJ n y, ← hJ n (B n y), add_mul, (J (n+1)).norm_map]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (J (n+1)
      ((a n • (U (n+1)) ^ k n) (V n y))) _).trans ?_
    refine add_le_add ((bounds n).2 (V n y)) ?_
    rw [← map_sub, (J (n+1)).norm_map, (V n).norm_map]
    exact he n y
  have hD : Tendsto D atTop (𝓝 0) :=
    (tendsto_sum_nat_add δ).comp (tendsto_add_atTop_nat 1)
  refine strong_of_dense hd A Q _ hA ?_
  intro x hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  have hdiff : Tendsto (fun n => A n x - extendStage (J n) (P n) (B n) x)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (D n + δ n) * ‖x‖)
    · filter_upwards [eventually_ge_atTop j] with n hn'
      obtain ⟨y,rfl⟩ := monotone_images V J hJ hn' hj
      rw [extendStage_at _ _ (hp n)]
      exact hlocal n y
    · simpa only [zero_add, zero_mul] using (hD.add hδ.tendsto_atTop_zero).mul_const ‖x‖
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hq x)

end Badea
