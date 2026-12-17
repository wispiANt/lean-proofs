module

public import Badea.CompletionExtra
public import Badea.Transfer

@[expose] public section

/-! Summable transfer between real stages, including a tail starting at any
chosen index. This permits a new test to enter the budget at its birth stage. -/

open Filter Topology

namespace Badea
variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℝ (K n)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contractive repetition plus a summable local error gives a uniform
bound from the initial stage of the estimate onwards. -/
theorem stage_tail_bound (U : ∀ n, K n →L[ℝ] K n) (k : ℕ) (δ : ℕ → ℝ)
    (hδ : Summable δ) (hpos : ∀ n, 0 ≤ δ n)
    (hu : ∀ n ≥ k, ‖U (n+1)‖ ≤ ‖U n‖ + δ n) (m : ℕ) :
    ‖U (m+k)‖ ≤ ‖U k‖ + ∑' n, δ (n+k) := by
  have h (j : ℕ) : ‖U (j+k)‖ ≤ ‖U k‖ + ∑ i ∈ Finset.range j, δ (i+k) := by
    induction j with
    | zero => rw [zero_add]; simp
    | succ j ih =>
      rw [Nat.succ_add, Finset.sum_range_succ, ← add_assoc]
      exact (hu _ (Nat.le_add_left k j)).trans (add_le_add ih le_rfl)
  exact (h m).trans (add_le_add le_rfl
    (((summable_nat_add_iff k).mpr hδ).sum_le_tsum _ fun i _ => hpos (i+k)))

/-- A single test with summable intertwining errors has a strong limit on
the completion. Both norm and pointwise errors use the same tail budget. -/
theorem stage_transfer
    (V : ∀ n, K n →ₗᵢ[ℝ] K (n+1))
    (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hd : Dense (⋃ n, Set.range (J n)))
    (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
    (U : ∀ n, K n →L[ℝ] K n) (k : ℕ) (δ : ℕ → ℝ)
    (hδ : Summable δ) (hpos : ∀ n, 0 ≤ δ n)
    (hu : ∀ n ≥ k, ‖U (n+1)‖ ≤ ‖U n‖ + δ n)
    (hi : ∀ n ≥ k, ∀ x, ‖U (n+1) (V n x) - V n (U n x)‖ ≤ δ n * ‖x‖) :
    ∃ Q : H →L[ℝ] H,
      (∀ x, Tendsto (fun n => extendStage (J n) (P n) (U n) x) atTop (𝓝 (Q x))) ∧
      ‖Q‖ ≤ ‖U k‖ + ∑' n, δ (n+k) ∧
      ∀ x, ‖Q (J k x) - J k (U k x)‖ ≤ (∑' n, δ (n+k)) * ‖x‖ := by
  let A := fun n => extendStage (J n) (P n) (U n)
  let S := fun n => Set.range (J (n+k))
  let b := ‖U k‖ + ∑' n, δ (n+k)
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (tsum_nonneg fun n => hpos (n+k))
  have ha (n : ℕ) : ‖A (n+k)‖ ≤ b := by
    unfold A
    rw [extendStage_norm _ _ (hp _) (hP _)]
    exact stage_tail_bound U k δ hδ hpos hu n
  have hm := monotone_images V J hJ
  have hs : Monotone S := fun _ _ h => hm (Nat.add_le_add_right h k)
  have hd' : Dense (⋃ n, S n) := by
    apply hd.mono
    intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n,hm (Nat.le_add_right n k) hn⟩
  have hs' (n : ℕ) (hn : k ≤ n) (x : K n) :
      dist (A n (J n x)) (A (n+1) (J n x)) ≤ δ n * ‖J n x‖ := by
    unfold A
    rw [extendStage_at _ _ (hp n), ← hJ n x, extendStage_at _ _ (hp (n+1)),
      ← hJ n (U n x), dist_comm, (J (n+1)).isometry.dist_eq, dist_eq_norm,
      (J (n+1)).norm_map, (V n).norm_map]
    exact hi n hn x
  have hstep : ∀ n, ∀ x ∈ S n, dist (A (n+k) x) (A (n+1+k) x) ≤ δ (n+k) * ‖x‖ := by
    rintro n _ ⟨x,rfl⟩
    rw [Nat.succ_add]
    exact hs' _ (Nat.le_add_left k n) x
  obtain ⟨Q,_,ht,herr⟩ := transfer_limit S hs hd' (fun n => A (n+k))
    (b + 1) (by positivity) (fun n => (ha n).trans (by linarith))
    (fun n => δ (n+k)) ((summable_nat_add_iff k).mpr hδ) hstep
  refine ⟨Q, fun x => (tendsto_add_atTop_iff_nat k).mp (ht x), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    exact le_of_tendsto' (ht x).norm fun n => (A (n+k)).le_of_opNorm_le (ha n) x
  · intro x
    have hx : J k x ∈ S 0 := by unfold S; rw [zero_add]; exact ⟨x,rfl⟩
    have hx' := herr 0 (J k x) hx
    unfold A at hx'
    rw [zero_add, extendStage_at _ _ (hp k), dist_comm, dist_eq_norm, (J k).norm_map] at hx'
    simpa only [add_zero] using hx'

/-- When the strong limit is already known, locally certified budgets
can be used to recover sharper estimates. -/
theorem stage_transfer_bounds
    (V : ∀ n, K n →ₗᵢ[ℝ] K (n+1))
    (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hd : Dense (⋃ n, Set.range (J n)))
    (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
    (U : ∀ n, K n →L[ℝ] K n) (k : ℕ) (δ : ℕ → ℝ)
    (hδ : Summable δ) (hpos : ∀ n, 0 ≤ δ n)
    (hu : ∀ n ≥ k, ‖U (n+1)‖ ≤ ‖U n‖ + δ n)
    (hi : ∀ n ≥ k, ∀ x, ‖U (n+1) (V n x) - V n (U n x)‖ ≤ δ n * ‖x‖)
    (Q : H →L[ℝ] H)
    (hq : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (U n) x) atTop (𝓝 (Q x))) :
    ‖Q‖ ≤ ‖U k‖ + ∑' n, δ (n+k) ∧
      ∀ x, ‖Q (J k x) - J k (U k x)‖ ≤ (∑' n, δ (n+k)) * ‖x‖ := by
  obtain ⟨B,ht,hb,he⟩ := stage_transfer V J P hJ hd hP hp U k δ hδ hpos hu hi
  have : B = Q := by ext x; exact tendsto_nhds_unique (ht x) (hq x)
  rw [← this]
  exact ⟨hb,he⟩

end Badea
