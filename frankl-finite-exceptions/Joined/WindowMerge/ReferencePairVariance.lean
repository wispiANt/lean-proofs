module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.OrderedPairAverages

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)]

private def left (j : Fin K) : PoolPositions K I O := Sum.inl (Sum.inl j)
private def right (j : Fin K) : PoolPositions K I O := Sum.inr (Sum.inl j)

private def pairEmbedding (j : Fin K) : Fin 2 ↪ PoolPositions K I O :=
  ⟨![right j, left j], by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp [left, right] at h ⊢⟩

private def disjointEmbedding (i j : Fin K) (hij : i ≠ j) :
    Fin 4 ↪ PoolPositions K I O :=
  ⟨![right j, left j, right i, left i], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [left, right, hij, Ne.symm hij] at h ⊢⟩

/-- The second moment of a sum of centered symmetric pair scores sampled
without replacement is bounded by twice the sum of the individual second
moments. -/
theorem reference_pair_sum_variance (S : Finset (Fin K))
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) (hN : 4 ≤ Fintype.card α) :
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      (∑ i ∈ S, f (p (Sum.inl (Sum.inl i))) (p (Sum.inr (Sum.inl i))))^2) ≤
      2*S.card*((∑ i, ∑ j, (f i j)^2) /
        (Fintype.card α*((Fintype.card α : ℝ)-1))) := by
  let N : ℝ := Fintype.card α
  let A : ℝ := (∑ i, ∑ j, (f i j)^2)/(N*(N-1))
  let B : ℝ := 2*A/((N-2)*(N-3))
  let pair (i : Fin K) (p : PoolPositions K I O ≃ α) := f (p (left i)) (p (right i))
  change referenceMean (fun p => (∑ i ∈ S, pair i p)^2) ≤ 2*S.card*A
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hcard : 2*S.card ≤ Fintype.card α := by
    have h := Fintype.card_congr
      (Classical.choice inferInstance : PoolPositions K I O ≃ α)
    have hS := Finset.card_le_univ S
    simp [PoolPositions, Fintype.card_sum] at h hS
    omega
  have hnS : (2 : ℝ)*S.card ≤ N := by dsimp [N]; exact_mod_cast hcard
  have hA : 0 ≤ A :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (mul_nonneg (by linarith) (by linarith))
  have hbdd : (S.card-1)*B ≤ A := by
    dsimp [B]
    have hden : 0 < (N-2)*(N-3) := mul_pos (by linarith) (by linarith)
    calc
      _ = ((S.card-1)*2)*A/((N-2)*(N-3)) := by ring
      _ ≤ ((N-2)*(N-3))*A/((N-2)*(N-3)) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA) hden.le
        exact (show (S.card-1)*2 ≤ N-2 by linarith).trans
          (le_mul_of_one_le_right (by linarith) (by linarith))
      _ = A := (div_eq_iff hden.ne').2 (by ring)
  have hsingle (i : Fin K) : referenceMean (fun p => (pair i p)^2) = A := by
    have hp := reference_embedding_mean (pairEmbedding i (I := I) (O := O))
      (fun e : Fin 2 ↪ α => (f (e 1) (e 0))^2)
    change referenceMean (fun p => (pair i p)^2) = _ at hp
    rw [sum_embedding_fin_two (fun a b => (f a b)^2)] at hp
    have hsq : (∑ i, ∑ j ∈ Finset.univ.erase i, (f i j)^2) = ∑ i, ∑ j, (f i j)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_erase_add Finset.univ (fun j => (f i j)^2) (Finset.mem_univ i)]
      simp [hdiag]
    rw [hsq, Fintype.card_embedding_eq, Fintype.card_fin] at hp
    simp only [Nat.descFactorial_succ, Nat.sub_zero, Nat.descFactorial_zero, mul_one,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one] at hp
    simpa only [A, N, mul_comm] using hp
  have hcross (i j : Fin K) (hij : i ≠ j) :
      referenceMean (fun p => pair i p * pair j p) ≤ B := by
    have h := reference_disjoint_pair_covariance (disjointEmbedding i j hij (I := I) (O := O))
      f hsym hdiag hcenter hN
    change referenceMean (fun p => pair i p * pair j p) ≤
      2*referenceMean (fun p => (pair i p)^2)/((N-2)*(N-3)) at h
    simpa only [hsingle, B] using h
  have hsquare : (fun p => (∑ i ∈ S, pair i p)^2) =
      ∑ i ∈ S, ∑ j ∈ S, fun p => pair i p * pair j p := by
    funext p
    simp only [pow_two, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsquare]
  simp only [map_sum]
  calc
    _ ≤ ∑ _ ∈ S, (A + (S.card-1)*B) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_erase_add S (fun j => referenceMean (fun p => pair i p*pair j p)) hi]
      have he : referenceMean (fun p => pair i p*pair i p) = A := by
        simpa only [pow_two] using hsingle i
      rw [he, add_comm A]
      apply add_le_add_left
      calc
        _ ≤ ∑ _ ∈ S.erase i, B := Finset.sum_le_sum fun j hj =>
          hcross i j (Finset.mem_erase.mp hj).1.symm
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
            Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    _ ≤ ∑ _ ∈ S, (A+A) := Finset.sum_le_sum fun _ _ => add_le_add_right hbdd _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end
end WindowMerge
