module

public import Joined.WindowMerge.PairSampleUniform
public import Joined.WindowMerge.PoolNormalization
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

private def pairPrefixEmbedding (m : ℕ) (hm : m ≤ K) :
    Fin m × Bool ↪ PoolPositions K I O where
  toFun x := if x.2 then leftPosition (Fin.castLE hm x.1) else rightPosition (Fin.castLE hm x.1)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp [leftPosition, rightPosition] at h ⊢
    all_goals exact h

/-- The MGF for a sequential pair sample is the actual reference MGF of
the squared gaps on the first marked slots. -/
theorem reference_squared_gap_exp_eq {M : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (θ : ℝ) (m : ℕ) (hm : m ≤ K) (hM : 2*m ≤ M) :
    referenceMean (fun p : PoolPositions K I O ≃ Fin M =>
      Real.exp (θ*∑ j ∈ Finset.range m, (poolSlot v j p)^2)) =
      pairSampleExp (fun i j => (v i-v j)^2) θ m Finset.univ := by
  let H (t : Fin m × Bool ↪ Fin M) := Real.exp (θ*∑ j : Fin m, (v (t (j,true))-v (t (j,false)))^2)
  have h := reference_embedding_mean (pairPrefixEmbedding m hm (I := I) (O := O)) H
  have he (p : PoolPositions K I O ≃ Fin M) :
      H ((pairPrefixEmbedding m hm).trans p.toEmbedding) =
        Real.exp (θ*∑ j ∈ Finset.range m, (poolSlot v j p)^2) := by
    unfold H
    congr 2
    rw [← Fin.sum_univ_eq_sum_range (fun j => (poolSlot v j p)^2)]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val < K := j.isLt.trans_le hm
    simp [pairPrefixEmbedding, leftPosition, rightPosition, poolSlot, hj, Fin.castLE]
  simp_rw [he] at h
  rw [h]
  let e : {i : Fin M // i ∈ (Finset.univ : Finset (Fin M))} ≃ Fin M :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  have hs := Fintype.sum_equiv ((Equiv.refl (Fin m × Bool)).embeddingCongr e)
    (fun t => H (t.trans e.toEmbedding)) H (fun _ => rfl)
  change (∑ t : Fin m × Bool ↪ {i : Fin M // i ∈ (Finset.univ : Finset (Fin M))},
    Real.exp (θ*∑ j : Fin m, (v (t (j,true)).val-v (t (j,false)).val)^2)) = _ at hs
  rw [← hs, pair_sample_exp_uniform (fun i j : Fin M => (v i-v j)^2) θ m Finset.univ (by simpa using hM)]
  rw [Fintype.card_embedding_eq, Fintype.card_prod]
  simp only [Fintype.card_fin, Fintype.card_bool, Finset.card_univ]
  rw [mul_comm m 2]
  have hd : (M.descFactorial (2*m) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hM).ne'
  field_simp

end
end WindowMerge
