module

public import CrossUniform.Partner
public import CrossUniform.Parameters
public import CrossUniform.ShiftReduction

@[expose] public section

namespace CrossUniform

/-- Remaining shifted problem. It suffices to identify the smaller
family at equality and prove that the two sizes agree. -/
def ShiftedGoal : Prop :=
  ∀ n k t s r u : ℕ, 1 ≤ t → t < k → k ≤ n → 2*k < n+t → ¬(t = 1 ∧ n = 2*k) →
    Split n k t s r u →
    ∀ A B : Family n, admissible k t A B → Shifted A → Shifted B →
      A.Nonempty → B.Nonempty → A.card ≤ B.card →
      A.card * B.card ≤ C n k t ^ 2 ∧
      (A.card * B.card = C n k t ^ 2 → A.card = B.card ∧
        ∃ (j : ℕ) (S : Finset (Fin n)), optimal n k t j ∧ S.card = t+2*j ∧ A = model k t j S)

theorem from_shifted (main : ShiftedGoal) : TheoremOne := by
  apply reduce_shifted
  · intro n k t ht hk _ hn _ j S ho hs
    exact optimal_size ht hk.le hn ho hs
  intro n k t ht hk hkn hn hx A B h ha hb hA hB hle
  obtain ⟨s,r,u,split⟩ := split_exists ht hk.le hn hx
  obtain ⟨hu,he⟩ := main n k t s r u ht hk hkn hn hx split A B h ha hb hA hB hle
  refine ⟨hu,fun e => ?_⟩
  obtain ⟨heq,j,S,ho,hs,rfl⟩ := he e
  exact ⟨j,S,ho,hs,rfl,partner_forced ht ho.1 hk.le hn hs h heq.symm⟩

end CrossUniform
