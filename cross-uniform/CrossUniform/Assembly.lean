module

public import CrossUniform.Equality

@[expose] public section

namespace CrossUniform
open Finset Orders

/-- The remaining numerical lemma only concerns integer parameters,
the cumulative hypergeometric counts and the rational tilt. -/
def CostGoal : Prop :=
  ∀ t u s r : ℕ, 1 ≤ t → 1 ≤ u → (t = 1 → s = 0) → (u = 1 → r = 0) →
    1 < rate t u s r →
    let H := cumulative (t+2*s) (u+2*r) s r
    LocalCost H (rate t u s r) (H 0)

theorem from_cost (localEstimate : CostGoal) : TheoremOne := by
  apply from_shifted
  intro n k t s r u ht htk hkn hpar hx sp A B hc ha hb hA hB hle
  let M := t+2*s
  let N := u+2*r
  let R := rate t u s r
  obtain ⟨P,Q,fr⟩ := frame_exists (M := M) (N := N) (by omega : 0 < n)
    (by unfold M N; have := sp.total;omega)
  obtain ⟨bl,br,_⟩ := sp.blocks ht hx fr rfl rfl
  obtain ⟨I,hi⟩ := (fr.tests ha hA).last s r
  have h1 := fr.first_sum ha hc.1 rfl sp.rank hi
  have h2 := fr.second_sum ha hA hc rfl rfl sp.rank ht sp.pos bl br hi
  have h0 := fr.model_sum rfl sp.rank
  rw [optimal_size ht htk.le hpar (sp.opt ht) (ground_card fr.left)] at h0
  have cost := localEstimate t u s r ht sp.pos (fun e => bl.single (by omega))
    (fun e => br.single (by omega)) bl.rate
  dsimp only at cost
  rw [h0] at cost
  have result := cost_average cost (lt_trans zero_lt_one bl.rate)
    (by exact_mod_cast C_pos htk.le hkn) (by exact_mod_cast card_pos.mpr hA)
    (by exact_mod_cast hle : (A.card:ℚ) ≤ B.card) h1 h2.1
  refine ⟨by exact_mod_cast result.1,fun he => ?_⟩
  obtain ⟨ea,eb,eq,et⟩ := result.2 (by exact_mod_cast he)
  have eA : A.card = C n k t := by exact_mod_cast ea
  exact ⟨by exact_mod_cast (ea.trans eb.symm),
    fr.recover ha hc.1 rfl rfl sp ht htk.le hpar hx eA hi et (h2.2 eq)⟩

end CrossUniform
