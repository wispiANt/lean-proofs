module

public import KneserGrundy.Blocks
public import KneserGrundy.Order
public import KneserGrundy.Path

public section

namespace KneserGrundy

open Finset

private theorem reflected_left {N : ℕ} {R : Finset (Finset (Fin N))}
    (hR : ∀ a ∈ R, ∀ i j : Fin N, i < j → j ∉ a → i ∈ a → insert j (a.erase i) ∈ R) :
    ∀ a ∈ R.image revSet, ∀ i j : Fin N, i < j → i ∉ a → j ∈ a →
      insert i (a.erase j) ∈ R.image revSet := by
  intro a ha i j hij hi hj
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
  have hmove := hR s hs j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    (fun h => hi (rev_mem.mpr h)) (rev_mem.mp hj)
  refine mem_image.mpr ⟨_, hmove, ?_⟩
  unfold revSet
  rw [map_insert, map_erase]
  change insert i.rev.rev ((s.map Fin.revPerm.toEmbedding).erase j.rev.rev) = _
  rw [Fin.rev_rev, Fin.rev_rev]

/-- Opposite shifts and lex replacement give the two-family lower bound.
Only the left family must lie in the prefix of length t. -/
theorem lex_common {n r t : ℕ} (hn : 3*r ≤ n) (ht : t ≤ n-1)
    {L R : Finset (Finset (Fin (n-1)))} (hL : ∀ s ∈ L, #s = r)
    (hR : ∀ s ∈ R, #s = r) (hs : ∀ s ∈ L, ∀ i ∈ s, i.val < t) :
    Finite.common n r t #L #R ≤ #(common (n-r) L R) := by
  obtain ⟨A, B, ha, hb, hA, hB, hsA, hleft, hright, hcommon⟩ :=
    exists_opposite_shifts (n-r) hL hR hs
  have hrev : ∀ s ∈ B.image revSet, #s = r := by
    intro s h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact (rev_card a).trans (hB a ha)
  obtain ⟨I, hI, hi⟩ := lex_replacement ht hA hsA hleft
  obtain ⟨J, hJ, hj⟩ := lex_replacement le_rfl hrev (fun _ _ i _ => i.isLt)
    (reflected_left hright)
  rw [ha] at hi
  rw [card_image_of_injective _ revSet_injective, hb] at hj
  calc
    _ ≤ score (n-1) (n-3*r) I J := common_le_score hn hi hj
    _ ≤ score (n-1) (n-3*r) A J := score_le J hI
    _ = score (n-1) (n-3*r) J A := score_symm _ _
    _ ≤ score (n-1) (n-3*r) (B.image revSet) A := score_le A hJ
    _ = score (n-1) (n-3*r) A (B.image revSet) := score_symm _ _
    _ ≤ #(common (r + (n-3*r) + r) A B) := score_le_common hA hB
    _ = #(common (n-r) A B) := by rw [show r + (n-3*r) + r = n-r by omega]
    _ ≤ _ := hcommon

/-- The unrestricted bound used by the cut argument. -/
theorem lex_bound {n r : ℕ} (hn : 3*r ≤ n) : Pairs.LexBound n r := by
  intro L R hL hR
  exact lex_common hn le_rfl hL hR (fun _ _ i _ => i.isLt)

end KneserGrundy
