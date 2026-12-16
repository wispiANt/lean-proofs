module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section
/- A family of b-sets cross-intersects the surviving a-sets.
Every a-subset of a complement is therefore among the missing sets M. -/
namespace Weighted
open Finset

theorem few_of_missing_shadow {n a b t : ℕ} {U : Finset (Fin n)}
    {F M : Finset (Finset (Fin n))}
    (inside : ∀ X ∈ F, X ⊆ U) (uniform : ∀ X ∈ F, X.card = b)
    (ha : a ≤ U.card - b) (ht : U.card - b ≤ t) (hn : t ≤ U.card)
    (missing : ∀ X ∈ F, ∀ Y : Finset (Fin n), Y ⊆ U → Y.card = a →
      Disjoint X Y → Y ∈ M)
    (small : M.card < t.choose a) : F.card < t.choose (U.card - b) := by
  let C := F.image (fun X => U \ X)
  have size : Set.Sized (U.card - b) (C : Set (Finset (Fin n))) := by
    intro Z hZ
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hZ
    rw [card_sdiff_of_subset (inside X hX), uniform X hX]
  have eq : C.card = F.card := by
    unfold C
    apply card_image_of_injOn
    intro A hA B hB e
    simpa only [Finset.sdiff_sdiff_eq_self (inside A hA), Finset.sdiff_sdiff_eq_self (inside B hB)]
      using congrArg (fun X => U \ X) e
  by_contra! big
  rw [← eq] at big
  have ub : U.card ≤ n := by simpa using card_le_univ U
  have kk := kruskal_katona_lovasz_form (i := U.card - b - a)
    (Nat.sub_le _ _) ht (hn.trans ub) size big
  rw [Nat.sub_sub_self ha] at kk
  apply (not_le.mpr small) (kk.trans (card_le_card ?_))
  intro Y hY
  obtain ⟨Z,hZ,sub,card⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hY
  have hz : Z.card = U.card - b := size hZ
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hZ
  apply missing X hX Y (fun y hy => (mem_sdiff.mp (sub hy)).1) (by omega)
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub hy)).2 hx

end Weighted
