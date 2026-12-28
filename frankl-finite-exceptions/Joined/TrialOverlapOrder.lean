module

public import Joined.TrialJointOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Insertion of the common point gives the uniform one-overlap law. -/
private theorem forget_mark {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (𝔼 x ∈ X, 𝔼 Y ∈ powersetCard k (univ \ X), f (insert x Y)) =
      𝔼 Y ∈ (powersetCard (k+1) (univ : Finset α)).filter
        (fun Y => (X ∩ Y).card = 1), f Y := by
  let S := powersetCard k (univ \ X)
  have hout {Y : Finset α} (hy : Y ∈ S) {x : α} (hx : x ∈ X) : x ∉ Y :=
    fun hm => (mem_sdiff.mp ((mem_powersetCard.mp hy).1 hm)).2 hx
  have hmeet {Y : Finset α} (hy : Y ∈ S) {x : α} (hx : x ∈ X) :
      X ∩ insert x Y = {x} := by
    ext t
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ht => ht.2.resolve_right (hout hy ht.1), fun e => ⟨e ▸ hx, Or.inl e⟩⟩
  rw [← expect_product']
  refine expect_bij (fun w _ => insert w.1 w.2) ?_ (fun _ _ => rfl) ?_ ?_
  · rintro ⟨x,Y⟩ hw
    obtain ⟨hx, hy⟩ := mem_product.mp hw
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem (hout hy hx), (mem_powersetCard.mp hy).2]
    · rw [hmeet hy hx, card_singleton]
  · rintro ⟨x,Y⟩ hw ⟨z,W⟩ hv he
    obtain ⟨hx, hy⟩ := mem_product.mp hw
    obtain ⟨hz, hw'⟩ := mem_product.mp hv
    change insert x Y = insert z W at he
    have hsing := (hmeet hy hx).symm.trans
      ((congrArg (fun Z => X ∩ Z) he).trans (hmeet hw' hz))
    have heq : x = z := singleton_inj.mp hsing
    subst z
    have he' := congrArg (fun Z : Finset α => Z.erase x) he
    simp only [erase_insert (hout hy hx), erase_insert (hout hw' hx)] at he'
    exact Prod.ext rfl he'
  · intro Y hY
    obtain ⟨hy, ho⟩ := mem_filter.mp hY
    obtain ⟨x, hx⟩ := card_eq_one.mp ho
    have hxy := mem_inter.mp (show x ∈ X ∩ Y by rw [hx]; simp)
    refine ⟨(x,Y.erase x), mem_product.mpr ⟨hxy.1, mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
      insert_erase hxy.2⟩
    · intro t ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      exact mem_sdiff.mpr ⟨mem_univ _, fun hm =>
        hne (mem_singleton.mp (hx ▸ mem_inter.mpr ⟨hm, ht⟩))⟩
    · rw [card_erase_of_mem hxy.2, (mem_powersetCard.mp hy).2, Nat.add_sub_cancel]

theorem trial_overlap_order {α : Type*} [Fintype α] [DecidableEq α]
    (A C : Finset α) (h : Disjoint A C) (p : α) (hp : p ∈ A)
    (f : Finset α → Finset α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) ((insert p C).map π.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α),
        𝔼 Y ∈ (powersetCard (C.card+1) (univ : Finset α)).filter
          (fun Y => (X ∩ Y).card = 1), f X Y := by
  rw [trial_marked_order A C h p hp (fun X Y _ => f X Y)]
  exact expect_congr rfl fun X _ => forget_mark X C.card (f X)

end Window.Pairs
