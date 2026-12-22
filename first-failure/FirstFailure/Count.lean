/- Counting proof adapted from our uniform counterexamples. -/
module
public import FirstFailure.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace FirstFailure
open Finset
variable {n k r t s d : ℕ}

theorem card_block (hd : d ≤ n) : (block n d).card = d := by
  rw [← card_range d]
  apply card_bij (fun x _ => x.val)
  · simp [block]
  · exact fun _ _ _ _ h => Fin.ext h
  · intro b hb
    have h := mem_range.mp hb
    exact ⟨⟨b, h.trans_le hd⟩, by simpa [block], rfl⟩

theorem mem_B {A : Finset (Fin n)} :
    A ∈ B n k r t s ↔ A.card = k ∧ (block n (t+r*s) \ A).card ≤ s := by
  simp [B]

theorem uniform_B : Uniform k (B n k r t s) :=
  fun _ h => (mem_B.mp h).1

theorem wise_B (hd : t+r*s ≤ n) : Wise r t (B n k r t s) := by
  intro A ha
  let D := block n (t+r*s)
  let U := univ.biUnion fun j => D \ A j
  have hu : U.card ≤ r*s := by
    simpa using card_biUnion_le_card_mul univ (fun j => D \ A j) s
      (fun j _ => (mem_B.mp (ha j)).2)
  have sub : D \ U ⊆ common A := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    by_contra h
    exact hn (mem_biUnion.mpr ⟨j, mem_univ _, mem_sdiff.mpr ⟨hx,h⟩⟩)
  have hD : D.card = t+r*s := card_block hd
  have h := card_le_card (subset_union_left (s₁ := D) (s₂ := U))
  have e := card_sdiff_add_card D U
  exact le_trans (by omega : t ≤ (D \ U).card) (card_le_card sub)

/-- Reassemble a complement split across the two blocks. -/
theorem recover (D A : Finset (Fin n)) :
    (D \ A) ∪ ((univ \ D) \ A) = univ \ A := by
  ext x
  simp only [mem_union, mem_sdiff, mem_univ]
  tauto

theorem split_back {D X Y : Finset (Fin n)} (hx : X ⊆ D) (hy : Y ⊆ univ \ D) :
    (D \ (univ \ (X ∪ Y)), (univ \ D) \ (univ \ (X ∪ Y))) = (X,Y) := by
  apply Prod.ext <;> ext a <;> simp only [mem_sdiff, mem_univ, mem_union] <;> grind

theorem fiber_count (hk : k ≤ n) {i : ℕ} (hi : i ≤ s) (his : s ≤ n-k) :
    let D := block n (t+r*s)
    ((B n k r t s).filter fun A => (D \ A).card = i).card =
      D.card.choose i * (n-D.card).choose (n-k-i) := by
  intro D
  let E := univ \ D
  have he : E.card = n-D.card := by simp [E, card_sdiff_of_subset]
  rw [← he, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun A _ => (D \ A, E \ A)) (fun p _ => univ \ (p.1 ∪ p.2)) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hm, hc⟩ := mem_filter.mp hA
    have h := (mem_B.mp hm).1
    have dis : Disjoint (D \ A) (E \ A) := by
      simp only [disjoint_left, E, mem_sdiff]
      grind
    have total := congrArg card (recover D A)
    rw [card_union_of_disjoint dis, card_sdiff_of_subset (subset_univ A),
      card_univ, Fintype.card_fin, h] at total
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, hc⟩,
      mem_powersetCard.mpr ⟨sdiff_subset, by change (E \ A).card = n-k-i; omega⟩⟩
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx, cx⟩ := mem_powersetCard.mp hx
    obtain ⟨hy, cy⟩ := mem_powersetCard.mp hy
    have dis : Disjoint X Y := Disjoint.mono hx hy disjoint_sdiff_self_right
    have back : D \ (univ \ (X ∪ Y)) = X := congrArg Prod.fst (split_back hx hy)
    refine mem_filter.mpr ⟨mem_B.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_union_of_disjoint dis, cx, cy]
      omega
    · change (D \ (univ \ (X ∪ Y))).card ≤ s
      rwa [back, cx]
    · change (D \ (univ \ (X ∪ Y))).card = i
      rw [back, cx]
  · intro A _
    dsimp [E]
    rw [recover]
    ext
    simp
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact split_back (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hy).1

theorem count_B (hk : k ≤ n) (hd : t+r*s ≤ n) (hs : s ≤ n-k) :
    (B n k r t s).card =
      ∑ i ∈ range (s+1), (t+r*s).choose i * (n-(t+r*s)).choose (n-k-i) := by
  rw [card_eq_sum_card_fiberwise (f := fun A => (block n (t+r*s) \ A).card)
    (t := range (s+1)) (fun A ha => mem_range.mpr (Nat.lt_succ_of_le (mem_B.mp ha).2))]
  apply sum_congr rfl
  intro i hi
  simpa only [card_block hd] using
    fiber_count (r := r) (t := t) hk (Nat.le_of_lt_succ (mem_range.mp hi)) hs

end FirstFailure
