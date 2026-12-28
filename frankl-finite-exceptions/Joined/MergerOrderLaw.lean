module

public import Joined.GroupMergerLaws
public import Joined.MergerPoolSampling

@[expose] public section

open Finset Window
open scoped Pointwise BigOperators

namespace WindowRanks

private theorem orderedSegment_card {m n : ℕ} (e : Fin m ↪ Fin n)
    (o : Equiv.Perm (Fin m)) (s k : ℕ) (h : s+k ≤ m) :
    (orderedSegment e o s k).card = k := by
  let emb : Fin k ↪ Fin m := ⟨fun j => ⟨s+j.val, by omega⟩, fun i j hij => by
    have := congrArg Fin.val hij
    exact Fin.ext (by simpa using this)⟩
  have hSlots : (univ.filter (fun x : Fin m => s ≤ x.val ∧ x.val < s+k)) = univ.map emb := by
    ext x
    constructor
    · intro hx
      have hX := (mem_filter.mp hx).2
      apply mem_map.mpr
      refine ⟨⟨x.val-s,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change s+(x.val-s) = x.val
      omega
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change s ≤ s+j.val ∧ s+j.val < s+k
      omega
  rw [orderedSegment,hSlots,card_map,card_map,card_univ,Fintype.card_fin]

private theorem orderedSegment_position_action {m : ℕ} (o : Equiv.Perm (Fin m)) (s k : ℕ) :
    orderedSegment (Function.Embedding.refl _) o s k = o •
      orderedSegment (Function.Embedding.refl _) (Equiv.refl _) s k := by
  rw [orderedSegment, orderedSegment, Function.Embedding.trans_refl,
    Function.Embedding.trans_refl, Equiv.refl_toEmbedding, map_refl, ← image_smul, map_eq_image]
  rfl

/-- The fixed first block and its following block, with a nonnegative
gap, give a uniform disjoint pair. -/
theorem ordered_disjoint_blocks_law {m a b start : ℕ} (h₀ : a ≤ start) (hm : start+b ≤ m)
    (f : Row m × Row m → ℝ) :
    (𝔼 o : Equiv.Perm (Fin m),
      f (orderedSegment (Function.Embedding.refl _) o 0 a,
        orderedSegment (Function.Embedding.refl _) o start b)) =
      𝔼 Y ∈ (slice m a ×ˢ slice m b).filter (fun Y => (Y.1 ∩ Y.2).card = 0), f Y := by
  let A := orderedSegment (Function.Embedding.refl (Fin m)) (Equiv.refl _) 0 a
  let B := orderedSegment (Function.Embedding.refl (Fin m)) (Equiv.refl _) start b
  have hA : A ∈ slice m a :=
    mem_powersetCard.mpr ⟨subset_univ _,orderedSegment_card _ _ 0 a (by omega)⟩
  have hB : B ∈ slice m b :=
    mem_powersetCard.mpr ⟨subset_univ _,orderedSegment_card _ _ start b hm⟩
  have hAB : (A ∩ B).card = 0 := by
    apply card_eq_zero.mpr
    ext x
    simp only [A,B,orderedSegment,Function.Embedding.trans_refl,Equiv.refl_toEmbedding,
      map_refl,mem_inter,mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
    omega
  trans 𝔼 o : Equiv.Perm (Fin m), f (o • A,o • B)
  · exact expect_congr rfl fun o _ => by rw [orderedSegment_position_action o 0 a,
      orderedSegment_position_action o start b]
  · exact WindowTree.uniform_permuted_occupancy_pair hA hB hAB f

/-- Reading the second block from one position earlier gives the
actual one-overlap law when the first block is nonempty. -/
theorem ordered_one_overlap_blocks_law {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : (a-1)+b ≤ m) (f : Row m × Row m → ℝ) :
    (𝔼 o : Equiv.Perm (Fin m),
      f (orderedSegment (Function.Embedding.refl _) o 0 a,
        orderedSegment (Function.Embedding.refl _) o (a-1) b)) =
      𝔼 Y ∈ (slice m a ×ˢ slice m b).filter (fun Y => (Y.1 ∩ Y.2).card = 1), f Y := by
  let A := orderedSegment (Function.Embedding.refl (Fin m)) (Equiv.refl _) 0 a
  let B := orderedSegment (Function.Embedding.refl (Fin m)) (Equiv.refl _) (a-1) b
  have hA : A ∈ slice m a :=
    mem_powersetCard.mpr ⟨subset_univ _,orderedSegment_card _ _ 0 a (by omega)⟩
  have hB : B ∈ slice m b :=
    mem_powersetCard.mpr ⟨subset_univ _,orderedSegment_card _ _ (a-1) b hm⟩
  have hAB : A ∩ B = {⟨a-1,by omega⟩} := by
    ext x
    simp only [A,B,orderedSegment,Function.Embedding.trans_refl,Equiv.refl_toEmbedding,
      map_refl,mem_inter,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
    omega
  trans 𝔼 o : Equiv.Perm (Fin m), f (o • A,o • B)
  · exact expect_congr rfl fun o _ => by rw [orderedSegment_position_action o 0 a,
      orderedSegment_position_action o (a-1) b]
  · exact WindowTree.uniform_permuted_occupancy_pair hA hB (by rw [hAB,card_singleton]) f

set_option maxHeartbeats 800000 in
/-- With the ordinary start both coordinate pairs are disjoint. -/
theorem ordered_exact_start_product_law {m N a b c d : ℕ}
    (hm : a+c ≤ m) (hN : b+d ≤ N)
    (f : (Row m × Row m) → (Row N × Row N) → ℝ) :
    (𝔼 o : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      f (orderedSegment (Function.Embedding.refl _) o.1 0 a,
        orderedSegment (Function.Embedding.refl _) o.1 a c)
        (orderedSegment (Function.Embedding.refl _) o.2 0 b,
          orderedSegment (Function.Embedding.refl _) o.2 b d)) =
      𝔼 P ∈ (slice m a ×ˢ slice m c).filter (fun P => (P.1 ∩ P.2).card = 0),
        𝔼 Q ∈ (slice N b ×ˢ slice N d).filter (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q := by
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 i : Equiv.Perm (Fin m), 𝔼 Q ∈ (slice N b ×ˢ slice N d).filter
        (fun Q => (Q.1 ∩ Q.2).card = 0),
        f (orderedSegment (Function.Embedding.refl _) i 0 a,
          orderedSegment (Function.Embedding.refl _) i a c) Q :=
      expect_congr rfl fun i _ => @ordered_disjoint_blocks_law N b d b le_rfl hN
        (f (orderedSegment (Function.Embedding.refl _) i 0 a,
          orderedSegment (Function.Embedding.refl _) i a c))
    _ = _ := by
      let F (P : Row m × Row m) := 𝔼 Q ∈ (slice N b ×ˢ slice N d).filter
        (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q
      exact @ordered_disjoint_blocks_law m a c a le_rfl hm F

set_option maxHeartbeats 800000 in
/-- The earlier-start pair uses a one-label overlap inside and a
one-position gap outside. The two relabelings are independent. -/
theorem ordered_earlier_start_product_law {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : (a-1)+c ≤ m) (hN : b+1+d ≤ N)
    (f : (Row m × Row m) → (Row N × Row N) → ℝ) :
    (𝔼 o : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      f (orderedSegment (Function.Embedding.refl _) o.1 0 a,
        orderedSegment (Function.Embedding.refl _) o.1 (a-1) c)
        (orderedSegment (Function.Embedding.refl _) o.2 0 b,
          orderedSegment (Function.Embedding.refl _) o.2 (b+1) d)) =
      𝔼 P ∈ (slice m a ×ˢ slice m c).filter (fun P => (P.1 ∩ P.2).card = 1),
        𝔼 Q ∈ (slice N b ×ˢ slice N d).filter (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q := by
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 i : Equiv.Perm (Fin m), 𝔼 Q ∈ (slice N b ×ˢ slice N d).filter
        (fun Q => (Q.1 ∩ Q.2).card = 0),
        f (orderedSegment (Function.Embedding.refl _) i 0 a,
          orderedSegment (Function.Embedding.refl _) i (a-1) c) Q :=
      expect_congr rfl fun i _ => @ordered_disjoint_blocks_law N b d (b+1) (by omega) hN
        (f (orderedSegment (Function.Embedding.refl _) i 0 a,
          orderedSegment (Function.Embedding.refl _) i (a-1) c))
    _ = _ := by
      let F (P : Row m × Row m) := 𝔼 Q ∈ (slice N b ×ˢ slice N d).filter
        (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q
      exact @ordered_one_overlap_blocks_law m a c ha hc hm F

end WindowRanks
