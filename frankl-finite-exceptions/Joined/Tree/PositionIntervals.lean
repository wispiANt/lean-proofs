module

public import Joined.Tree.MergerLaw
public import Joined.Tree.PositionProduct

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Changing the start of a fixed-length block by d changes at most d
selected positions of a finite order. -/
theorem interval_position_difference {m : ℕ} (a b len : ℕ)
    (ha : a+len ≤ m) (hb : b+len ≤ m) :
    let id := Function.Embedding.refl (Fin m)
    ((orderInterval id a len) \ (orderInterval id b len)).card ≤ (a-b)+(b-a) := by
  intro id
  have hd (u v : ℕ) (huv : u ≤ v) (hv : v ≤ m) :
      ((orderInterval id u len) \ (orderInterval id v len)).card ≤ v-u := by
    have hsub : (orderInterval id u len) \ (orderInterval id v len) ⊆
        orderInterval id u (v-u) := by
      intro x hx
      have h := mem_sdiff.mp hx
      simp only [id,orderInterval,map_refl,mem_filter,mem_univ,true_and] at h ⊢
      omega
    exact (card_le_card hsub).trans_eq (orderInterval_card id (by omega))
  rcases le_total a b with hab | hba
  · exact (hd a b hab (by omega)).trans (by omega)
  · have he : ((orderInterval id a len) \ (orderInterval id b len)).card =
        ((orderInterval id b len) \ (orderInterval id a len)).card :=
      card_sdiff_comm ((orderInterval_card id ha).trans (orderInterval_card id hb).symm)
    exact (he.trans_le (hd b a hba (by omega))).trans (by omega)

/-- For the actual offset tests on a two-part ordered block, moving the
starting offset changes a number of positions bounded by the two
start displacements. The rows compared have identical tested sizes. -/
theorem shifted_two_part_interval_read {m N k l : ℕ} (a a' b b' : ℕ)
    (ha : a+k ≤ m) (ha' : a'+k ≤ m) (hb : b+l ≤ N) (hb' : b'+l ≤ N)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hk : 0 < k) (hl : 0 < l)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hd : ρ*m ≤ (m : ℝ)-k) (he : η*N ≤ (N : ℝ)-l)
    (f : Row m → Row N → ℝ)
    (hbound : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hshift₁ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ a ∈ X, ∀ b ∉ X, a < b →
      f X Y ≤ f (rightShift X a b) Y)
    (hshift₂ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ a ∈ Y, ∀ b ∉ Y, a < b →
      f X Y ≤ f X (rightShift Y a b)) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |f (orderInterval π.1.toEmbedding a k) (orderInterval π.2.toEmbedding b l) -
        f (orderInterval π.1.toEmbedding a' k) (orderInterval π.2.toEmbedding b' l)|) ≤
      (((a-a')+(a'-a) : ℕ) : ℝ)*((2*Real.sqrt 2)/(ρ*Real.sqrt k)) +
      (((b-b')+(b'-b) : ℕ) : ℝ)*((2*Real.sqrt 2)/(η*Real.sqrt l)) := by
  let I := Function.Embedding.refl (Fin m)
  let J := Function.Embedding.refl (Fin N)
  have hs {m t s : ℕ} (h : s+t ≤ m) :
      orderInterval (Function.Embedding.refl (Fin m)) s t ∈ slice m t :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ h⟩
  simp only [interval_using_permutation]
  have h := permuted_product_positions_coupling _ _ _ _ (hs ha) (hs ha') (hs hb) (hs hb')
    hm hN hk hl (by omega) (by omega) ρ η hρ hη hd he f hbound hshift₁ hshift₂
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · exact Nat.cast_le.mpr (interval_position_difference a a' k ha ha')
  · exact Nat.cast_le.mpr (interval_position_difference b b' l hb hb')

end WindowTree
