module

public import Joined.Tree.PositionIntervals

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A row uses its private order within its central block before
reading its allocated fresh positions. -/
def privatePositionBlock (m start fresh base count : ℕ) : Row m :=
  orderInterval (Function.Embedding.refl (Fin m)) start (min base count) ∪
    orderInterval (Function.Embedding.refl (Fin m)) fresh (count-base)

/-- At a fixed rank, replacing the private reserve by the adjacent
positions and moving the start cost at most the number of fresh
reads and the displacement of the start. -/
theorem private_block_read_distance {m : ℕ} (start fresh base count moved : ℕ)
    (hsep : start+base ≤ fresh) (hfresh : fresh+(count-base) ≤ m)
    (hroom : start+count ≤ m) (hmoved : moved+count ≤ m) :
    let X := privatePositionBlock m start fresh base count
    let Y := orderInterval (Function.Embedding.refl (Fin m)) moved count
    X ∈ slice m count ∧ Y ∈ slice m count ∧
      (X \ Y).card ≤ (count-base)+((start-moved)+(moved-start)) := by
  intro X Y
  let e := Function.Embedding.refl (Fin m)
  let C := orderInterval e start (min base count)
  let F := orderInterval e fresh (count-base)
  let Z := orderInterval e start count
  have hC : C.card = min base count := orderInterval_card e (by omega)
  have hF : F.card = count-base := orderInterval_card e hfresh
  have hY : Y.card = count := orderInterval_card e hmoved
  have hd : Disjoint C F := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [C,F,e,orderInterval,map_refl,mem_filter,mem_univ,true_and] at hx hy
    omega
  have hCZ : C ⊆ Z := by
    intro x hx
    simp only [C,Z,e,orderInterval,map_refl,mem_filter,mem_univ,true_and] at hx ⊢
    omega
  have hcard : X.card = count := by
    change (C∪F).card = count
    rw [card_union_of_disjoint hd,hC,hF]
    omega
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,mem_powersetCard.mpr ⟨subset_univ _,hY⟩,?_⟩
  have hsub : X \ Y ⊆ F∪(Z \ Y) := by
    intro x hx
    obtain ⟨hX,hY⟩ := mem_sdiff.mp hx
    have hX := (mem_union.mp hX)
    exact hX.elim (fun hx => mem_union_right _ (mem_sdiff.mpr ⟨hCZ hx,hY⟩)) (mem_union_left _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add hF.le (interval_position_difference start moved count hroom hmoved)))

/-- Couple the two actual private reserved reads to the adjacent
aggregate read at one split. Both compared tests use exactly the same
rank sizes, with errors controlled by the fresh reads and start
offsets in each part. -/
theorem private_two_part_fixed_rank_test {m N k l : ℕ}
    (s t a b s' t' K g : ℕ)
    (hsi : s+K ≤ a) (hso : t+g ≤ b) (hai : a+(k-K) ≤ m) (hao : b+(l-g) ≤ N)
    (hsi' : s+k ≤ m) (hso' : t+l ≤ N) (hroom₁ : s'+k ≤ m) (hroom₂ : t'+l ≤ N)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hk : 0 < k) (hl : 0 < l)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hd : ρ*m ≤ (m : ℝ)-k) (he : η*N ≤ (N : ℝ)-l)
    (f : Row m → Row N → ℝ)
    (hbound : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hshift₁ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ X, ∀ y ∉ X, x < y →
      f X Y ≤ f (rightShift X x y) Y)
    (hshift₂ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ Y, ∀ y ∉ Y, x < y →
      f X Y ≤ f X (rightShift Y x y)) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |f (π.1 • privatePositionBlock m s a K k) (π.2 • privatePositionBlock N t b g l) -
        f (orderInterval π.1.toEmbedding s' k) (orderInterval π.2.toEmbedding t' l)|) ≤
      (((k-K)+((s-s')+(s'-s)) : ℕ) : ℝ)*(2*Real.sqrt 2/(ρ*Real.sqrt k)) +
      (((l-g)+((t-t')+(t'-t)) : ℕ) : ℝ)*(2*Real.sqrt 2/(η*Real.sqrt l)) := by
  obtain ⟨hX,hX',hI⟩ := private_block_read_distance s a K k s' hsi hai hsi' hroom₁
  obtain ⟨hY,hY',hO⟩ := private_block_read_distance t b g l t' hso hao hso' hroom₂
  simp only [interval_using_permutation]
  refine (permuted_product_positions_coupling _ _ _ _ hX hX' hY hY'
    hm hN hk hl (by omega) (by omega) ρ η hρ hη hd he f hbound hshift₁ hshift₂).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hO) (by positivity))

end WindowTree
