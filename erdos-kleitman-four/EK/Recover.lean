module

public import EK.Construction

@[expose] public section


open Finset
namespace EK

variable {k : ℕ} {F : Family k} {M : Finset (Point k)}

/-- A disjoint pair using fewer than 2k points leaves room for two more
members in the full layer of size k+1. -/
theorem disjoint_pair_lower (hf : NoFour F) (h0 : ∅ ∉ F)
    (upper : ∀ A : Finset (Point k), A.card = k+1 → A ∈ F)
    {A B : Finset (Point k)} (ha : A ∈ F) (hb : B ∈ F) (ab : Disjoint A B) :
    2*k ≤ A.card + B.card := by
  by_contra! h
  let U : Finset (Point k) := univ \ (A ∪ B)
  have hu : k+1 + (k+1) ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint ab]
    simp only [card_univ, Point, Fintype.card_fin]
    omega
  obtain ⟨C,sc,hc⟩ := exists_subset_card_eq (show k+1 ≤ U.card by omega)
  obtain ⟨D,sd,hd⟩ := exists_subset_card_eq (show k+1 ≤ (U \ C).card by
    rw [card_sdiff_of_subset sc, hc]; omega)
  have x : Disjoint (A ∪ B) U := disjoint_sdiff_self_right
  obtain ⟨ac,bc⟩ := disjoint_union_left.mp (x.mono_right sc)
  obtain ⟨ad,bd⟩ := disjoint_union_left.mp (x.mono_right (sd.trans sdiff_subset))
  have cd : Disjoint C D := Disjoint.mono_right sd disjoint_sdiff_self_right
  have ne : ∀ {X Y : Finset (Point k)}, X ∈ F → Disjoint X Y → X ≠ Y := by
    rintro X Y hx hxy rfl
    simp at hxy
    exact h0 (hxy ▸ hx)
  exact hf _ ha _ hb _ (upper C hc) _ (upper D hd)
    (ne ha ab) (ne ha ac) (ne ha ad) (ne hb bc) (ne hb bd) (ne (upper C hc) cd)
    ab ac ad bc bd cd

/-- The two middle layers determine every other layer at or above the target
size. No monotonicity or shifting assumption is needed. -/
theorem recover_marked (hk : 2 ≤ k) (hM : M.card = 2) (hf : NoFour F) (h0 : ∅ ∉ F)
    (big : target k ≤ F.card)
    (upper : ∀ A : Finset (Point k), A.card = k+1 → A ∈ F)
    (layer : ∀ A : Finset (Point k), A.card = k → (A ∈ F ↔ (A ∩ M).Nonempty)) :
    F = marked k M := by
  refine eq_of_subset_of_card_le ?_ ((marked_card hM).le.trans big)
  intro A ha
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
  by_contra! h
  by_cases he : A.card = k
  · have := card_pos.mpr ((layer A he).mp ha)
    omega
  let U : Finset (Point k) := univ \ A
  have hu : k+1 ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Point, Fintype.card_fin]
    omega
  have au : Disjoint A U := disjoint_sdiff_self_right
  have low : k ≤ A.card + 1 := by
    obtain ⟨B,sb,hb⟩ := exists_subset_card_eq hu
    have := disjoint_pair_lower hf h0 upper ha (upper B hb) (au.mono_right sb)
    omega
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∩ M).card < M.card by omega)
  have sx : ({x} : Finset (Point k)) ⊆ U :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, fun hax => nx (mem_inter.mpr ⟨hax,hx⟩)⟩)
  obtain ⟨B,xb,sb,hb⟩ := exists_subsuperset_card_eq sx
    (show ({x} : Finset (Point k)).card ≤ k by rw [card_singleton]; omega)
    (show k ≤ U.card by omega)
  have mem : B ∈ F := (layer B hb).mpr ⟨x,mem_inter.mpr ⟨singleton_subset_iff.mp xb,hx⟩⟩
  have := disjoint_pair_lower hf h0 upper ha mem (au.mono_right sb)
  omega

end EK
