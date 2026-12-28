module

public import Joined.Tree.BadPoolTheorem
public import Joined.Tree.GroupRepair

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Restrict the original family to one rank on the two embedded parts. -/
def acceptedProductSlice {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (D : Family n) (k l : ℕ) : Finset (RowPair m N) :=
  (productSlice m N k l).filter (fun X => embedParts σ τ X ∈ D)

private theorem local_slice_shift {m k : ℕ} {X : Row m} {x y : Fin m}
    (hX : X ∈ slice m k) (hx : x ∈ X) (hy : y ∉ X) :
    rightShift X x y ∈ slice m k := by
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  rw [rightShift, card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),
    card_erase_of_mem hx, Nat.sub_add_cancel (card_pos.mpr ⟨x, hx⟩)]
  exact (mem_powersetCard.mp hX).2

private theorem embedParts_shift_first {m N n : ℕ}
    {σ : Fin m ↪ Fin n} {τ : Fin N ↪ Fin n} {X : RowPair m N} {x y : Fin m}
    (hx : σ x ∉ X.2.map τ) :
    embedParts σ τ (rightShift X.1 x y, X.2) =
      rightShift (embedParts σ τ X) (σ x) (σ y) := by
  simp only [embedParts, rightShift, map_insert, map_erase, erase_union_distrib,
    erase_eq_of_notMem hx, insert_union]

private theorem embedParts_shift_second {m N n : ℕ}
    {σ : Fin m ↪ Fin n} {τ : Fin N ↪ Fin n} {X : RowPair m N} {x y : Fin N}
    (hx : τ x ∉ X.1.map σ) :
    embedParts σ τ (X.1, rightShift X.2 x y) =
      rightShift (embedParts σ τ X) (τ x) (τ y) := by
  simp only [embedParts, rightShift, map_insert, map_erase, erase_union_distrib,
    erase_eq_of_notMem hx, union_insert]

/-- A shifted test on the full ground set is increasing in each of the
ordered parts on the fixed product slice. -/
theorem acceptedProductSlice_shifted {m N n k l : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n) (hD : Shifted D)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ) :
    PartIncreasing k l (fun X => -(if X ∉ acceptedProductSlice σ τ D k l then (1 : ℝ) else 0)) := by
  let A := acceptedProductSlice σ τ D k l
  have hs (x : Fin m) (Y : Row N) : σ x ∉ Y.map τ := by
    intro h
    exact disjoint_left.mp hd (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
      (map_subset_map.mpr (subset_univ _) h)
  have ht (x : Fin N) (Y : Row m) : τ x ∉ Y.map σ := by
    intro h
    exact disjoint_left.mp hd.symm (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
      (map_subset_map.mpr (subset_univ _) h)
  have hf (X Y : RowPair m N) (hf : X ∈ A → Y ∈ A) :
      -(if X ∉ A then (1 : ℝ) else 0) ≤ -(if Y ∉ A then (1 : ℝ) else 0) := by
    by_cases hx : X ∈ A
    · simp [hx, hf hx]
    · by_cases hy : Y ∈ A <;> simp [hx, hy]
  constructor
  · intro X hX x hx y hy hxy
    apply hf
    intro h
    obtain ⟨hX₁,hX₂⟩ := mem_product.mp hX
    refine mem_filter.mpr ⟨mem_product.mpr ⟨local_slice_shift hX₁ hx hy,hX₂⟩, ?_⟩
    rw [embedParts_shift_first (hs x _)]
    apply hD _ _ _ (mem_filter.mp h).2 _ _ (hσ hxy)
    · exact mem_union_left _ (mem_map.mpr ⟨x, hx, rfl⟩)
    · simp [embedParts, hy, hs y X.2]
  · intro X hX x hx y hy hxy
    apply hf
    intro h
    obtain ⟨hX₁,hX₂⟩ := mem_product.mp hX
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hX₁,local_slice_shift hX₂ hx hy⟩, ?_⟩
    rw [embedParts_shift_second (ht x _)]
    apply hD _ _ _ (mem_filter.mp h).2 _ _ (hτ hxy)
    · exact mem_union_right _ (mem_map.mpr ⟨x, hx, rfl⟩)
    · simp [embedParts, hy, ht y X.1]

attribute [local instance] Classical.propDecidable

/-- Fixed cap decisions preserve monotonicity of the completed test
on each of the two ordered parts. -/
theorem completed_passing_part_increasing {m N n k l b d upper budget : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n) (hD : Shifted D)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
    (guard : Prop) :
    PartIncreasing k l (fun X => if guard ∧
      upperRankRepair D (univ.map σ) b d upper budget (embedParts σ τ X) then (1 : ℝ) else 0) := by
  let P (X : RowPair m N) := upperRankRepair D (univ.map σ) b d upper budget (embedParts σ τ X)
  have hs (x : Fin m) (Y : Row N) : σ x ∉ Y.map τ := by
    intro h
    exact disjoint_left.mp hd (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
      (map_subset_map.mpr (subset_univ _) h)
  have ht (x : Fin N) : τ x ∉ univ.map σ :=
    fun h => disjoint_left.mp hd h (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
  have hmono (X Y : RowPair m N) (h : P X → P Y) :
      (if guard ∧ P X then (1 : ℝ) else 0) ≤ (if guard ∧ P Y then 1 else 0) := by
    by_cases hx : guard ∧ P X
    · simp [hx, show guard ∧ P Y from ⟨hx.1,h hx.2⟩]
    · by_cases hy : guard ∧ P Y
      · rw [if_neg hx,if_pos hy]; norm_num
      · rw [if_neg hx,if_neg hy]
  constructor
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    rw [embedParts_shift_first (hs x _)]
    apply upperRankRepair_shift hD _ _ (hσ hxy) _ h
    · exact mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)
    · simp [embedParts,hy,hs y X.2]
    · exact fun _ => mem_map.mpr ⟨x,mem_univ _,rfl⟩
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    have hn (z) : τ z ∉ X.1.map σ :=
      fun hz => ht z (map_subset_map.mpr (subset_univ _) hz)
    rw [embedParts_shift_second (hn x)]
    apply upperRankRepair_shift hD _ _ (hτ hxy) _ h
    · exact mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩)
    · simp [embedParts,hy,hn y]
    · exact fun h => (ht y h).elim

/-- The actual completed-group failure probability at the bad-pool
offset satisfies both §25.1 bounds. The containing test permits all
ranks up to upper, while the repair theorem uses a single rank k. -/
theorem bad_completed_group (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c c₀ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < c₀ ∧ 0 < δ₀ ∧
      ∀ {m N n k l b upper : ℕ}, k₀ ≤ k → k₀ ≤ l → k+k ≤ m → l+l ≤ N →
        q ≤ b → b*k ≤ m → b*l ≤ N → k ≤ upper →
        ∀ (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (D : Family n),
        Shifted D → Disjoint (univ.map σ) (univ.map τ) → StrictMono σ → StrictMono τ →
        let δ := density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ D k l)
        let p := 𝔼 U ∈ productSlice m N (b*k) (b*l),
          if ¬ upperRankRepair D (univ.map σ) b (k+l) upper (J*b/q) (embedParts σ τ U)
          then (1 : ℝ) else 0
        p ≤ 16 * (δ / (b : ℝ)^(J-1)) + C*b*δ^(1+c) + 18*(b : ℝ)^2*δ^2 ∧
        (δ ≤ δ₀ → p ≤ δ^(c₀*b)) := by
  obtain ⟨C,c,c₀,δ₀,k₀,hC,hc,hc₀,hδ₀,h⟩ := bad_pool J q hJ hq
  refine ⟨C,c,c₀,δ₀,k₀,hC,hc,hc₀,hδ₀,?_⟩
  intro m N n k l b upper hk hl hkm hlN hqb hm hN hupper σ τ D hD hd hσ hτ δ p
  let A := acceptedProductSlice σ τ D k l
  have hpa :
      p ≤ 𝔼 U ∈ productSlice m N (b*k) (b*l),
        if ¬ poolRepairable b k l (J*b/q) A U then (1 : ℝ) else 0 := by
    apply expect_le_expect
    intro U _
    by_cases hu : poolRepairable b k l (J*b/q) A U
    · have hu' := upperRankRepair_of_poolRepairable σ τ hd hupper
        (fun X hX => (mem_filter.mp hX).2) hu
      simp [hu, hu']
    · simp [hu]
      split_ifs <;> norm_num
  have hp := h hk hl hkm hlN hqb hm hN A (acceptedProductSlice_shifted σ τ D hD hd hσ hτ)
  exact ⟨hpa.trans hp.1, fun hs => hpa.trans (hp.2 hs)⟩

end WindowTree
