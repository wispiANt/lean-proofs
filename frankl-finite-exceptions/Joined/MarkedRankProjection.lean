module

public import Joined.BoundaryMarkPairs

@[expose] public section

open Finset Window

namespace WindowRanks

open Classical in
noncomputable def markedProjection (V W M : Finset ℕ) (k l z : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) : Finset (Finset ℕ × Finset ℕ) :=
  (V.powersetCard k ×ˢ (W \ M).powersetCard (l-z)).filter
    (fun X => ∃ A ∈ M.powersetCard z, (X.1,X.2 ∪ A) ∈ D)

open Classical in
/-- Erasing the marks preserves the two right-shift properties. A
restoration uses marked labels only, so it survives a shift among
the unmarked labels. -/
theorem marked_projection_shifted (V W M : Finset ℕ) (k l z : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ))
    (hLeft : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      (insert y (X.erase x),Y) ∈ D)
    (hRight : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
      (X,insert y (Y.erase x)) ∈ D) :
    let E := markedProjection V W M k l z D
    (∀ X Y, (X,Y) ∈ E → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      (insert y (X.erase x),Y) ∈ E) ∧
    (∀ X Y, (X,Y) ∈ E → ∀ x ∈ Y, ∀ y ∈ W \ M, y ∉ Y → x < y →
      (X,insert y (Y.erase x)) ∈ E) := by
  classical
  intro E
  have hMove {V X : Finset ℕ} {k x y : ℕ} (hX : X ∈ V.powersetCard k) (hx : x ∈ X)
      (hy : y ∈ V) (hyX : y ∉ X) : insert y (X.erase x) ∈ V.powersetCard k := by
    obtain ⟨hXs,hXc⟩ := mem_powersetCard.mp hX
    refine mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans hXs),?_⟩
    rw [card_insert_of_notMem (fun H => hyX (mem_of_mem_erase H)),card_erase_of_mem hx,hXc]
    have h := card_pos.mpr ⟨x,hx⟩
    omega
  constructor
  · intro X Y hXY x hx y hy hyX hxy
    obtain ⟨hprod,A,hA,hD⟩ := mem_filter.mp hXY
    obtain ⟨hX,hY⟩ := mem_product.mp hprod
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hMove hX hx hy hyX,hY⟩,
      A,hA,hLeft X (Y ∪ A) hD x hx y hy hyX hxy⟩
  · intro X Y hXY x hx y hy hyY hxy
    obtain ⟨hprod,A,hA,hD⟩ := mem_filter.mp hXY
    obtain ⟨hX,hY⟩ := mem_product.mp hprod
    have hAs := (mem_powersetCard.mp hA).1
    have hyA : y ∉ A := fun H => (mem_sdiff.mp hy).2 (hAs H)
    have hxA : x ∉ A := fun H => (mem_sdiff.mp ((mem_powersetCard.mp hY).1 hx)).2 (hAs H)
    have hyAll : y ∉ Y ∪ A := by simp [hyY,hyA]
    have H := hRight X (Y ∪ A) hD x (mem_union_left _ hx) y (mem_sdiff.mp hy).1 hyAll hxy
    have hEq : insert y ((Y ∪ A).erase x) = insert y (Y.erase x) ∪ A := by
      rw [erase_union_distrib,erase_eq_of_notMem hxA,insert_union]
    rw [hEq] at H
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hX,hMove hY hx hy hyY⟩,A,hA,H⟩

open Classical in
/-- Counting fibers of the projection charges at most the number of
possible sets of marks. -/
theorem marked_projection_count (V W M : Finset ℕ) (k l z : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) :
    let E := markedProjection V W M k l z D
    let S := V.powersetCard k ×ˢ W.powersetCard l
    (S.filter (fun X => X ∈ D ∧ (X.2 ∩ M).card = z)).card ≤ E.card*(M.card.choose z) := by
  classical
  intro E S
  let f (X : Finset ℕ × Finset ℕ) := ((X.1,X.2 \ M),X.2 ∩ M)
  rw [← card_powersetCard,← card_product]
  apply card_le_card_of_injOn f
  · intro X hX
    obtain ⟨hprod,hXD,hZ⟩ := mem_filter.mp hX
    obtain ⟨hA,hB⟩ := mem_product.mp hprod
    have hBs : X.2 \ M ⊆ W \ M := fun x hx =>
      mem_sdiff.mpr ⟨(mem_powersetCard.mp hB).1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hBc := card_sdiff_add_card_inter X.2 M
    rw [hZ,(mem_powersetCard.mp hB).2] at hBc
    have hC : X.2 ∩ M ∈ M.powersetCard z := mem_powersetCard.mpr ⟨inter_subset_right,hZ⟩
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨hA,mem_powersetCard.mpr ⟨hBs,by change (X.2 \ M).card = l-z; omega⟩⟩,X.2 ∩ M,hC,?_⟩,hC⟩
    rw [sdiff_union_inter]
    exact hXD
  · intro X _ Y _ h
    have hA : X.1 = Y.1 := congrArg (fun P => P.1.1) h
    have hB : X.2 \ M = Y.2 \ M := congrArg (fun P => P.1.2) h
    have hC : X.2 ∩ M = Y.2 ∩ M := congrArg Prod.snd h
    apply Prod.ext hA
    rw [← sdiff_union_inter X.2 M,hB,hC,sdiff_union_inter]

open Classical in
theorem marked_population_count (V W M : Finset ℕ) (hM : M ⊆ W) (k l z : ℕ) (hz : z ≤ l) :
    let T := V.powersetCard k ×ˢ (W \ M).powersetCard (l-z)
    let S := V.powersetCard k ×ˢ W.powersetCard l
    (S.filter (fun X => (X.2 ∩ M).card = z)).card = T.card*(M.card.choose z) := by
  classical
  intro T S
  rw [← card_powersetCard,← card_product]
  let f (X : Finset ℕ × Finset ℕ) := ((X.1,X.2 \ M),X.2 ∩ M)
  let g (X : (Finset ℕ × Finset ℕ) × Finset ℕ) := (X.1.1,X.1.2 ∪ X.2)
  refine card_bij' (fun X _ => f X) (fun X _ => g X) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hprod,hZ⟩ := mem_filter.mp hX
    obtain ⟨hA,hB⟩ := mem_product.mp hprod
    have hBs : X.2 \ M ⊆ W \ M := fun x hx =>
      mem_sdiff.mpr ⟨(mem_powersetCard.mp hB).1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hBc := card_sdiff_add_card_inter X.2 M
    rw [hZ,(mem_powersetCard.mp hB).2] at hBc
    exact mem_product.mpr ⟨mem_product.mpr ⟨hA,mem_powersetCard.mpr ⟨hBs,by change (X.2 \ M).card = l-z; omega⟩⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,hZ⟩⟩
  · intro X hX
    obtain ⟨hT,hA⟩ := mem_product.mp hX
    obtain ⟨hx,hB⟩ := mem_product.mp hT
    obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
    obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
    have hd : Disjoint X.1.2 M := disjoint_left.mpr fun x hx =>
      (mem_sdiff.mp (hBs hx)).2
    have hU : (X.1.2 ∪ X.2) ∩ M = X.2 := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,inter_eq_left.mpr hAs]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_powersetCard.mpr
      ⟨union_subset (hBs.trans sdiff_subset) (hAs.trans hM),?_⟩⟩,?_⟩
    · change (X.1.2 ∪ X.2).card = l
      rw [card_union_of_disjoint (hd.mono_right hAs),hAc,hBc]
      omega
    · change ((X.1.2 ∪ X.2) ∩ M).card = z
      rw [hU,hAc]
  · intro X _
    change (X.1,X.2 \ M ∪ X.2 ∩ M) = X
    rw [sdiff_union_inter]
  · intro X hX
    obtain ⟨hT,hA⟩ := mem_product.mp hX
    obtain ⟨_,hB⟩ := mem_product.mp hT
    have hAs := (mem_powersetCard.mp hA).1
    have hBs := (mem_powersetCard.mp hB).1
    have hd : Disjoint X.1.2 M := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hBs hx)).2
    have hU : (X.1.2 ∪ X.2) ∩ M = X.2 := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,inter_eq_left.mpr hAs]
    have hZ : (X.1.2 ∪ X.2) \ M = X.1.2 := by
      rw [union_sdiff_distrib,sdiff_eq_left.mpr hd,sdiff_eq_empty_iff_subset.mpr hAs,union_empty]
    exact Prod.ext (Prod.ext rfl hZ) hU

open Classical in
theorem marked_projection_density (V W M : Finset ℕ) (hM : M ⊆ W) (k l z : ℕ) (hz : z ≤ l)
    (D : Finset (Finset ℕ × Finset ℕ)) :
    let T := V.powersetCard k ×ˢ (W \ M).powersetCard (l-z)
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let E := markedProjection V W M k l z D
    density S (fun X => X ∈ D ∧ (X.2 ∩ M).card = z) ≤
      density T (· ∈ E) * density S (fun X => (X.2 ∩ M).card = z) := by
  classical
  intro T S E
  have H : ((S.filter (fun X => X ∈ D ∧ (X.2 ∩ M).card = z)).card : ℝ) ≤
      (E.card : ℝ)*(M.card.choose z : ℝ) := by exact_mod_cast marked_projection_count V W M k l z D
  have hC := marked_population_count V W M hM k l z hz
  change (S.filter (fun X => (X.2 ∩ M).card = z)).card = T.card*(M.card.choose z) at hC
  unfold density
  rw [hC,Nat.cast_mul,filter_mem_eq_inter,inter_eq_right.mpr (show E ⊆ T from filter_subset _ _)]
  by_cases h : T.card = 0
  · have he : E.card = 0 := by
      have H : E.card ≤ T.card := card_le_card (filter_subset _ _)
      omega
    rw [he,Nat.cast_zero,zero_mul] at H
    have hBad : (S.filter (fun X => X ∈ D ∧ (X.2 ∩ M).card = z)).card = 0 := by
      exact_mod_cast (le_antisymm H (Nat.cast_nonneg _))
    simp [hBad,he]
  · have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [show (E.card : ℝ)/T.card*((T.card : ℝ)*(M.card.choose z : ℝ)/S.card) =
      (E.card : ℝ)*(M.card.choose z : ℝ)/S.card by field_simp]
    exact div_le_div_of_nonneg_right H (Nat.cast_nonneg _)

end WindowRanks
