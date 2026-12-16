module

public import EK.Basic

@[expose] public section


open Finset
namespace EK

variable {k : ℕ} {M : Finset (Point k)}

private theorem four_card_le {A B C D U : Finset (Point k)}
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : C ⊆ U) (hd : D ⊆ U)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    A.card + B.card + C.card + D.card ≤ U.card := by
  have h : A ∪ B ∪ C ∪ D ⊆ U :=
    union_subset (union_subset (union_subset ha hb) hc) hd
  have t := card_le_card h
  have hd' : Disjoint (A ∪ B ∪ C) D := by simp [disjoint_union_left, ad, bd, cd]
  have hc' : Disjoint (A ∪ B) C := by simp [disjoint_union_left, ac, bc]
  rwa [card_union_of_disjoint hd', card_union_of_disjoint hc',
       card_union_of_disjoint ab] at t

/-- Four qualifying blocks would need at least 4k+4 units of weight. -/
theorem marked_noFour (hM : M.card = 2) : NoFour (marked k M) := by
  intro A ha B hb C hc D hd _ _ _ _ _ _ ab ac ad bc bd cd
  simp only [marked, mem_filter] at ha hb hc hd
  have total := four_card_le (subset_univ _) (subset_univ _) (subset_univ _)
    (subset_univ _) ab ac ad bc bd cd
  simp [Point] at total
  have marks : (A ∩ M).card + (B ∩ M).card + (C ∩ M).card + (D ∩ M).card ≤ M.card :=
    four_card_le (inter_subset_right : A ∩ M ⊆ M) (inter_subset_right : B ∩ M ⊆ M)
    (inter_subset_right : C ∩ M ⊆ M) (inter_subset_right : D ∩ M ⊆ M)
    (ab.mono inter_subset_left inter_subset_left)
    (ac.mono inter_subset_left inter_subset_left)
    (ad.mono inter_subset_left inter_subset_left)
    (bc.mono inter_subset_left inter_subset_left)
    (bd.mono inter_subset_left inter_subset_left)
    (cd.mono inter_subset_left inter_subset_left)
  omega

private def upper (k : ℕ) : Family k :=
  (Icc (k+1) (4*k+1)).biUnion fun j => powersetCard j univ

private theorem mem_upper {S : Finset (Point k)} :
    S ∈ upper k ↔ k+1 ≤ S.card := by
  have hs : S.card ≤ 4*k+1 := by simpa [Point] using card_le_card (subset_univ S)
  simp [upper, mem_biUnion, mem_powersetCard, hs]

private theorem card_upper (k : ℕ) :
    (upper k).card = ∑ j ∈ Icc (k+1) (4*k+1), (4*k+1).choose j := by
  unfold upper
  rw [card_biUnion]
  · simp [card_powersetCard, Point]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

private def middle (M : Finset (Point k)) : Family k :=
  powersetCard k univ \ powersetCard k (univ \ M)

private theorem mem_middle {S : Finset (Point k)} :
    S ∈ middle M ↔ S.card = k ∧ 0 < (S ∩ M).card := by
  have h : S ⊆ univ \ M ↔ (S ∩ M).card = 0 := by
    simp [subset_iff, eq_empty_iff_forall_notMem]
  simp only [middle, mem_sdiff, mem_powersetCard, subset_univ, true_and, h]
  omega

private theorem card_middle (hM : M.card = 2) :
    (middle M).card = (4*k+1).choose k - (4*k+1-2).choose k := by
  have sub : powersetCard k (univ \ M) ⊆ powersetCard k univ :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp h).2⟩
  unfold middle
  rw [card_sdiff_of_subset sub, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ M), hM]
  simp [Point]

private def lower (M : Finset (Point k)) : Family k :=
  univ.powerset.filter fun S => S.card + 1 = k ∧ M ⊆ S

private theorem mem_lower {S : Finset (Point k)} :
    S ∈ lower M ↔ S.card + 1 = k ∧ M ⊆ S := by
  simp [lower]

private theorem card_lower (hM : M.card = 2) :
    (lower M).card = if 3 ≤ k then (4*k+1-2).choose (k-3) else 0 := by
  split
  · have e : lower M = (powersetCard (k-1) univ).filter (M ⊆ ·) := by
      ext S
      simp only [mem_lower, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact and_congr_left fun _ => by omega
    rw [e, card_filter_powersetCard_subset M univ _ (subset_univ M) (by omega),
      hM, Nat.sub_sub]
    simp [Point]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨h, hs⟩ := mem_lower.mp hs
    have := card_le_card hs
    omega

/-- Split the weight threshold into the upper tail and two boundary layers. -/
theorem marked_card (hM : M.card = 2) : (marked k M).card = target k := by
  have e : marked k M = upper k ∪ middle M ∪ lower M := by
    ext S
    have bound := card_le_card (inter_subset_right : S ∩ M ⊆ M)
    have both : M ⊆ S ↔ (S ∩ M).card = 2 := by
      constructor
      · intro h
        rw [inter_eq_right.mpr h, hM]
      · intro h
        exact (eq_of_subset_of_card_le (inter_subset_right : S ∩ M ⊆ M) (by omega)) ▸
          (inter_subset_left : S ∩ M ⊆ S)
    simp only [marked, mem_filter, mem_powerset, subset_univ, true_and, mem_union,
      mem_upper, mem_middle, mem_lower, both]
    omega
  have d₁ : Disjoint (upper k) (middle M) := by
    rw [disjoint_left]
    intro S h g
    rw [mem_upper] at h
    rw [mem_middle] at g
    omega
  have d₂ : Disjoint (upper k ∪ middle M) (lower M) := by
    rw [disjoint_left]
    intro S h g
    rw [mem_union, mem_upper, mem_middle] at h
    rw [mem_lower] at g
    omega
  rw [e, card_union_of_disjoint d₂, card_union_of_disjoint d₁,
    card_upper, card_middle hM, card_lower hM, target]

theorem exists_marked (k : ℕ) (hk : 1 ≤ k) :
    ∃ F : Family k, NoFour F ∧ F.card = target k := by
  have h : 2 ≤ (univ : Finset (Point k)).card := by
    simp only [card_univ, Point, Fintype.card_fin]
    omega
  obtain ⟨M, _, hM⟩ := exists_subset_card_eq h
  exact ⟨marked k M, marked_noFour hM, marked_card hM⟩

end EK
