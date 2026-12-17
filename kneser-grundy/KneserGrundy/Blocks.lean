module

public import KneserGrundy.Weight

@[expose] public section

namespace KneserGrundy

open Finset

variable {N r d : ℕ} {a b s z : Finset (Fin N)}

/-- Reflect a subset in the midpoint of the alphabet. -/
def revSet (s : Finset (Fin N)) := s.map Fin.revPerm.toEmbedding

@[simp] theorem rev_mem {i : Fin N} : i ∈ revSet s ↔ i.rev ∈ s := mem_map_equiv

@[simp] theorem rev_card (s : Finset (Fin N)) : #(revSet s) = #s := card_map _

@[simp] theorem rev_rev (s : Finset (Fin N)) : revSet (revSet s) = s := by
  ext i
  simp

theorem revSet_injective : Function.Injective (@revSet N) := map_injective _

namespace Blocks

private theorem suffix_bound {i : Fin N} (h : i ∈ b) :
    N - height (revSet b) ≤ i.val := by
  have hh := below_height (show i.rev ∈ revSet b by simp [h])
  rw [Fin.val_rev] at hh
  omega

/-- Positions strictly between the two endpoint sets. -/
private def band (a b : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun i => height a ≤ i.val ∧ i.val < N - height (revSet b)

private theorem band_card (a b : Finset (Fin N)) :
    #(band a b) = N - height a - height (revSet b) := by
  have h : #(band a b) = #(Ico (height a) (N - height (revSet b))) := by
    refine card_bij (fun x _ => x.val) (fun _ h => mem_Ico.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ he => Fin.ext he) ?_
    intro x hx
    have he := mem_Ico.mp hx
    exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  rw [h, Nat.card_Ico]
  omega

private theorem band_disjoint (h : z ⊆ band a b) : Disjoint a z ∧ Disjoint z b := by
  constructor
  · exact disjoint_left.mpr fun _ ha hz => (below_height ha).not_ge (mem_filter.mp (h hz)).2.1
  · exact disjoint_left.mpr fun _ hz hb => (suffix_bound hb).not_gt (mem_filter.mp (h hz)).2.2

private def block (d : ℕ) (p : Finset (Fin N) × Finset (Fin N)) : Finset (Finset (Fin N)) :=
  if height p.1 + height (revSet p.2) ≤ N then
    ((band p.1 p.2).powersetCard d).image fun z => p.1 ∪ z ∪ p.2
  else ∅

private theorem block_card (d : ℕ) (a b : Finset (Fin N)) :
    #(block d (a,b)) = weight N d (height a) (height (revSet b)) := by
  simp only [block, weight]
  split
  next =>
    rw [card_image_of_injOn, card_powersetCard, band_card]
    intro x hx y hy he
    have hmid (z : Finset (Fin N)) (hz : z ∈ (band a b).powersetCard d) :
        ((a ∪ z ∪ b) \ a) \ b = z := by
      obtain ⟨ha, hb⟩ := band_disjoint (mem_powersetCard.mp hz).1
      rw [union_sdiff_distrib, union_sdiff_cancel_left ha, union_sdiff_distrib,
        hb.sdiff_eq_left, sdiff_eq_empty_iff_subset.mpr sdiff_subset, union_empty]
    exact (hmid x hx).symm.trans ((congrArg (fun w => (w \ a) \ b) he).trans (hmid y hy))
  next => exact card_empty

private theorem mem_block (h : s ∈ block d (a,b)) :
    height a + height (revSet b) ≤ N ∧
      ∃ z ⊆ band a b, #z = d ∧ a ∪ z ∪ b = s := by
  simp only [block] at h
  split at h
  next he =>
    obtain ⟨z, hz, hs⟩ := mem_image.mp h
    exact ⟨he, z, (mem_powersetCard.mp hz).1, (mem_powersetCard.mp hz).2, hs⟩
  next => exact (notMem_empty _ h).elim

private theorem endpoints (h : s ∈ block d (a,b)) :
    s.filter (fun x => x.val < height a) = a ∧
    s.filter (fun x => N - height (revSet b) ≤ x.val) = b := by
  obtain ⟨he, z, hz, _, rfl⟩ := mem_block h
  constructor
  · ext x
    rw [mem_filter]
    refine ⟨fun ⟨hx, hlt⟩ => ?_, fun hx =>
      ⟨mem_union_left _ (mem_union_left _ hx), below_height hx⟩⟩
    rcases mem_union.mp hx with hx|hx
    · exact (mem_union.mp hx).resolve_right (fun h => hlt.not_ge (mem_filter.mp (hz h)).2.1)
    · have := suffix_bound hx
      omega
  · ext x
    rw [mem_filter]
    refine ⟨fun ⟨hx, hge⟩ => ?_, fun hx => ⟨mem_union_right _ hx, suffix_bound hx⟩⟩
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · have := below_height hx
        omega
      · exact (hge.not_gt (mem_filter.mp (hz hx)).2.2).elim
    · exact hx

private theorem filter_unique (s : Finset (Fin N)) {p q : Fin N → Prop}
    [DecidablePred p] [DecidablePred q]
    (ha : s.filter p = a) (hb : s.filter q = b) (hc : #a = #b)
    (h : (∀ x, p x → q x) ∨ (∀ x, q x → p x)) : a = b := by
  subst a b
  rcases h with h|h
  · exact eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).2⟩) hc.ge
  · exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).2⟩) hc.le).symm

variable {L R : Finset (Finset (Fin N))}

private theorem blocks_disjoint (d : ℕ)
    (hL : ∀ a ∈ L, #a = r) (hR : ∀ b ∈ R, #b = r) :
    (↑(L ×ˢ R) : Set (Finset (Fin N) × Finset (Fin N))).PairwiseDisjoint (block d) := by
  rintro ⟨a,b⟩ hab ⟨u,v⟩ huv hne
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  apply disjoint_left.mpr
  intro s h₁ h₂
  obtain ⟨ha', hb'⟩ := endpoints h₁
  obtain ⟨hu', hv'⟩ := endpoints h₂
  apply hne
  apply Prod.ext
  · refine filter_unique s ha' hu' ((hL _ ha).trans (hL _ hu).symm) ?_
    rcases le_total (height a) (height u) with h|h
    · exact Or.inl fun _ hx => lt_of_lt_of_le hx h
    · exact Or.inr fun _ hx => lt_of_lt_of_le hx h
  · refine filter_unique s hb' hv' ((hR _ hb).trans (hR _ hv).symm) ?_
    rcases le_total (N - height (revSet b)) (N - height (revSet v)) with h|h
    · exact Or.inr fun _ hx => h.trans hx
    · exact Or.inl fun _ hx => h.trans hx

private theorem blocks_subset (d : ℕ)
    (hL : ∀ a ∈ L, #a = r) (hR : ∀ b ∈ R, #b = r) :
    (L ×ˢ R).biUnion (block d) ⊆ common (r+d+r) L R := by
  intro s hs
  obtain ⟨⟨a,b⟩, hp, hs⟩ := mem_biUnion.mp hs
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  obtain ⟨he, z, hz, hc, rfl⟩ := mem_block hs
  have hab : Disjoint a b := by
    apply disjoint_left.mpr
    intro x hx hy
    have := below_height hx
    have := suffix_bound hy
    omega
  obtain ⟨haz, hzb⟩ := band_disjoint hz
  have hsize : #(a ∪ z ∪ b) = r+d+r := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hab, hzb⟩),
      card_union_of_disjoint haz, hL a ha, hR b hb, hc]
  exact mem_inter.mpr ⟨mem_upper.mpr ⟨hsize, a, ha, subset_union_left.trans subset_union_left⟩,
    mem_upper.mpr ⟨hsize, b, hb, subset_union_right⟩⟩

end Blocks

open Blocks

/-- Each pair of separated endpoints contributes one common upper set per
choice of middle points. Its first and last r points recover the endpoints. -/
theorem score_le_common {L R : Finset (Finset (Fin N))}
    (hL : ∀ a ∈ L, #a = r) (hR : ∀ a ∈ R, #a = r) :
    score N d L (R.image revSet) ≤ #(common (r+d+r) L R) := by
  refine le_trans ?_ (card_le_card (blocks_subset d hL hR))
  rw [card_biUnion (blocks_disjoint d hL hR), sum_product, score]
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  rw [sum_image revSet_injective.injOn]
  exact sum_congr rfl fun b _ => (block_card d a b).symm

end KneserGrundy
