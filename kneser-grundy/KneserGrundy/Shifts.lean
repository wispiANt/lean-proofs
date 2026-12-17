module

public import KneserGrundy.Shadow
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

open Finset UV
open scoped FinsetFamily

namespace KneserGrundy

variable {N : ℕ} {i j : Fin N} {L R : Finset (Finset (Fin N))} {s a : Finset (Fin N)}

/-- The upper family of a shifted family lies in the shift of the upper family. -/
theorem upper_shift_subset (u : ℕ) (i j : Fin N) (L : Finset (Finset (Fin N))) :
    upper u (𝓒 {i} {j} L) ⊆ 𝓒 {i} {j} (upper u L) := by
  intro s hs
  obtain ⟨hc, a, ha, has⟩ := mem_upper.mp hs
  rw [mem_compression]
  by_cases hold : s ∈ upper u L
  · refine Or.inl ⟨hold, ?_⟩
    rw [mem_upper, card_compress (by simp), and_iff_right hc]
    rw [compress]
    split
    next h =>
      have hia : Disjoint {i} a := h.1.mono_right has
      by_cases hj : j ∈ a
      · exact ⟨_, sup_sdiff_mem_of_mem_compression ha (singleton_subset_iff.mpr hj) hia,
          sdiff_subset_sdiff_left _ (union_subset_union has (Subset.refl _))⟩
      have haL : a ∈ L := by
        by_contra hnot
        exact disjoint_singleton_left.mp hia
          (singleton_subset_iff.mp (le_of_mem_compression_of_notMem ha hnot))
      exact ⟨a, haL, subset_sdiff.mpr ⟨has.trans subset_union_left, disjoint_singleton_right.mpr hj⟩⟩
    next => exact (mem_upper.mp hold).2
  have hnot : a ∉ L := fun h => hold (mem_upper.mpr ⟨hc, a, h, has⟩)
  have hi : {i} ⊆ s := (le_of_mem_compression_of_notMem ha hnot).trans has
  have hrev := sup_sdiff_mem_of_mem_compression_of_notMem ha hnot
  have hj : Disjoint {j} s := by
    rw [disjoint_singleton_left]
    intro hj
    exact hold (mem_upper.mpr ⟨hc, _, hrev,
      sdiff_subset.trans (union_subset has (singleton_subset_iff.mpr hj))⟩)
  refine Or.inr ⟨hold, _, mem_upper.mpr ⟨?_, _, hrev,
    sdiff_subset_sdiff_left _ (union_subset_union has (Subset.refl _))⟩,
    compress_of_disjoint_of_le' hj hi⟩
  rw [← compress_of_disjoint_of_le hj hi, card_compress (by simp), hc]

private theorem swap_old (hl : s ∈ 𝓒 {i} {j} L) (hr : s ∈ 𝓒 {j} {i} R)
    (h : s ∉ L) :
    s.map (Equiv.swap i j).toEmbedding ∈ L ∧
    s.map (Equiv.swap i j).toEmbedding ∈ R ∧
    s.map (Equiv.swap i j).toEmbedding ∉ 𝓒 {i} {j} L := by
  have hi := le_of_mem_compression_of_notMem hl h
  have hj := disjoint_of_mem_compression_of_notMem hl h
  have hm : s.map (Equiv.swap i j).toEmbedding = (s ⊔ {j}) \ {i} := by
    have his := singleton_subset_iff.mp hi
    have hjs := disjoint_singleton_left.mp hj
    have hij : i ≠ j := ne_of_mem_of_not_mem his hjs
    ext x
    rw [mem_map_equiv]
    change Equiv.swap i j x ∈ s ↔ _
    by_cases hxi : x = i
    · simp [hxi, hjs]
    by_cases hxj : x = j
    · simp [hxj, his, hij.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]
  rw [hm]
  refine ⟨sup_sdiff_mem_of_mem_compression_of_notMem hl h,
    sup_sdiff_mem_of_mem_compression hr hi hj, ?_⟩
  intro hnew
  have hmove := compress_of_disjoint_of_le' hj hi
  have hst := mem_compression.mp hnew
  rcases hst with ⟨_, hc⟩ | ⟨hbad, _⟩
  · exact h (hmove ▸ hc)
  · exact hbad (sup_sdiff_mem_of_mem_compression_of_notMem hl h)

/-- Swapping the two points injects new common members into lost ones. -/
theorem card_inter_opposite_shifts_le (i j : Fin N) (L R : Finset (Finset (Fin N))) :
    #(𝓒 {i} {j} L ∩ 𝓒 {j} {i} R) ≤ #(L ∩ R) := by
  apply card_sdiff_le_card_sdiff_iff.mp
  refine card_le_card_of_injOn (map (Equiv.swap i j).toEmbedding) ?_ (map_injective _).injOn
  intro s hs
  obtain ⟨hnew, hold⟩ := mem_sdiff.mp hs
  obtain ⟨hl, hr⟩ := mem_inter.mp hnew
  by_cases h : s ∈ L
  · have hR : s ∉ R := fun he => hold (mem_inter.mpr ⟨h, he⟩)
    obtain ⟨h₁, h₂, h₃⟩ := swap_old hr hl hR
    rw [Equiv.swap_comm]
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h₂, h₁⟩, fun ht => h₃ (mem_inter.mp ht).2⟩
  obtain ⟨h₁, h₂, h₃⟩ := swap_old hl hr h
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h₁, h₂⟩, fun ht => h₃ (mem_inter.mp ht).1⟩

/-- Simultaneous opposite shifts cannot increase the common upper count. -/
theorem common_opposite_shifts_le (u : ℕ) (i j : Fin N) (L R : Finset (Finset (Fin N))) :
    #(common u (𝓒 {i} {j} L) (𝓒 {j} {i} R)) ≤ #(common u L R) :=
  (card_le_card (inter_subset_inter (upper_shift_subset u i j L) (upper_shift_subset u j i R))).trans
    (card_inter_opposite_shifts_le i j _ _)

/-- The total weight of all points, counted once per member containing them. -/
def shiftWeight (f : Fin N → ℕ) (L : Finset (Finset (Fin N))) :=
  ∑ a ∈ L, ∑ x ∈ a, f x

private theorem compress_insert (hi : i ∉ a) (hj : j ∈ a) :
    compress {i} {j} a = insert i (a.erase j) := by
  rw [compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hj),
    sdiff_singleton_eq_erase, union_singleton,
    erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm]

/-- A nontrivial shift to a point of lower weight strictly decreases the total.
The sum splits into unchanged members and those whose compressed images are new. -/
theorem shiftWeight_lt {f : Fin N → ℕ} (hij : f i < f j) (h : 𝓒 {i} {j} L ≠ L) :
    shiftWeight f (𝓒 {i} {j} L) < shiftWeight f L := by
  rw [compression] at h ⊢
  have hsplit : {a ∈ L | compress {i} {j} a ∈ L} ∪ {a ∈ L | compress {i} {j} a ∉ L} = L :=
    filter_union_filter_not_eq _ _
  have hmoves : {a ∈ L | compress {i} {j} a ∉ L}.Nonempty := by
    contrapose! h
    rw [filter_image, h, image_empty, union_empty]
    rwa [h, union_empty] at hsplit
  rw [shiftWeight, shiftWeight, sum_union compress_disjoint]
  conv_rhs => rw [← hsplit]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
    filter_image, sum_image compress_injOn]
  refine sum_lt_sum_of_nonempty hmoves fun a ha => ?_
  obtain ⟨haL, hnot⟩ := mem_filter.mp ha
  have hh : Disjoint {i} a ∧ {j} ≤ a := by
    by_contra hbad
    rw [compress, ite_eq_right hbad] at hnot
    exact hnot haL
  have hi := disjoint_singleton_left.mp hh.1
  have hj := singleton_subset_iff.mp hh.2
  rw [compress_insert hi hj, sum_insert (notMem_mono (erase_subset j a) hi),
    ← sum_erase_add a f hj, add_comm]
  exact Nat.add_lt_add_left hij _

private theorem shiftWeight_le {f : Fin N → ℕ} (hij : f i < f j)
    (L : Finset (Finset (Fin N))) :
    shiftWeight f (𝓒 {i} {j} L) ≤ shiftWeight f L := by
  by_cases h : 𝓒 {i} {j} L = L
  · rw [h]
  exact (shiftWeight_lt hij h).le

/-- A left shift preserves support in the first t points. -/
theorem shift_prefix {t : ℕ} (hij : i < j) (hs : ∀ a ∈ L, ∀ x ∈ a, x.val < t) :
    ∀ a ∈ 𝓒 {i} {j} L, ∀ x ∈ a, x.val < t := by
  intro a ha x hx
  rcases mem_compression.mp ha with ⟨hold, _⟩ | ⟨_, b, hb, rfl⟩
  · exact hs a hold x hx
  rw [compress] at hx
  split at hx
  next h =>
    rcases mem_union.mp (mem_sdiff.mp hx).1 with hxb | hxi
    · exact hs b hb x hxb
    rw [mem_singleton.mp hxi]
    exact Nat.lt_trans hij (hs b hb j (singleton_subset_iff.mp h.2))
  next => exact hs b hb x hx

private theorem shift_size {r : ℕ} (i j : Fin N) (hs : ∀ a ∈ L, #a = r) :
    ∀ a ∈ 𝓒 {i} {j} L, #a = r := by
  intro a ha
  rcases mem_compression.mp ha with ⟨hold, _⟩ | ⟨_, b, hb, rfl⟩
  · exact hs a hold
  rw [card_compress (by simp), hs b hb]

private theorem shift_closed (he : 𝓒 {i} {j} L = L) (ha : a ∈ L) (hi : i ∉ a) (hj : j ∈ a) :
    insert i (a.erase j) ∈ L := by
  have h : compress {i} {j} a ∈ 𝓒 {i} {j} L := compress_mem_compression ha
  rwa [he, compress_insert hi hj] at h

/-- For any upper layer, simultaneous opposite shifts terminate with two closed
families of the same respective sizes and no larger common upper family.
A given prefix supporting the left family still supports the result. -/
theorem exists_opposite_shifts (u : ℕ) {r t : ℕ} {L R : Finset (Finset (Fin N))}
    (hL : ∀ a ∈ L, #a = r) (hR : ∀ a ∈ R, #a = r) (hs : ∀ a ∈ L, ∀ i ∈ a, i.val < t) :
    ∃ L' R' : Finset (Finset (Fin N)), #L' = #L ∧ #R' = #R ∧
      (∀ a ∈ L', #a = r) ∧ (∀ a ∈ R', #a = r) ∧
      (∀ a ∈ L', ∀ i ∈ a, i.val < t) ∧
      (∀ a ∈ L', ∀ i j : Fin N, i < j → i ∉ a → j ∈ a → insert i (a.erase j) ∈ L') ∧
      (∀ a ∈ R', ∀ i j : Fin N, i < j → j ∉ a → i ∈ a → insert j (a.erase i) ∈ R') ∧
      #(common u L' R') ≤ #(common u L R) := by
  classical
  by_cases h : ∀ i j : Fin N, i < j → 𝓒 {i} {j} L = L ∧ 𝓒 {j} {i} R = R
  · exact ⟨L, R, rfl, rfl, hL, hR, hs,
      fun _ ha i j hij => shift_closed (h i j hij).1 ha,
      fun _ ha i j hij => shift_closed (h i j hij).2 ha, le_rfl⟩
  push Not at h
  obtain ⟨i, j, hij, hchange⟩ := h
  obtain ⟨L', R', hcL, hcR, hL', hR', hs', hl, hr, hc⟩ :=
    exists_opposite_shifts u (shift_size i j hL) (shift_size j i hR) (shift_prefix hij hs)
  exact ⟨L', R', hcL.trans (card_compression _ _ _), hcR.trans (card_compression _ _ _),
    hL', hR', hs', hl, hr, hc.trans (common_opposite_shifts_le u i j L R)⟩
termination_by shiftWeight Fin.val L + shiftWeight (fun x => N - x.val) R
decreasing_by
  have h₁ : Fin.val i < Fin.val j := hij
  have h₂ : (fun x : Fin N => N - x.val) j < (fun x : Fin N => N - x.val) i := by
    dsimp
    omega
  by_cases he : 𝓒 {i} {j} L = L
  · exact Nat.add_lt_add_of_le_of_lt (shiftWeight_le h₁ L) (shiftWeight_lt h₂ (hchange he))
  exact Nat.add_lt_add_of_lt_of_le (shiftWeight_lt h₁ he) (shiftWeight_le h₂ R)

end KneserGrundy
