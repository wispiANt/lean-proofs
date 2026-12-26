module

public import FranklWangUniform.Endpoint
public import FranklWangUniform.Pivots

@[expose] public section

namespace FranklWangUniform.TailData

open Finset

variable {p : EndpointParameters} (T : TailData p)
variable {x c A B : Finset (Fin p.n)} {v : Fin p.n}

theorem first_lt_second : T.first < T.second := Nat.zero_lt_one

theorem first_ne_second : T.first ≠ T.second := T.first_lt_second.ne

@[simp] theorem mem_tail : v ∈ T.tail ↔ v ≠ T.first ∧ v ≠ T.second := by
  simp [tail]

theorem second_lt_of_mem_tail (hv : v ∈ T.tail) : T.second < v := by
  obtain ⟨h0, h1⟩ := T.mem_tail.mp hv
  change 1 < v.val
  have h0' : v.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : v.val ≠ 1 := fun h => h1 (Fin.ext h)
  omega

@[simp] theorem tail_card : T.tail.card = p.n - 2 := by
  simp [tail, card_sdiff_of_subset, T.first_ne_second]

theorem mem_legal_iff :
    A ∈ T.legal ↔ ∃ B ∈ T.H, B ⊆ T.tail ∧ B.card = p.d ∧ A ⊆ B := by
  simp only [legal, mem_biUnion, mem_inter, mem_powersetCard, mem_powerset]
  aesop

theorem legal_down (hA : A ∈ T.legal) (hBA : B ⊆ A) : B ∈ T.legal := by
  obtain ⟨C, hC, ht, hc, ha⟩ := T.mem_legal_iff.mp hA
  exact T.mem_legal_iff.mpr ⟨C, hC, ht, hc, hBA.trans ha⟩

theorem single_extension_legal (hx : x ∈ T.single) (hv : v ∈ T.tail \ x) :
    insert v x ∈ T.legal := by
  obtain ⟨hxLayer, hxH⟩ := mem_filter.mp hx
  obtain ⟨hxTail, hxCard⟩ := mem_powersetCard.mp hxLayer
  obtain ⟨hvT, hvX⟩ := mem_sdiff.mp hv
  have hsecond : T.second ∉ x := fun h => (T.mem_tail.mp (hxTail h)).2 rfl
  have hvs := T.second_lt_of_mem_tail hvT
  have hH := T.shifted (insert T.second x) hxH T.second v hvs (mem_insert_self _ _)
    (by simp [hvs.ne.symm, hvX])
  rw [erase_insert hsecond] at hH
  refine T.mem_legal_iff.mpr ⟨_, hH, insert_subset hvT hxTail, ?_, Subset.rfl⟩
  exact mem_layer.mp (T.uniform hH)

theorem double_extension_single (hc : c ∈ T.double) (hv : v ∈ T.tail \ c) :
    insert v c ∈ T.single := by
  obtain ⟨hcLayer, hcH⟩ := mem_filter.mp hc
  obtain ⟨hcTail, hcCard⟩ := mem_powersetCard.mp hcLayer
  obtain ⟨hvT, hvC⟩ := mem_sdiff.mp hv
  have hvss := T.second_lt_of_mem_tail hvT
  have hvfs := T.first_lt_second.trans hvss
  have hf : T.first ∉ insert T.second c := by
    simp only [mem_insert, not_or]
    exact ⟨T.first_ne_second, fun h => (T.mem_tail.mp (hcTail h)).1 rfl⟩
  have hh := T.shifted _ hcH T.first v hvfs (mem_insert_self _ _)
    (by simp [hvfs.ne.symm, hvss.ne.symm, hvC])
  rw [erase_insert hf, insert_comm v T.second] at hh
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨insert_subset hvT hcTail, ?_⟩, hh⟩
  rw [card_insert_of_notMem hvC, hcCard]
  have := p.two_le_d
  omega

theorem active_card (hx : x ∈ T.single) : (T.tail \ x).card = p.q := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
  rw [card_sdiff_of_subset hs, T.tail_card, hc]
  change p.q + p.d + 1 - 2 - (p.d - 1) = p.q
  have := p.two_le_d
  omega

/-- The cover obstruction at the heart of the missing-set count. -/
theorem active_no_cover (hx : x ∈ T.single) (hA : A ∈ T.legal) (hB : B ∈ T.legal) :
    ¬ T.tail \ x ⊆ A ∪ B := by
  obtain ⟨A', hA', _, _, hAA'⟩ := T.mem_legal_iff.mp hA
  obtain ⟨B', hB', _, _, hBB'⟩ := T.mem_legal_iff.mp hB
  have h := T.unionBound A' hA' B' hB' (insert T.second x) (mem_filter.mp hx).2
  intro hCover
  have hsub : insert T.second T.tail ⊆ A' ∪ B' ∪ insert T.second x := by
    apply insert_subset (mem_union_right _ (mem_insert_self _ _))
    intro i hi
    by_cases hx' : i ∈ x
    · exact mem_union_right _ (mem_insert_of_mem hx')
    · exact mem_union_left _ ((union_subset_union hAA' hBB') (hCover (mem_sdiff.mpr ⟨hi, hx'⟩)))
  have hs := card_le_card hsub
  have hn : T.second ∉ T.tail := fun h => (T.mem_tail.mp h).2 rfl
  rw [card_insert_of_notMem hn, T.tail_card] at hs
  omega

theorem active_complements_increasing (_hx : x ∈ T.single) :
    IncreasingOn (T.tail \ x) (T.legalComplements (T.tail \ x)) := by
  intro A hA B hB hAB
  refine mem_filter.mpr ⟨mem_powerset.mpr hB, ?_⟩
  exact T.legal_down (mem_filter.mp hA).2 (fun i hi => by
    obtain ⟨hiQ, hiB⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hiQ, fun h => hiB (hAB h)⟩)

theorem active_complements_intersect (hx : x ∈ T.single) :
    PairwiseIntersecting 1 (T.legalComplements (T.tail \ x)) := by
  intro A hA B hB
  apply card_pos.mpr
  by_contra! hempty
  apply T.active_no_cover hx (mem_filter.mp hA).2 (mem_filter.mp hB).2
  intro i hi
  by_cases ha : i ∈ A
  · have hb : i ∉ B := fun h => by
      have hi' := mem_inter.mpr ⟨ha, h⟩
      rw [hempty] at hi'
      exact notMem_empty _ hi'
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi, hb⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, ha⟩)


theorem penalty_sum :
    (∑ j ∈ penaltyRanks p, penalty p j) = (p.d - 1 : ℕ) / (p.l : ℚ) - 1 := by
  let f (j : ℕ) : ℚ := -((p.d - 1 : ℕ) : ℚ) / ((j - 1 : ℕ) : ℚ)
  have hld : p.l + 1 ≤ p.d := p.l_lt_d
  calc
    _ = ∑ j ∈ Ico (p.l + 1) p.d, (f (j + 1) - f j) := by
      apply sum_congr rfl
      intro j hj
      have hj' := (mem_Ico.mp hj).1
      have hl := p.one_le_l
      have h0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have h1 : ((j - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j - 1 ≠ 0)
      simp only [penalty, f, Nat.add_sub_cancel]
      have hsub : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
        exact Nat.cast_sub (by omega)
      rw [hsub] at h1 ⊢
      field_simp
      ring
    _ = f p.d - f (p.l + 1) := by
      rw [sum_Ico_eq_sub _ hld, sum_range_sub, sum_range_sub]
      ring
    _ = _ := by
      have hd : ((p.d - 1 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (by have := p.two_le_d; omega : p.d - 1 ≠ 0)
      simp only [f, Nat.add_sub_cancel, neg_div, div_self hd]
      ring

/-- One may apply the local estimate directly to all legal complements.
The cover obstruction gives intersection even above the target rank. -/
theorem localScore_eq_two_sub_phi :
    localScore p (T.tail \ x) (T.legalComplements (T.tail \ x)) = 2 - T.phi (T.tail \ x) := by
  unfold localScore phi
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, penalty_sum]
  ring

theorem active_surplus_nonneg (localBound : LocalScoreBound) (hx : x ∈ T.single) :
    2 * p.d / (p.q : ℚ) ≤ T.phi (T.tail \ x) := by
  have hCard := T.active_card hx
  have hSub : T.legalComplements (T.tail \ x) ⊆ (T.tail \ x).powerset := filter_subset _ _
  have h := (localBound p _ _ hCard hSub (T.active_complements_intersect hx)
    (T.active_complements_increasing hx)).1
  rw [T.localScore_eq_two_sub_phi] at h
  have hq : (0 : ℚ) < p.q := by
    exact_mod_cast (show 0 < p.q from by unfold EndpointParameters.q; have := p.two_le_d; omega)
  have he : (p.q : ℚ) = p.d + p.l := by simp [EndpointParameters.q]
  apply (div_le_iff₀ hq).mpr
  have hh := (le_div_iff₀ hq).mp h
  nlinarith only [he, hh]


theorem pure_legal_section :
    T.tail.powersetCard p.d ∩ T.legal = T.H ∩ T.tail.powersetCard p.d := by
  ext A
  constructor
  · intro h
    obtain ⟨hm, hl⟩ := mem_inter.mp h
    obtain ⟨B, hB, _, hBd, hAB⟩ := T.mem_legal_iff.mp hl
    have hAd := (mem_powersetCard.mp hm).2
    have he := eq_of_subset_of_card_le hAB (by omega)
    exact mem_inter.mpr ⟨he ▸ hB, hm⟩
  · intro h
    obtain ⟨hA, hm⟩ := mem_inter.mp h
    obtain ⟨ht, hAd⟩ := mem_powersetCard.mp hm
    exact mem_inter.mpr ⟨hm, T.mem_legal_iff.mpr ⟨A, hA, ht, hAd, Subset.rfl⟩⟩

theorem pure_card :
    (T.H ∩ T.tail.powersetCard p.d).card + (T.forbidden p.d).card =
      (p.n - 2).choose p.d := by
  have he : T.tail.powersetCard p.d \ (T.tail.powersetCard p.d ∩ T.legal) =
      T.forbidden p.d := by rw [Finset.sdiff_inter_self_left, forbidden]
  have h := card_sdiff_add_card_eq_card
    (inter_subset_left : T.tail.powersetCard p.d ∩ T.legal ⊆ T.tail.powersetCard p.d)
  rw [he, T.pure_legal_section, card_powersetCard, T.tail_card] at h
  omega


theorem active_complements_shifted :
    ShiftedIn (T.tail \ x) (T.legalComplements (T.tail \ x)) := by
  intro A hA i hi j hj hij hia
  let Q := T.tail \ x
  have hi' : i ∈ Q \ A := mem_sdiff.mpr ⟨hi, hia⟩
  have hAT : A ⊆ Q := mem_powerset.mp (mem_filter.mp hA).1
  have hjQ := hAT hj
  obtain ⟨B, hB, hBT, hBd, hAB⟩ := T.mem_legal_iff.mp (mem_filter.mp hA).2
  have hiB := hAB hi'
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (erase_subset _ _ |>.trans hAT)), ?_⟩
  have hsub : Q \ insert i (A.erase j) ⊆ insert j (B.erase i) := by
    intro v hv
    obtain ⟨hvQ, hnv⟩ := mem_sdiff.mp hv
    by_cases he : v = j
    · exact mem_insert.mpr (Or.inl he)
    · have h : v ∉ A := fun h => hnv (mem_insert_of_mem (mem_erase.mpr ⟨he, h⟩))
      have hvB := hAB (mem_sdiff.mpr ⟨hvQ, h⟩)
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hnv (he ▸ mem_insert_self _ _), hvB⟩)
  by_cases hjB : j ∈ B
  · exact T.mem_legal_iff.mpr ⟨B, hB, hBT, hBd, hsub.trans (insert_subset hjB (erase_subset _ _))⟩
  · have hs := T.shifted B hB i j hij hiB hjB
    exact T.mem_legal_iff.mpr ⟨_, hs,
      insert_subset (mem_sdiff.mp hjQ).1 ((erase_subset _ _).trans hBT),
      mem_layer.mp (T.uniform hs), hsub⟩

end FranklWangUniform.TailData
