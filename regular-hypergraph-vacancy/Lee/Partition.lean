module

public import Lee.Prune

public section

namespace Lee
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β] {H K : Finset (Finset α)} {z : ℝ}

omit [DecidableEq α] in
lemma Z_mono (hz : 0 ≤ z) (h : H ⊆ K) : Z H z ≤ Z K z := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun M _ _ => pow_nonneg hz _)
  intro M hm
  obtain ⟨ha,hb⟩ := mem_matchings.mp hm
  exact mem_matchings.mpr ⟨ha.trans h,hb⟩

omit [DecidableEq α] in
lemma one_le_Z (H : Finset (Finset α)) (hz : 0 ≤ z) : 1 ≤ Z H z := by
  have hm : matchings (∅ : Finset (Finset α)) = {∅} := by ext; simp [mem_matchings]; aesop
  simpa [Z, hm] using Z_mono hz (empty_subset H)

lemma Z_union (H K : Finset (Finset α)) (hz : 0 ≤ z) :
    Z (H ∪ K) z ≤ Z H z * Z K z := by
  let f := fun M : Finset (Finset α) => (M ∩ H, M \ H)
  have he : ∀ M, (f M).1 ∪ (f M).2 = M := fun M => by ext; simp [f]; tauto
  unfold Z
  rw [sum_mul_sum, ← sum_product']
  apply sum_le_sum_of_injOn f
  · intro M _ N _ h
    rw [← he M, ← he N, h]
  · intro p hp
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_matchings.mp hm
    exact mem_product.mpr ⟨mem_matchings.mpr ⟨inter_subset_right,
      hb.mono (coe_subset.mpr inter_subset_left)⟩, mem_matchings.mpr
      ⟨fun e he => (mem_union.mp (ha (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2,
      hb.mono (coe_subset.mpr sdiff_subset)⟩⟩
  · intro M _
    have hd : Disjoint (f M).1 (f M).2 := disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 (mem_inter.mp h).2
    rw [← pow_add, ← card_union_of_disjoint hd, he]
  · exact fun p _ _ => mul_nonneg (pow_nonneg hz _) (pow_nonneg hz _)

omit [DecidableEq α] in
lemma Z_copies (H : Finset (Finset α)) {f : α → β} (hf : Function.Injective f)
    (hz : 0 ≤ z) : Z (H.image (image f)) z ≤ Z H z := by
  have hs : matchings (H.image (image f)) ⊆ (matchings H).image (image (image f)) := by
    intro M hm
    obtain ⟨ha,hb⟩ := mem_matchings.mp hm
    obtain ⟨P,hp,rfl⟩ := subset_image_iff.mp ha
    refine mem_image.mpr ⟨P,mem_matchings.mpr ⟨hp,?_⟩,rfl⟩
    intro e he b hb' h
    have hd := hb (mem_image_of_mem (image f) he) (mem_image_of_mem (image f) hb')
      (mt (fun heq => image_injective hf heq) h)
    exact disjoint_left.mpr fun v hv hv' =>
      disjoint_left.mp hd (mem_image_of_mem f hv) (mem_image_of_mem f hv')
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs
    (f := fun M => z^M.card) (fun _ _ _ => by positivity)) ?_
  rw [sum_image (image_injective (image_injective hf)).injOn]
  simp only [card_image_of_injective _ (image_injective hf), Z, le_refl]

lemma Z_blocks (S : Finset β) (F : β → Finset (Finset α)) {c : ℝ} (hc : 0 ≤ c)
    (hz : 0 ≤ z) (h : ∀ i ∈ S, Z (F i) z ≤ c) : Z (S.biUnion F) z ≤ c^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have hm : matchings (∅ : Finset (Finset α)) = {∅} := by ext; simp [mem_matchings]; aesop
    simp [Z, hm]
  | @insert i S hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, pow_succ']
    exact (Z_union _ _ hz).trans (mul_le_mul (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))) (zero_le_one.trans (one_le_Z _ hz)) hc)

lemma Z_star (H : Finset (Finset α)) (v : α) (hz : 0 ≤ z) :
    Z (H.filter (v ∈ ·)) z ≤ 1 + deg H v * z := by
  let S := H.filter (v ∈ ·)
  have hs : matchings S ⊆ insert ∅ (S.image fun e => ({e} : Finset (Finset α))) := by
    intro M hm
    obtain ⟨ha,hb⟩ := mem_matchings.mp hm
    by_cases h : M.Nonempty
    · obtain ⟨e,he⟩ := h
      refine mem_insert_of_mem (mem_image.mpr ⟨e, ha he, ?_⟩)
      ext b
      rw [mem_singleton]
      refine ⟨by rintro rfl; exact he, fun h' => ?_⟩
      by_contra hn
      exact disjoint_left.mp (hb h' he hn) (mem_filter.mp (ha h')).2 (mem_filter.mp (ha he)).2
    · simp [not_nonempty_iff_eq_empty.mp h]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs
    (f := fun M => z^M.card) (fun _ _ _ => by positivity)) ?_
  rw [sum_insert (by simp), sum_image (by intro a _ b _ h; simpa using h)]
  simp [S, deg]

end Lee
