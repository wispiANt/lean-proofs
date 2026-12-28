module

public import Joined.PaddingDensities
public import Joined.PartLinkAverages
public import Joined.TargetRepair

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem density_product_indicator {Ω Λ : Type*} (S : Finset Ω) (T : Finset Λ)
    (p : Ω × Λ → Prop) [DecidablePred p] :
    density (S ×ˢ T) p =
      (∑ x ∈ S, (∑ y ∈ T, if p (x,y) then (1 : ℝ) else 0) / T.card) / S.card := by
  simp only [density, card_product, Nat.cast_mul, ← sum_div, div_div]
  rw [mul_comm (T.card : ℝ)]
  have hsum := sum_product S T (fun z => if p z then (1 : ℝ) else 0)
  rw [← hsum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem tagged_product_left {Ω Λ : Type*} (S : Finset Ω) (T : Finset Λ)
    (p : Ω → Prop) [DecidablePred p] :
    (S ×ˢ T).filter (fun X => p X.1) = (S.filter p) ×ˢ T := by
  ext X
  simp only [mem_filter, mem_product]
  tauto

private theorem tagged_product_right {Ω Λ : Type*} (S : Finset Ω) (T : Finset Λ)
    (p : Λ → Prop) [DecidablePred p] :
    (S ×ˢ T).filter (fun X => p X.2) = S ×ˢ (T.filter p) := by
  ext X
  simp only [mem_filter, mem_product]
  tauto

private theorem tagged_card_eq {U : Finset ℕ} {l : ℕ} {z : ℕ} (hz : z ∈ U) :
    ((U.powersetCard (l+1)).filter fun Y => z ∈ Y).card = (U.erase z).card.choose l := by
  rw [tagged_powersetCard U l hz, card_image_of_injOn, card_powersetCard]
  intro A hA B hB h
  have ha : z ∉ A := fun h => (mem_erase.mp ((mem_powersetCard.mp hA).1 h)).1 rfl
  have hb : z ∉ B := fun h => (mem_erase.mp ((mem_powersetCard.mp hB).1 h)).1 rfl
  simpa only [erase_insert ha, erase_insert hb] using congrArg (fun X => X.erase z) h

open Classical in
private theorem uniform_padding_improves {D : Finset (Finset ℕ × Finset ℕ)} {U P : Finset ℕ}
    (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (l : ℕ) (hl : l ≤ U.card) (hsize : ∀ X Y, (X, Y) ∈ D → Y.card = l)
    (I : Finset (Finset ℕ)) :
    density (I ×ˢ U.powersetCard l) (· ∈ D) ≤
      density (I ×ˢ (U ∪ P).powersetCard l) (fun X => paddingAccepts D U X.1 X.2) := by
  classical
  rw [density_product_indicator, density_product_indicator]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X _
  simpa only [sliceAvg, card_powersetCard, paddedOutsideTest] using
    padding_average_lower D U P X hP hs l hl hsize

open Classical in
private theorem real_tag_padding_improves {D : Finset (Finset ℕ × Finset ℕ)} {U P : Finset ℕ}
    (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (l : ℕ) (hl : l+1 ≤ U.card) (hsize : ∀ X Y, (X, Y) ∈ D → Y.card = l+1)
    (I : Finset (Finset ℕ)) {z : ℕ} (hz : z ∈ U) :
    density ((I ×ˢ U.powersetCard (l+1)).filter fun X => z ∈ X.2) (· ∈ D) ≤
      density ((I ×ˢ (U ∪ P).powersetCard (l+1)).filter fun X => z ∈ X.2)
        (fun X => paddingAccepts D U X.1 X.2) := by
  classical
  have hz' : z ∈ U ∪ P := mem_union_left _ hz
  rw [tagged_product_right I (U.powersetCard (l+1)) (fun Y => z ∈ Y),
    tagged_product_right I ((U ∪ P).powersetCard (l+1)) (fun Y => z ∈ Y),
    density_product_indicator, density_product_indicator]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X _
  rw [tagged_powersetCard_sum U l hz, tagged_powersetCard_sum (U ∪ P) l hz',
    tagged_card_eq hz, tagged_card_eq hz']
  simpa only [sliceAvg, paddedOutsideTest] using padding_link_lower D U P X hP hs l hl hsize hz

open Classical in
/-- A tagged slice in the padded part has increasing acceptance as the tag
moves right. The swap bijection fixes rows containing both tags. -/
theorem padded_outside_link_mono {D : Finset (Finset ℕ × Finset ℕ)} {U P : Finset ℕ}
    (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (I : Finset (Finset ℕ)) (l : ℕ) (x y : ℕ)
    (hx : x ∈ U ∪ P) (hy : y ∈ U ∪ P) (hxy : x < y) :
    density ((I ×ˢ (U ∪ P).powersetCard l).filter fun X => x ∈ X.2)
        (fun X => paddingAccepts D U X.1 X.2) ≤
      density ((I ×ˢ (U ∪ P).powersetCard l).filter fun X => y ∈ X.2)
        (fun X => paddingAccepts D U X.1 X.2) := by
  classical
  let swap := (Equiv.swap x y).toEmbedding
  let S := I ×ˢ (U ∪ P).powersetCard l
  let X := S.filter fun X => x ∈ X.2
  let Y := S.filter fun X => y ∈ X.2
  let e : Finset ℕ × Finset ℕ ↪ Finset ℕ × Finset ℕ :=
    ⟨fun A => (A.1,A.2.map swap), fun A B h =>
      have h₁ := congrArg (Prod.fst : Finset ℕ × Finset ℕ → Finset ℕ) h
      have h₂ := congrArg (Prod.snd : Finset ℕ × Finset ℕ → Finset ℕ) h
      Prod.ext h₁ (map_injective swap h₂)⟩
  have ham (z : ℕ) (hz : z ∈ U ∪ P) : swap z ∈ U ∪ P := by
    by_cases hz₁ : z = x
    · simpa [swap, hz₁] using hy
    by_cases hz₂ : z = y
    · simpa [swap, hz₂] using hx
    simpa [swap, Equiv.swap_apply_of_ne_of_ne hz₁ hz₂] using hz
  have hmaps {A : Finset ℕ × Finset ℕ} (hA : A ∈ S) : e A ∈ S := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hA
    refine mem_product.mpr ⟨h₁, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact ham _ ((mem_powersetCard.mp h₂).1 ha)
    · exact (card_map swap).trans (mem_powersetCard.mp h₂).2
  have hxy' (A : Finset ℕ × Finset ℕ) : y ∈ (e A).2 ↔ x ∈ A.2 := by
    change y ∈ A.2.map ((Equiv.swap x y).toEmbedding) ↔ x ∈ A.2
    rw [mem_map_equiv]
    simp
  have hmap : X.map e = Y := by
    ext A
    constructor
    · rintro h
      obtain ⟨B,hB,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨hmaps (mem_filter.mp hB).1, (hxy' B).mpr (mem_filter.mp hB).2⟩
    · intro h
      have hinvol : e (e A) = A := by
        refine Prod.ext ?_ ?_
        · rfl
        · change (A.2.map swap).map swap = A.2
          ext z
          simp [swap, mem_map_equiv]
      have hb : x ∈ (e A).2 := (hxy' (e A)).mp (by rw [hinvol]; exact (mem_filter.mp h).2)
      exact mem_map.mpr ⟨e A, mem_filter.mpr ⟨hmaps (mem_filter.mp h).1,hb⟩,hinvol⟩
  have hpass {A : Finset ℕ × Finset ℕ} (hA : A ∈ X)
      (h : paddingAccepts D U A.1 A.2) : paddingAccepts D U (e A).1 (e A).2 := by
    have hxA := (mem_filter.mp hA).2
    have hsA := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hA).1).2).1
    by_cases hyA : y ∈ A.2
    · have he : A.2.map swap = A.2 := by
        ext z
        rw [show swap = (Equiv.swap x y).toEmbedding from rfl, mem_map_equiv]
        by_cases hz : z = x
        · simp [hz, hxA, hyA]
        by_cases hz' : z = y
        · simp [hz', hxA, hyA]
        simp [Equiv.swap_apply_of_ne_of_ne hz hz']
      change paddingAccepts D U A.1 (A.2.map swap)
      rwa [he]
    · have he : A.2.map swap = insert y (A.2.erase x) := by
        ext z
        rw [show swap = (Equiv.swap x y).toEmbedding from rfl, mem_map_equiv]
        by_cases hz : z = x
        · simp [hz, hxA, hyA, hxy.ne]
        by_cases hz' : z = y
        · simp [hz', hxA, hyA]
        simp [Equiv.swap_apply_of_ne_of_ne hz hz', hz, hz']
      change paddingAccepts D U A.1 (A.2.map swap)
      rw [he]
      exact padding_outside_shift D U P hP hs hsA h hxA hyA hxy
  have hc : Y.card = X.card := by rw [← hmap, card_map]
  unfold density
  rw [hc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [← card_map e (s := X.filter (fun A => paddingAccepts D U A.1 A.2))]
  apply card_le_card
  intro A ha
  obtain ⟨B,hB,rfl⟩ := mem_map.mp ha
  obtain ⟨hb,hp⟩ := mem_filter.mp hB
  have heB : e B ∈ Y := by
    rw [← hmap]
    exact mem_map_of_mem e hb
  change e B ∈ Y.filter (fun A => paddingAccepts D U A.1 A.2)
  exact mem_filter.mpr ⟨heB, hpass hb hp⟩

/-- A shifted real family with small missing density and adequate links
covers both surviving ground sets after padding to the exact partition
lengths. The padded witnesses can be returned as real accepted rows. -/
theorem repair_padded_complement (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (h k l : ℕ) (V U P : Finset ℕ) (D : Finset (Finset ℕ × Finset ℕ)),
        0 < h → V.card = h*k → (U ∪ P).card = h*(l+1) → l+1 ≤ U.card →
        (∀ x ∈ U, ∀ y ∈ P, x < y) →
        (∀ X Y, (X,Y) ∈ D → Y.card = l+1) →
        (∀ X Y, (X,Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
          (insert y (X.erase x),Y) ∈ D) →
        (∀ X Y, (X,Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
          (X,insert y (Y.erase x)) ∈ D) →
        let S := V.powersetCard k ×ˢ U.powersetCard (l+1)
        density S (· ∉ D) ≤ τ₀ →
        (∀ y ∈ V, a₀ ≤ density (S.filter fun X => y ∈ X.1) (· ∈ D)) →
        (∀ y ∈ U, a₀ ≤ density (S.filter fun X => y ∈ X.2) (· ∈ D)) →
        ∃ X Y : Fin h → Finset ℕ,
          (∀ i, (X i,Y i) ∈ D) ∧ V ⊆ univ.biUnion X ∧ U ⊆ univ.biUnion Y := by
  classical
  obtain ⟨τ₀, hτ₀, hr⟩ := repair_ordered_complement a₀ ha₀ ha₁
  refine ⟨τ₀,hτ₀,?_⟩
  intro h k l V U P D hh hV hUP hU hP hsize hleft hright S hm hl₁ hl₂
  let T := V.powersetCard k ×ˢ (U ∪ P).powersetCard (l+1)
  let A := T.filter fun X => paddingAccepts D U X.1 X.2
  have htest {Q : Finset (Finset ℕ × Finset ℕ)} (hQ : Q ⊆ T) :
      density Q (· ∈ A) = density Q (fun X => paddingAccepts D U X.1 X.2) := by
    unfold density
    have he : Q.filter (· ∈ A) = Q.filter (fun X => paddingAccepts D U X.1 X.2) := by
      ext X
      simp only [mem_filter]
      exact and_congr_right fun hX => by simp [A, hQ hX]
    rw [he]
  have htest_neg {Q : Finset (Finset ℕ × Finset ℕ)} (hQ : Q.Nonempty)
      (F : Finset (Finset ℕ × Finset ℕ)) :
      density Q (· ∉ F) = 1 - density Q (· ∈ F) := by
    have hh : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
    have he := card_sdiff_add_card_inter Q F
    have hc : ((Q \ F).card : ℝ) + ((Q ∩ F).card : ℝ) = Q.card := by exact_mod_cast he
    unfold density
    rw [filter_notMem_eq_sdiff, filter_mem_eq_inter]
    apply (div_eq_iff hh.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hh.ne']
    linarith only [hc]
  have hVk : k ≤ V.card := by rw [hV]; exact Nat.le_mul_of_pos_left _ hh
  have hS : S.Nonempty := (powersetCard_nonempty.mpr hVk).product (powersetCard_nonempty.mpr hU)
  have hT : T.Nonempty :=
    (powersetCard_nonempty.mpr hVk).product
      (powersetCard_nonempty.mpr (hU.trans (card_le_card subset_union_left)))
  have hm' : density T (· ∉ A) ≤ τ₀ := by
    rw [htest_neg hT, htest subset_rfl]
    rw [htest_neg hS] at hm
    have he := uniform_padding_improves hP hright (l+1) hU hsize (V.powersetCard k)
    change density S (· ∈ D) ≤ density T (fun X => paddingAccepts D U X.1 X.2) at he
    linarith only [he, hm]
  have hl₁' (y : ℕ) (hy : y ∈ V) : a₀ ≤ density (T.filter fun X => y ∈ X.1) (· ∈ A) := by
    rw [htest (filter_subset _ _)]
    have h := hl₁ y hy
    change a₀ ≤ density (((V.powersetCard k ×ˢ U.powersetCard (l+1))).filter fun X => y ∈ X.1)
      (· ∈ D) at h
    change a₀ ≤ density (((V.powersetCard k ×ˢ (U ∪ P).powersetCard (l+1))).filter fun X => y ∈ X.1) _
    rw [tagged_product_left (V.powersetCard k) (U.powersetCard (l+1)) (fun X => y ∈ X)] at h
    rw [tagged_product_left (V.powersetCard k) ((U ∪ P).powersetCard (l+1)) (fun X => y ∈ X)]
    exact h.trans (uniform_padding_improves hP hright (l+1) hU hsize
      ((V.powersetCard k).filter (fun X => y ∈ X)))
  have hlReal (y : ℕ) (hy : y ∈ U) :
      a₀ ≤ density (T.filter fun X => y ∈ X.2) (fun X => paddingAccepts D U X.1 X.2) :=
    (hl₂ y hy).trans (real_tag_padding_improves hP hright l hU hsize (V.powersetCard k) hy)
  have hl₂' (y : ℕ) (hy : y ∈ U ∪ P) : a₀ ≤ density (T.filter fun X => y ∈ X.2) (· ∈ A) := by
    rw [htest (filter_subset _ _)]
    rcases mem_union.mp hy with hy | hy'
    · exact hlReal y hy
    · have hUne : U.Nonempty := card_pos.mp ((Nat.zero_lt_succ l).trans_le hU)
      obtain ⟨z,hz⟩ := hUne
      exact (hlReal z hz).trans (padded_outside_link_mono hP hright (V.powersetCard k)
        (l+1) z y (mem_union_left _ hz) hy (hP z hz y hy'))
  have hleft' (X : Finset ℕ × Finset ℕ) (hX : X ∈ A) (x : ℕ) (hx : x ∈ X.1)
      (y : ℕ) (hy : y ∈ V) (hy' : y ∉ X.1) (hxy : x < y) :
      (insert y (X.1.erase x),X.2) ∈ A := by
    obtain ⟨hXT,hpass⟩ := mem_filter.mp hX
    obtain ⟨hV',hU'⟩ := mem_product.mp hXT
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hV'
    have hc : (insert y (X.1.erase x)).card = k := by
      rw [card_insert_of_notMem (fun h => hy' (mem_erase.mp h).2), card_erase_add_one hx, hcard]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hy ((erase_subset _ _).trans hsub),hc⟩,hU'⟩,
      padding_inside_shift D U V hleft hpass hx hy hy' hxy⟩
  have hright' (X : Finset ℕ × Finset ℕ) (hX : X ∈ A) (x : ℕ) (hx : x ∈ X.2)
      (y : ℕ) (hy : y ∈ U ∪ P) (hy' : y ∉ X.2) (hxy : x < y) :
      (X.1,insert y (X.2.erase x)) ∈ A := by
    obtain ⟨hXT,hpass⟩ := mem_filter.mp hX
    obtain ⟨hV',hU'⟩ := mem_product.mp hXT
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU'
    have hc : (insert y (X.2.erase x)).card = l+1 := by
      rw [card_insert_of_notMem (fun h => hy' (mem_erase.mp h).2), card_erase_add_one hx, hcard]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hV',mem_powersetCard.mpr
      ⟨insert_subset hy ((erase_subset _ _).trans hsub),hc⟩⟩,
      padding_outside_shift D U P hP hright hsub hpass hx hy' hxy⟩
  obtain ⟨X,hX,_,hcover₁,hcover₂⟩ :=
    hr h k (l+1) V (U ∪ P) A hh hV hUP hleft' hright' hm' hl₁' hl₂'
  obtain ⟨Z,hZ,hVZ,hUZ⟩ := lift_padded_partition D V U (fun i => (X i).1) (fun i => (X i).2)
    (fun i => (mem_filter.mp (hX i).2).2) (by rw [hcover₁]) (by rw [hcover₂]; exact subset_union_left)
  exact ⟨(fun i => (X i).1), Z, hZ, hVZ, hUZ⟩

end WindowRanks
