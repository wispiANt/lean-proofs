module

public import FixedProof.Close.Defs

@[expose] public section

/-!
# Lemma 1 (c): a common cut of a shifted feasible family
-/

open Finset

namespace LastClose

/-- **Lemma 1 (c)**, self-contained proof (does not import `Ma`/`LargeR`). -/
theorem common_cut {r t n d : ℕ} {F : Finset (Finset (Fin n))} (hc : Last.Sized d F)
    (hs : Last.Shifted F) (hf : Last.Feasible r t F) (ht : 1 ≤ t) (htn : t ≤ n) (hd : n ≤ r * d)
    (X : Fin r → Finset (Fin n)) (hX : ∀ i, X i ∈ F) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ ∑ i, (X i ∩ Last.inside n j).card + t ≤ j := by
  suffices H : ∀ m : ℕ, ∀ Y : Fin r → Finset (Fin n),
      (∀ i, Y i ∈ F) → n - (univ.biUnion Y).card ≤ m →
      ∃ j : ℕ, j ≤ n ∧ ∑ i, (Y i ∩ Last.inside n j).card + t ≤ j by
    obtain ⟨j, hjn, hj⟩ := H (n - (univ.biUnion X).card) X hX le_rfl
    have hj1 : 1 ≤ j := by omega
    have hjlt : j < n := by
      refine lt_of_le_of_ne hjn ?_
      rintro rfl
      have : ∀ i, X i ∩ Last.inside j j = X i := fun i => by ext y; simp [Last.inside]
      simp only [this, hc _ (hX _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hj
      omega
    exact ⟨j, hj1, hjlt, hj⟩
  intro m
  induction m with
  | zero =>
    intro Y hY hle
    have hfY := hf Y hY
    omega
  | succ m ih =>
    intro Y hY hle
    by_contra hno
    push Not at hno
    let miss : Finset (Fin n) := univ \ univ.biUnion Y
    have hmiss : t ≤ miss.card := by
      have hfY := hf Y hY
      rw [show miss.card = n - (univ.biUnion Y).card by
        simp [miss, card_sdiff_of_subset (subset_univ _)]]
      omega
    let L := miss.sort (· ≤ ·)
    have hLlen : L.length = miss.card := length_sort _
    let z : Fin n := L.get ⟨t - 1, by omega⟩
    have hz_miss : z ∈ miss := (mem_sort _).mp (List.get_mem L ⟨t - 1, by omega⟩)
    have hz_not : ∀ i, z ∉ Y i := by
      intro i hi
      exact (mem_sdiff.mp hz_miss).2 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
    let j : ℕ := z.val + 1
    have hjle : j ≤ n := z.2
    have hbad : j < ∑ i, (Y i ∩ Last.inside n j).card + t := hno j hjle
    let S0 : Finset (Fin n) := (range t).image fun k =>
      if hk : k < L.length then L.get ⟨k, hk⟩ else z
    have hS0_sub : S0 ⊆ miss ∩ Last.inside n j := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkt : k < t := mem_range.mp hk
      have hkl : k < L.length := by omega
      simp only [dite_eq_left hkl, mem_inter, Last.inside, mem_filter, mem_univ, true_and]
      refine ⟨(mem_sort _).mp (List.get_mem L _), ?_⟩
      have hmono : L.get ⟨k, hkl⟩ ≤ z := by
        have hsorted := pairwise_sort miss (· ≤ ·)
        have htl : t - 1 < L.length := by omega
        rcases eq_or_lt_of_le (show k ≤ t - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_get.mp hsorted ⟨k, hkl⟩ ⟨t - 1, htl⟩ (Fin.mk_lt_mk.mpr hlt)
      exact Nat.lt_succ_of_le hmono
    have hS0_card : S0.card = t := by
      have hnodup := sort_nodup miss (· ≤ ·)
      rw [card_image_of_injOn]
      · exact card_range t
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁ < L.length := by have := mem_range.mp hk₁; omega
        have h2 : k₂ < L.length := by have := mem_range.mp hk₂; omega
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hnodup) heq)
    have hmiss_j : t ≤ (miss ∩ Last.inside n j).card := hS0_card ▸ card_le_card hS0_sub
    let cov : Finset (Fin n) := univ.biUnion Y ∩ Last.inside n j
    have hsplit : cov.card + (miss ∩ Last.inside n j).card = j := by
      have hu : cov ∪ (miss ∩ Last.inside n j) = Last.inside n j := by
        ext x; simp only [mem_union, cov, miss, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd' : Disjoint cov (miss ∩ Last.inside n j) := by
        rw [disjoint_left]; intro x hx1 hx2
        exact (mem_sdiff.mp (mem_inter.mp hx2).1).2 (mem_inter.mp hx1).1
      rw [← card_union_of_disjoint hd', hu, card_inside hjle]
    have hsum_gt : cov.card < ∑ i, (Y i ∩ Last.inside n j).card := by omega
    have hrewrite : ∑ i, (Y i ∩ Last.inside n j).card =
        ∑ x ∈ cov, (univ.filter fun i : Fin r => x ∈ Y i).card := by
      have h1 : ∀ i : Fin r, (Y i ∩ Last.inside n j).card =
          ∑ x ∈ cov, if x ∈ Y i then (1 : ℕ) else 0 := by
        intro i
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp only [mem_filter, cov, mem_inter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨hx1, hx2⟩ => ⟨⟨⟨i, hx1⟩, hx2⟩, hx1⟩, fun ⟨⟨_, hx2⟩, hx1⟩ => ⟨hx1, hx2⟩⟩
      simp_rw [h1]; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hex : ∃ x ∈ cov, 2 ≤ (univ.filter fun i : Fin r => x ∈ Y i).card := by
      by_contra hall; push Not at hall
      have hle' : ∑ x ∈ cov, (univ.filter fun i : Fin r => x ∈ Y i).card ≤ cov.card := by
        calc _ ≤ ∑ _x ∈ cov, 1 := sum_le_sum fun x hx => Nat.lt_succ_iff.mp (hall x hx)
          _ = cov.card := by simp
      omega
    obtain ⟨x, hx_cov, hx_two⟩ := hex
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := one_lt_card.mp (lt_of_lt_of_le (by norm_num) hx_two)
    have hxi₁ : x ∈ Y i₁ := (mem_filter.mp hi₁).2
    have hxi₂ : x ∈ Y i₂ := (mem_filter.mp hi₂).2
    have hxj : x.val < j := (mem_filter.mp (mem_inter.mp hx_cov).2).2
    have hxz : x < z := by
      have hne_xz : x ≠ z := fun h => hz_not i₁ (h ▸ hxi₁)
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hxj) hne_xz
    -- Pick the smallest missed element y > x, so every element in (x, y) is covered
    obtain ⟨y, hy_mem, hy_min⟩ := exists_min_image (miss.filter fun w => x < w) id
      ⟨z, mem_filter.mpr ⟨hz_miss, hxz⟩⟩
    have hy_miss : y ∈ miss := (mem_filter.mp hy_mem).1
    have hxy : x < y := (mem_filter.mp hy_mem).2
    have hxy_val : x.val < y.val := hxy
    have hy_not : ∀ i, y ∉ Y i := fun i hi =>
      (mem_sdiff.mp hy_miss).2 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
    have hmid_cov : ∀ w : Fin n, x < w → w < y → w ∈ univ.biUnion Y := by
      intro w hxw hwy
      by_contra hnw
      have hwm : w ∈ miss.filter (fun u => x < u) :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hnw⟩, hxw⟩
      exact not_le_of_gt hwy (hy_min w hwm)
    let Y' : Fin r → Finset (Fin n) := Function.update Y i₁ (insert y ((Y i₁).erase x))
    have hY' : ∀ i, Y' i ∈ F := by
      intro i
      by_cases h : i = i₁
      · subst h; simp only [Y', Function.update_self]
        exact hs _ (hY i) x y hxy hxi₁ (hy_not i)
      · simp only [Y', Function.update_of_ne h]; exact hY i
    have hsub : insert y (univ.biUnion Y) ⊆ univ.biUnion Y' := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_biUnion.mpr ⟨i₁, mem_univ i₁, by simp [Y']⟩
      · obtain ⟨i, _, hwi⟩ := mem_biUnion.mp hw
        by_cases hi : i = i₁
        · subst hi
          by_cases hwx : w = x
          · subst hwx
            exact mem_biUnion.mpr ⟨i₂, mem_univ i₂, by simp [Y', hne.symm, hxi₂]⟩
          · exact mem_biUnion.mpr ⟨i, mem_univ i, by simp [Y', hwx, hwi]⟩
        · exact mem_biUnion.mpr ⟨i, mem_univ i, by simp [Y', hi, hwi]⟩
    have hy_nu : y ∉ univ.biUnion Y := (mem_sdiff.mp hy_miss).2
    have hcard_inc : (univ.biUnion Y).card + 1 ≤ (univ.biUnion Y').card := by
      have := card_le_card hsub
      rw [card_insert_of_notMem hy_nu] at this
      exact this
    obtain ⟨j', hj'le, hj'cut⟩ := ih Y' hY' (by omega)
    by_cases h1 : j' ≤ x.val
    · have heq_sum : ∑ i, (Y i ∩ Last.inside n j').card = ∑ i, (Y' i ∩ Last.inside n j').card := by
        refine sum_congr rfl fun i _ => congrArg Finset.card ?_
        by_cases hi : i = i₁
        · subst hi; ext w
          simp only [Y', Function.update_self, mem_inter, Last.inside, mem_filter, mem_univ,
            true_and, mem_insert, mem_erase]
          have hne_both : w.val < j' → w ≠ x ∧ w ≠ y := fun hw =>
            ⟨fun h => by have := congrArg Fin.val h; omega,
             fun h => by have := congrArg Fin.val h; omega⟩
          constructor <;> rintro ⟨hw1, hw2⟩
          · exact ⟨Or.inr ⟨(hne_both hw2).1, hw1⟩, hw2⟩
          · rcases hw1 with rfl | ⟨_, hw1'⟩
            · exact absurd rfl (hne_both hw2).2
            · exact ⟨hw1', hw2⟩
        · simp [Y', hi]
      exact (not_le_of_gt (hno j' hj'le)) (heq_sum ▸ hj'cut)
    · by_cases h2 : y.val < j'
      · have heq_sum : ∑ i, (Y i ∩ Last.inside n j').card = ∑ i, (Y' i ∩ Last.inside n j').card := by
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i = i₁
          · subst hi
            have hx_in : x ∈ Y i ∩ Last.inside n j' :=
              mem_inter.mpr ⟨hxi₁, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
            have he : Y' i ∩ Last.inside n j' = insert y ((Y i ∩ Last.inside n j').erase x) := by
              ext w
              simp only [Y', Function.update_self, mem_inter, Last.inside, mem_filter, mem_univ,
                true_and, mem_insert, mem_erase]
              constructor
              · rintro ⟨rfl | ⟨hne', hw⟩, hlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hne', hw, hlt⟩
              · rintro (rfl | ⟨hne', hw, hlt⟩)
                · exact ⟨Or.inl rfl, h2⟩
                · exact ⟨Or.inr ⟨hne', hw⟩, hlt⟩
            rw [he, card_insert_of_notMem (fun h =>
              hy_not i (mem_inter.mp (mem_of_mem_erase h)).1),
              card_erase_of_mem hx_in]
            have := card_pos.mpr ⟨x, hx_in⟩
            omega
          · simp [Y', hi]
        exact (not_le_of_gt (hno j' hj'le)) (heq_sum ▸ hj'cut)
      · -- x.val < j' ≤ y.val: cut extends back to x.val!
        have hsum_drop : ∑ i, (Y i ∩ Last.inside n j').card = ∑ i, (Y' i ∩ Last.inside n j').card + 1 := by
          have hi₁_drop : (Y i₁ ∩ Last.inside n j').card = (Y' i₁ ∩ Last.inside n j').card + 1 := by
            have hx_in : x ∈ Y i₁ ∩ Last.inside n j' :=
              mem_inter.mpr ⟨hxi₁, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
            have he : Y' i₁ ∩ Last.inside n j' = (Y i₁ ∩ Last.inside n j').erase x := by
              ext w
              simp only [Y', Function.update_self, mem_inter, Last.inside, mem_filter, mem_univ,
                true_and, mem_insert, mem_erase]
              constructor
              · rintro ⟨rfl | ⟨hne', hw⟩, hlt⟩
                · omega
                · exact ⟨hne', hw, hlt⟩
              · rintro ⟨hne', hw, hlt⟩
                exact ⟨Or.inr ⟨hne', hw⟩, hlt⟩
            rw [he, card_erase_of_mem hx_in]
            have := card_pos.mpr ⟨x, hx_in⟩
            omega
          have hother : ∀ i, i ≠ i₁ → (Y i ∩ Last.inside n j').card = (Y' i ∩ Last.inside n j').card :=
            fun i hi => by simp [Y', hi]
          have := add_sum_erase univ (fun i => (Y i ∩ Last.inside n j').card) (mem_univ i₁)
          have := add_sum_erase univ (fun i => (Y' i ∩ Last.inside n j').card) (mem_univ i₁)
          have heq_rest : ∑ i ∈ univ.erase i₁, (Y i ∩ Last.inside n j').card =
              ∑ i ∈ univ.erase i₁, (Y' i ∩ Last.inside n j').card :=
            sum_congr rfl fun i hi => hother i (ne_of_mem_erase hi)
          omega
        -- Elements in W := inside n j' \ inside n x.val have card j' - x.val, and x has multiplicity ≥ 2
        let W : Finset (Fin n) := Last.inside n j' \ Last.inside n x.val
        have hW_card : W.card = j' - x.val := by
          have hsubW : Last.inside n x.val ⊆ Last.inside n j' := fun w hw => by
            simp only [Last.inside, mem_filter, mem_univ, true_and] at hw ⊢; omega
          rw [card_sdiff_of_subset hsubW, card_inside hj'le, card_inside (by omega)]
        have hW_sum : W.card + 1 ≤ ∑ i, (Y i ∩ W).card := by
          have hrw : ∑ i, (Y i ∩ W).card = ∑ w ∈ W, (univ.filter fun i : Fin r => w ∈ Y i).card := by
            have h1' : ∀ i : Fin r, (Y i ∩ W).card = ∑ w ∈ W, if w ∈ Y i then (1 : ℕ) else 0 := fun i => by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp; tauto
            simp_rw [h1']; rw [sum_comm]
            exact sum_congr rfl fun w _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          rw [hrw]
          have hxW : x ∈ W := by
            simp only [W, mem_sdiff, Last.inside, mem_filter, mem_univ, true_and]; omega
          have hge1 : ∀ w ∈ W, 1 ≤ (univ.filter fun i : Fin r => w ∈ Y i).card := by
            intro w hw
            simp only [W, mem_sdiff, Last.inside, mem_filter, mem_univ, true_and] at hw
            by_cases hwx : w = x
            · subst hwx; omega
            · have hxw : x < w := lt_of_le_of_ne (not_lt.mp hw.2) (Ne.symm hwx)
              have hwy : w < y := by change w.val < y.val; omega
              obtain ⟨i, _, hwi⟩ := mem_biUnion.mp (hmid_cov w hxw hwy)
              exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hwi⟩⟩
          have hsplitW := add_sum_erase W (fun w => (univ.filter fun i : Fin r => w ∈ Y i).card) hxW
          have hrest : (W.erase x).card ≤ ∑ w ∈ W.erase x, (univ.filter fun i : Fin r => w ∈ Y i).card := by
            calc (W.erase x).card = ∑ _w ∈ W.erase x, 1 := by simp
              _ ≤ _ := sum_le_sum fun w hw => hge1 w (mem_of_mem_erase hw)
          have hcex := card_erase_of_mem hxW
          have := card_pos.mpr ⟨x, hxW⟩
          omega
        have hsum_split : ∑ i, (Y i ∩ Last.inside n j').card =
            ∑ i, (Y i ∩ Last.inside n x.val).card + ∑ i, (Y i ∩ W).card := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          have hu : (Y i ∩ Last.inside n x.val) ∪ (Y i ∩ W) = Y i ∩ Last.inside n j' := by
            ext w; simp only [mem_union, mem_inter, W, mem_sdiff, Last.inside, mem_filter, mem_univ,
              true_and]; constructor
            · rintro (⟨h1', h2'⟩ | ⟨h1', h2', _⟩) <;> exact ⟨h1', by omega⟩
            · rintro ⟨h1', h2'⟩; by_cases hlt : w.val < x.val
              · exact Or.inl ⟨h1', hlt⟩
              · exact Or.inr ⟨h1', h2', hlt⟩
          have hd' : Disjoint (Y i ∩ Last.inside n x.val) (Y i ∩ W) := by
            rw [disjoint_left]; intro w hw1 hw2
            exact (mem_sdiff.mp (mem_inter.mp hw2).2).2 (mem_inter.mp hw1).2
          rw [← card_union_of_disjoint hd', hu]
        exact (not_le_of_gt (hno x.val (by omega))) (by omega)

end LastClose
