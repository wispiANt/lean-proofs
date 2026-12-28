module

public import Joined.ComplementEncoding
public import Joined.CompleteShortTargets
public import Joined.CompletionPaddingBudget
public import Joined.DenseBoundary
public import Joined.LowComplementLinks
public import Joined.TargetCompletionDensities

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 1200000 in
open Classical in
/-- Central rows complete prescribed targets. The outside target parts can
lose marks before partitioning. Their only size requirement is that the
surviving outside ground set fits the remaining rows after padding. -/
theorem complete_central_targets (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved h trim : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        let b := shiftedSplit a K moved
        let q := a.r-h
        ∀ X Y : Fin h → RowPair b.m b.N,
          0 < q → 0 < K → 0 < b.g →
          (∀ i, rankPairRow b hm (X i) ∈ D) →
          let Z := pairTargetUnion Y
          let V := complementInside b hm Z
          let U := complementOutside b hm Z
          let E := complementAccepted b hm Z D K b.g
          let S := V.powersetCard K ×ˢ U.powersetCard b.g
          V.card = q*K+trim → b.g ≤ U.card → U.card ≤ q*b.g →
          40*τ*(V.card : ℝ) ≤ (trim : ℝ)*K →
          density S (· ∉ E) ≤ τ →
          (∀ y ∈ U, a₀ ≤ density (S.filter fun X => y ∈ X.2) (· ∈ E)) →
          trim+(∑ i, (rankPairRow b hm (Y i) \ rankPairRow b hm (X i)).card) < a.t →
          False := by
  classical
  obtain ⟨τ₀,hτ₀,hrepair⟩ := repair_trimmed_padded_complement a₀ ha₀
    (haHalf.trans_lt (by norm_num))
  let τ := min τ₀ (1/100000)
  refine ⟨τ,lt_min hτ₀ (by norm_num),min_le_right _ _,?_⟩
  intro a K moved h trim D hm hShift hAd b q X Y hq hk₁ hl₁ hAccX
    Z V U E S hVC hlU hUhi hbudget hE hLR hLast
  let k := K
  let l := b.g
  have hr : h+q = a.r := by dsimp [q]; omega
  have htrimV : trim ≤ V.card := by omega
  have hkV : k ≤ V.card := (Nat.le_mul_of_pos_left K hq).trans (by omega)
  let k₀ := k-1
  let l₀ := l-1
  have hk₀ : k₀+1 = k := by dsimp [k,k₀]; omega
  have hl₀ : l₀+1 = l := by dsimp [l,l₀]; omega
  let loss := ∑ i, (rankPairRow b hm (Y i) \ rankPairRow b hm (X i)).card
  have hsize (A B : Finset ℕ) (hAB : (A,B) ∈ E) :
      A.card = k ∧ B.card = l ∧ positionRow a.n (A ∪ B) ∈ D := by
    obtain ⟨hprod,hD⟩ := mem_filter.mp hAB
    obtain ⟨hA,hB⟩ := mem_product.mp hprod
    exact ⟨(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2,hD⟩
  have hleft := complement_left_shift b hm Z D hShift k l
  have hright := complement_right_shift b hm Z D hShift k l
  let bLeft := V.filter fun x => density (S.filter (fun X => x ∈ X.1)) (· ∈ E) < 1/2
  have hτsmall : τ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  have hCount : (bLeft.card : ℝ) ≤ 5*τ*((V.card : ℝ)/k) := by
    have H := product_left_low_link_count V U k₀ l (by rwa [hk₀]) hlU E τ hτsmall
      (by rwa [hk₀])
    have hkc : (k₀ : ℝ)+1 = k := by exact_mod_cast hk₀
    simpa only [hk₀,hkc] using H
  have hBLeft : bLeft.card ≤ trim := by
    have hk : (0 : ℝ) < k := by exact_mod_cast hk₁
    have H : (bLeft.card : ℝ)*k ≤ 5*τ*(V.card : ℝ) := by
      apply (le_div_iff₀ hk).mp
      simpa only [mul_div_assoc] using hCount
    have hnon : 0 ≤ τ*(V.card : ℝ) := mul_nonneg (lt_min hτ₀ (by norm_num : (0:ℝ) < 1/100000)).le
      (Nat.cast_nonneg _)
    exact_mod_cast (le_of_mul_le_mul_right (show (bLeft.card : ℝ)*k ≤ (trim : ℝ)*k by
      dsimp [k] at *
      nlinarith only [H, hnon, hbudget]) hk)
  let V' := V \ discardInitial V trim
  obtain ⟨hVcard,hVsep⟩ := kept_labels_after_initial_removal V trim htrimV
  have hVcard' : V'.card = q*(k₀+1) := by rw [hk₀,hVcard,hVC]; simp [k]
  have hUlo' : l₀+1 ≤ U.card := by rwa [hl₀]
  let P := outsideDummies a.n (q*l-U.card)
  have htop : ∀ x ∈ U, x < a.n := fun x hx =>
    (complement_outside_label b hm Z x hx).2
  have hP : ∀ x ∈ U, ∀ y ∈ P, x < y := outside_dummies_order a.n _ U htop
  have hPU : (U ∪ P).card = q*(l₀+1) := by
    rw [hl₀,outside_dummies_cover_length a.n _ U htop, Nat.add_sub_of_le hUhi]
  have hleftDown (x : ℕ) (hx : x ∈ bLeft) (y : ℕ) (hy : y ∈ V) (hyx : y < x) :
      y ∈ bLeft := by
    obtain ⟨hxV,hxBad⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,(product_left_link_mono V U k l E hleft
      (fun A B h => (hsize A B h).1) y x hy hxV hyx.le).trans_lt hxBad⟩
  have hLL (x : ℕ) (hx : x ∈ V') :
      a₀ ≤ density (S.filter (fun X => x ∈ X.1)) (· ∈ E) := by
    apply haHalf.trans
    apply le_of_not_gt
    intro H
    exact (mem_sdiff.mp hx).2 (discard_initial_covers_bad V bLeft trim (filter_subset _ _) hBLeft htrimV
      hleftDown (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,H⟩))
  obtain ⟨A,B,hAB,hA,hB⟩ := hrepair q k₀ l₀ V V' U U P E (by omega) hVcard' hPU hUlo'
    sdiff_subset (Subset.refl _) hVsep (by simp) hP
    (fun X Y h => ((hsize X Y h).2.1).trans hl₀.symm)
    hleft hright (by rw [hk₀,hl₀]; exact hE.trans (min_le_left _ _))
    (by rwa [hk₀,hl₀]) (by rwa [hk₀,hl₀])
  let holes := positionRow a.n (discardInitial V trim)
  let rows : Fin (h+q) → Row a.n :=
    Fin.addCases (fun i => rankPairRow b hm (X i)) (fun i => positionRow a.n (A i ∪ B i))
  have hrows₁ (i : Fin h) : rows (Fin.castAdd q i) = rankPairRow b hm (X i) := Fin.addCases_left ..
  have hrows₂ (i : Fin q) : rows (Fin.natAdd h i) = positionRow a.n (A i ∪ B i) := Fin.addCases_right ..
  have hAcc (i : Fin (h+q)) : rows i ∈ D := by
    refine Fin.addCases (motive := fun i => rows i ∈ D) ?_ ?_ i
    · intro j; rw [hrows₁]; exact hAccX j
    · intro j; rw [hrows₂]; exact (hsize _ _ (hAB j)).2.2
  apply completion_contradiction hAd hr rows
    (fun i => rankPairRow b hm (Y i)) holes hAcc
  · intro x hx
    by_cases H : x ∈ rankPairRow b hm Z
    · change x ∈ rankPairRow b hm (pairTargetUnion Y) at H
      rw [rankPairRow_union b (show b.m ≤ a.n from hm) Y] at H
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp H
      exact Or.inl ⟨i,hi⟩
    · apply Or.inr
      have h := complement_covers_unused b hm Z x H
      have hhole : x.val ∉ discardInitial V trim :=
        fun he => hx (mem_positionRow.mpr he)
      rcases mem_union.mp h with h | h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hA (mem_sdiff.mpr ⟨h,hhole⟩))
        exact ⟨i, by rw [hrows₂]; exact mem_positionRow.mpr (mem_union_left _ hi)⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hB h)
        exact ⟨i, by rw [hrows₂]; exact mem_positionRow.mpr (mem_union_right _ hi)⟩
  · have hHoles : holes.card = trim := by
      rw [positionRow_card,discard_initial_card V trim htrimV]
      intro z hz
      exact (complement_inside_label b hm Z z (discard_initial_subset V trim hz)).trans_le hm
    simpa only [hrows₁,hHoles] using hLast

end WindowRanks
