module

public import Joined.ArcRows
public import Joined.CompletionPaddingBudget
public import Joined.DenseBoundary
public import Joined.InitialSegmentRepair
public import Joined.LowComplementLinks
public import Joined.TargetCompletionDensities

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 1000000 in
open Classical in
/-- Complete natural-coordinate target rows after removing an initial
inside segment. The targets may already have had marked labels erased. -/
theorem regular_central_cover (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (D : Family a.n), Admissible a D →
        ∀ (h q k l trim : ℕ) (V U : Finset ℕ) (E : Finset (Finset ℕ × Finset ℕ)),
          0 < q → h+q = a.r → 0 < k → 0 < l →
          (∀ z ∈ V ∪ U, z < a.n) →
          V.card = q*k+trim → l ≤ U.card → U.card ≤ q*l →
          5*τ*(V.card : ℝ) ≤ (trim : ℝ)*k →
          (∀ X Y, (X,Y) ∈ E → X.card = k ∧ Y.card = l ∧ positionRow a.n (X ∪ Y) ∈ D) →
          (∀ X Y, (X,Y) ∈ E → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
            (insert y (X.erase x),Y) ∈ E) →
          (∀ X Y, (X,Y) ∈ E → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
            (X,insert y (Y.erase x)) ∈ E) →
          let S := V.powersetCard k ×ˢ U.powersetCard l
          density S (· ∉ E) ≤ τ →
          (∀ y ∈ U, a₀ ≤ density (S.filter (fun X => y ∈ X.2)) (· ∈ E)) →
          ∀ X Y : Fin h → Row a.n,
            (∀ i, X i ∈ D) →
            (∀ x : Fin a.n, (∃ i, x ∈ Y i) ∨ x.val ∈ V ∪ U) →
            trim+∑ i, (Y i \ X i).card < a.t →
            False := by
  classical
  obtain ⟨τ₀,hτ₀,H⟩ := repair_trimmed_padded_complement a₀ ha₀ (haHalf.trans_lt (by norm_num))
  let τ := min τ₀ (1/100000)
  have hτ : 0 < τ := lt_min hτ₀ (by norm_num)
  refine ⟨τ,hτ,min_le_right _ _,?_⟩
  intro a D hAd h q k l trim V U E hq hr hk hl hReal hV hUl hUu hBudget hSize hLeft hRight
    S hMissing hLinks X Y hAcc hCover hLoss
  let k₀ := k-1
  let l₀ := l-1
  have hk₀ : k₀+1 = k := by dsimp [k₀]; omega
  have hl₀ : l₀+1 = l := by dsimp [l₀]; omega
  have hkV : k ≤ V.card := (Nat.le_mul_of_pos_left _ hq).trans (by rw [hV]; exact Nat.le_add_right ..)
  let Bad := V.filter (fun x => density (S.filter (fun X => x ∈ X.1)) (· ∈ E) < 1/2)
  have hCount : (Bad.card : ℝ) ≤ 5*τ*((V.card : ℝ)/k) := by
    have H := product_left_low_link_count V U k₀ l (by rwa [hk₀]) hUl E τ
      ((min_le_right _ _).trans (by norm_num)) (by rwa [hk₀])
    have he : (k₀ : ℝ)+1 = k := by exact_mod_cast hk₀
    simpa only [hk₀,he] using H
  have hB : Bad.card ≤ trim := by
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    have H : (Bad.card : ℝ)*k ≤ 5*τ*V.card := by
      apply (le_div_iff₀ hK).mp
      rwa [mul_div_assoc]
    exact_mod_cast (le_of_mul_le_mul_right (H.trans hBudget) hK)
  have hTrim : trim ≤ V.card := by omega
  let V' := V \ discardInitial V trim
  obtain ⟨hVc,hVsep⟩ := kept_labels_after_initial_removal V trim hTrim
  have hV' : V'.card = q*(k₀+1) := by rw [hk₀,hVc,hV,Nat.add_sub_cancel]
  let P := outsideDummies a.n (q*l-U.card)
  have hUReal : ∀ z ∈ U, z < a.n := fun z hz => hReal z (mem_union_right _ hz)
  have hPad : (U ∪ P).card = q*(l₀+1) := by
    rw [hl₀,outside_dummies_cover_length a.n _ U hUReal,Nat.add_sub_of_le hUu]
  have hBadDown (x : ℕ) (hx : x ∈ Bad) (y : ℕ) (hy : y ∈ V) (hyx : y < x) : y ∈ Bad := by
    obtain ⟨hxV,hxB⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,(product_left_link_mono V U k l E hLeft
      (fun X Y h => (hSize X Y h).1) y x hy hxV hyx.le).trans_lt hxB⟩
  have hLV (x : ℕ) (hx : x ∈ V') : a₀ ≤ density (S.filter (fun X => x ∈ X.1)) (· ∈ E) := by
    apply haHalf.trans
    apply le_of_not_gt
    intro HH
    exact (mem_sdiff.mp hx).2 (discard_initial_covers_bad V Bad trim (filter_subset _ _) hB hTrim
      hBadDown (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,HH⟩))
  obtain ⟨A,B,hAB,hA,hB⟩ := H q k₀ l₀ V V' U U P E hq hV' hPad (by rwa [hl₀])
    sdiff_subset (Subset.refl _) hVsep (by simp)
    (outside_dummies_order a.n _ U hUReal) (fun X Y h => ((hSize X Y h).2.1).trans hl₀.symm)
    hLeft hRight (by rw [hk₀,hl₀]; exact hMissing.trans (min_le_left _ _))
    (by rwa [hk₀,hl₀]) (by rwa [hk₀,hl₀])
  let holes := positionRow a.n (discardInitial V trim)
  let rows : Fin (h+q) → Row a.n := Fin.addCases X (fun i => positionRow a.n (A i ∪ B i))
  have hRowsL (i : Fin h) : rows (Fin.castAdd q i) = X i := Fin.addCases_left ..
  have hRowsR (i : Fin q) : rows (Fin.natAdd h i) = positionRow a.n (A i ∪ B i) := Fin.addCases_right ..
  have hRows (i : Fin (h+q)) : rows i ∈ D := by
    refine Fin.addCases (motive := fun i => rows i ∈ D) ?_ ?_ i
    · intro i; rw [hRowsL]; exact hAcc i
    · intro i; rw [hRowsR]; exact (hSize _ _ (hAB i)).2.2
  apply completion_contradiction hAd hr rows Y holes hRows
  · intro x hx
    rcases hCover x with H | H
    · exact Or.inl H
    · apply Or.inr
      rcases mem_union.mp H with H | H
      · have hX : x.val ∈ V' := mem_sdiff.mpr ⟨H,fun h => hx (mem_positionRow.mpr h)⟩
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hA hX)
        exact ⟨i,by rw [hRowsR]; exact mem_positionRow.mpr (mem_union_left _ hi)⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hB H)
        exact ⟨i,by rw [hRowsR]; exact mem_positionRow.mpr (mem_union_right _ hi)⟩
  · have hh : holes.card = trim := by
      rw [positionRow_card,discard_initial_card V trim hTrim]
      exact fun z hz => hReal z (mem_union_left _ (discard_initial_subset _ _ hz))
    simpa only [hh,hRowsL] using hLoss

end WindowRanks
