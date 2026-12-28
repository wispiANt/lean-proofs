module

public import Joined.ComplementEncoding
public import Joined.CompletionPaddingBudget
public import Joined.DenseBoundary
public import Joined.LowComplementLinks
public import Joined.TargetCompletionDensities

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 1200000 in
open Classical in
/-- The short-target witnesses cannot exist for a shifted admissible
family when their missing-density and loss budgets meet the paper's
thresholds. -/
theorem complete_short_targets :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved h j s : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n),
        4000 ≤ a.r → a.r ≤ 100*a.t → 0 ≤ a.u →
        K ≤ a.d → 1000*h ≤ a.r → 2000*moved ≤ a.r →
        (4 : ℤ)*((a.t : ℤ)+a.u+moved) ≤ (a.r : ℤ)*((a.d-K : ℕ)+s) →
        1 ≤ s → s < K → 2*s ≤ K → j ≤ a.d-K →
        width a K + moved ≤ 2*a.r*K →
        2*a.r ≤ 1000*(h*j-(a.r-h)*s) →
        1000*(h*j-(a.r-h)*s) ≤ 3*a.r → Shifted D → Admissible a D →
        let b := shiftedSplit a K moved
        let k := K-s
        let l := b.g+s
        ∀ X Y : Fin h → RowPair b.m b.N,
          (∀ i, X i ∈ acceptedRankPairs b hm D (K+j) (b.g-j) ∧
            Y i ∈ productSlice b.m b.N (K+j) (b.g-j)) →
          (∀ i u, i ≠ u → PartDisjoint (Y i) (Y u)) →
          (∑ i, ((((Y i).1 \ (X i).1).card : ℝ) + (((Y i).2 \ (X i).2).card : ℝ))) ≤ (a.r : ℝ)/2000 →
          density ((productSlice b.m b.N k l).filter (PartDisjoint (pairTargetUnion Y)))
            (· ∉ acceptedRankPairs b hm D k l) ≤ τ →
          False := by
  classical
  obtain ⟨τ₀,hτ₀,hrepair⟩ := repair_trimmed_padded_complement (1/2) (by norm_num) (by norm_num)
  let τ := min τ₀ (1/100000)
  refine ⟨τ,lt_min hτ₀ (by norm_num),min_le_right _ _,?_⟩
  intro a K moved h j s D hm hr ht hu hK hh hmove hsmall hs hsk hsk2 hj hpop hZ₁ hZ₂ hShift hAd
  intro b k l X Y hXY hDis hLost hMissing
  have hmB : b.m ≤ a.n := hm
  let Z := pairTargetUnion Y
  let V := complementInside b hmB Z
  let U := complementOutside b hmB Z
  let E := complementAccepted b hmB Z D k l
  let S := V.powersetCard k ×ˢ U.powersetCard l
  let q := a.r-h
  let z := h*j-q*s
  let trim := a.t+moved-z
  have hE : density S (· ∉ E) ≤ τ := by
    change density ((complementInside b hmB Z).powersetCard k ×ˢ (complementOutside b hmB Z).powersetCard l)
      (· ∉ complementAccepted b hmB Z D k l) ≤ τ
    rw [complement_accepted_missing_eq]
    exact hMissing
  have hsize (A B : Finset ℕ) (hAB : (A,B) ∈ E) :
      A.card = k ∧ B.card = l ∧ positionRow a.n (A ∪ B) ∈ D := by
    obtain ⟨hprod,hD⟩ := mem_filter.mp hAB
    obtain ⟨hA,hB⟩ := mem_product.mp hprod
    exact ⟨(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2,hD⟩
  have hleft := complement_left_shift b hmB Z D hShift k l
  have hright := complement_right_shift b hmB Z D hShift k l
  obtain ⟨hZI,hZO⟩ := pairTargetUnion_card Y (fun i => (hXY i).2) hDis
  have hVC : V.card = b.m-h*(K+j) := (complement_inside_card b hmB Z).trans (by rw [hZI])
  have hUC : U.card = b.N-h*(b.g-j) := (complement_outside_card b hmB Z).trans (by rw [hZO])
  have hIC : h*(K+j) ≤ b.m := by rw [← hZI]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hOC : h*(b.g-j) ≤ b.N := by rw [← hZO]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hzRange : 1000*z ≤ 3*a.r := hZ₂
  have htrim : z ≤ a.t+moved := by omega
  have hq : 1 ≤ q := by unfold q; omega
  have hj' : j ≤ b.g := hj
  have hl₁ : 1 ≤ l := by dsimp [l]; omega
  have hk₁ : 1 ≤ k := by dsimp [k]; omega
  let k₀ := k-1
  let l₀ := l-1
  have hk₀ : k₀+1 = k := by omega
  have hl₀ : l₀+1 = l := by omega
  have hLost' : 2000 * (∑ i, (rankPairRow b hmB (Y i) \ rankPairRow b hmB (X i)).card) ≤ a.r := by
    have he : (∑ i, (((rankPairRow b hmB (Y i) \ rankPairRow b hmB (X i)).card : ℕ) : ℝ)) ≤
        (a.r : ℝ)/2000 := by
      simp_rw [rankPairRow_loss_size, Nat.cast_add]
      exact hLost
    rw [← Nat.cast_sum] at he
    rw [mul_comm]
    exact_mod_cast ((le_div_iff₀ (show (0 : ℝ) < 2000 by norm_num)).mp he)
  let loss := ∑ i, (rankPairRow b hmB (Y i) \ rankPairRow b hmB (X i)).card
  have hnum (n₁ n₂ : ℕ) (h₁ : 2000*n₁ ≤ a.r) (h₂ : 2000*n₂ ≤ a.r) :
      trim ≤ V.card ∧ n₁ ≤ trim ∧ V.card-trim = q*k ∧
      l ≤ U.card-n₂ ∧ U.card-n₂ ≤ q*l ∧ trim+n₂+loss < a.t := by
    have H := short_complement_padding_budget a K moved h j s hr ht hu hK hm hh hmove hsmall hs hsk hj
      (show h*(K+j) ≤ width a K+moved from hIC)
      (show h*(a.d-K-j) ≤ a.n-(width a K+moved) from hOC)
      hZ₁ hZ₂ n₁ n₂ loss h₁ h₂ hLost'
    rw [hVC,hUC]
    exact H
  obtain ⟨_,_,hVeq,hUcl,_,_⟩ := hnum 0 0 (by simp) (by simp)
  have hkV : k ≤ V.card := by
    have h := (Nat.le_mul_of_pos_left k hq).trans_eq hVeq.symm
    omega
  have hlU : l ≤ U.card := hUcl.trans (Nat.sub_le _ _)
  let bLeft := V.filter fun x => density (S.filter (fun X => x ∈ X.1)) (· ∈ E) < 1/2
  let bRight := U.filter fun x => density (S.filter (fun X => x ∈ X.2)) (· ∈ E) < 1/2
  have hτsmall : τ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  have hCount₁ : (bLeft.card : ℝ) ≤ 5*τ*((V.card : ℝ)/k) := by
    have H := product_left_low_link_count V U k₀ l (by rwa [hk₀]) hlU E τ hτsmall
      (by rwa [hk₀])
    have hkc : (k₀ : ℝ)+1 = k := by exact_mod_cast hk₀
    simpa only [hk₀,hkc] using H
  have hCount₂ : (bRight.card : ℝ) ≤ 5*τ*((U.card : ℝ)/l) := by
    have H := product_right_low_link_count V U k l₀ hkV (by rwa [hl₀]) E τ hτsmall
      (by rwa [hl₀])
    have hlc : (l₀ : ℝ)+1 = l := by exact_mod_cast hl₀
    simpa only [hl₀,hlc] using H
  have hVupper : V.card ≤ 4*a.r*k := by
    have hK₂ : K ≤ 2*k := by unfold k; omega
    calc
      _ ≤ b.m := by rw [hVC]; exact Nat.sub_le ..
      _ ≤ 2*a.r*K := hpop
      _ ≤ 2*a.r*(2*k) := Nat.mul_le_mul_left _ hK₂
      _ = _ := by ring
  have hUupper : U.card ≤ 4*a.r*l := by
    have hbound : b.N ≤ a.r*b.g := by
      have hgeom : (b.N : ℤ) = (a.r : ℤ)*b.g - ((a.t : ℤ)+a.u+moved) := by
        have h := (target_complement_lengths a K moved 0 0 0 (Nat.zero_le _) hK hm).2
        simpa [b] using h
      exact_mod_cast (show (b.N : ℤ) ≤ (a.r : ℤ)*b.g by linarith only [hgeom,hu,Int.natCast_nonneg a.t,Int.natCast_nonneg moved])
    calc
      _ ≤ b.N := by rw [hUC]; exact Nat.sub_le ..
      _ ≤ a.r*b.g := hbound
      _ ≤ a.r*l := Nat.mul_le_mul_left _ (by unfold l; omega)
      _ ≤ _ := by nlinarith
  have hCount (N p d : ℕ) (hp : 1 ≤ p) (hN : N ≤ 4*a.r*p)
      (hc : (d : ℝ) ≤ 5*τ*((N : ℝ)/p)) : 2000*d ≤ a.r := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
    have hτ' : 0 ≤ τ := (lt_min hτ₀ (by norm_num : (0 : ℝ) < 1/100000)).le
    have th : (N : ℝ)/p ≤ 4*a.r := (div_le_iff₀ hp').mpr (by exact_mod_cast hN)
    have ht := hc.trans (mul_le_mul_of_nonneg_left th (show 0 ≤ 5*τ by positivity))
    have hLast := mul_le_mul_of_nonneg_right (min_le_right τ₀ (1/100000)) (Nat.cast_nonneg (α := ℝ) a.r)
    exact_mod_cast (show (2000 : ℝ)*d ≤ a.r by nlinarith only [ht,hLast,Nat.cast_nonneg (α := ℝ) a.r])
  have hn₁ := hCount V.card k bLeft.card hk₁ hVupper hCount₁
  have hn₂ := hCount U.card l bRight.card hl₁ hUupper hCount₂
  obtain ⟨htrimV,hBLeft,hVI,hUlo,hUhi,hLast⟩ := hnum bLeft.card bRight.card hn₁ hn₂
  have hBRight : bRight.card ≤ U.card := card_filter_le _ _
  let V' := V \ discardInitial V trim
  let U' := U \ discardInitial U bRight.card
  obtain ⟨hVcard,hVsep⟩ := kept_labels_after_initial_removal V trim htrimV
  obtain ⟨hUcard,hUsep⟩ := kept_labels_after_initial_removal U bRight.card hBRight
  have hVcard' : V'.card = q*(k₀+1) := by rw [hk₀]; exact hVcard.trans hVI
  have hUlo' : l₀+1 ≤ U'.card := by rw [hl₀,hUcard]; exact hUlo
  let P := outsideDummies a.n (q*l-U'.card)
  have htop : ∀ x ∈ U', x < a.n := fun x hx =>
    (complement_outside_label b hmB Z x (mem_sdiff.mp hx).1).2
  have hP : ∀ x ∈ U', ∀ y ∈ P, x < y := outside_dummies_order a.n _ U' htop
  have hPU : (U' ∪ P).card = q*(l₀+1) := by
    rw [hl₀,outside_dummies_cover_length a.n _ U' htop, Nat.add_sub_of_le (by rw [hUcard]; exact hUhi)]
  have hleftDown (x : ℕ) (hx : x ∈ bLeft) (y : ℕ) (hy : y ∈ V) (hyx : y < x) :
      y ∈ bLeft := by
    obtain ⟨hxV,hxBad⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,(product_left_link_mono V U k l E hleft
      (fun A B h => (hsize A B h).1) y x hy hxV hyx.le).trans_lt hxBad⟩
  have hrightDown (x : ℕ) (hx : x ∈ bRight) (y : ℕ) (hy : y ∈ U) (hyx : y < x) :
      y ∈ bRight := by
    obtain ⟨hxU,hxBad⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,(product_right_link_mono V U k l E hright
      (fun A B h => (hsize A B h).2.1) y x hy hxU hyx.le).trans_lt hxBad⟩
  have hLL (x : ℕ) (hx : x ∈ V') :
      1/2 ≤ density (S.filter (fun X => x ∈ X.1)) (· ∈ E) := by
    apply le_of_not_gt
    intro H
    exact (mem_sdiff.mp hx).2 (discard_initial_covers_bad V bLeft trim (filter_subset _ _) hBLeft htrimV
      hleftDown (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,H⟩))
  have hLR (x : ℕ) (hx : x ∈ U') :
      1/2 ≤ density (S.filter (fun X => x ∈ X.2)) (· ∈ E) := by
    apply le_of_not_gt
    intro H
    exact (mem_sdiff.mp hx).2 (discard_initial_covers_bad U bRight bRight.card (filter_subset _ _) le_rfl
      hBRight hrightDown (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,H⟩))
  obtain ⟨A,B,hAB,hA,hB⟩ := hrepair q k₀ l₀ V V' U U' P E (by omega) hVcard' hPU hUlo'
    sdiff_subset sdiff_subset hVsep hUsep hP
    (fun X Y h => ((hsize X Y h).2.1).trans hl₀.symm)
    hleft hright (by rw [hk₀,hl₀]; exact hE.trans (min_le_left _ _))
    (by rwa [hk₀,hl₀]) (by rwa [hk₀,hl₀])
  let holes := positionRow a.n (discardInitial V trim ∪ discardInitial U bRight.card)
  let rows : Fin (h+q) → Row a.n :=
    Fin.addCases (fun i => rankPairRow b hmB (X i)) (fun i => positionRow a.n (A i ∪ B i))
  have hrows₁ (i : Fin h) : rows (Fin.castAdd q i) = rankPairRow b hmB (X i) := Fin.addCases_left ..
  have hrows₂ (i : Fin q) : rows (Fin.natAdd h i) = positionRow a.n (A i ∪ B i) := Fin.addCases_right ..
  have hAcc (i : Fin (h+q)) : rows i ∈ D := by
    refine Fin.addCases (motive := fun i => rows i ∈ D) ?_ ?_ i
    · intro j; rw [hrows₁]; exact (mem_filter.mp (hXY j).1).2
    · intro j; rw [hrows₂]; exact (hsize _ _ (hAB j)).2.2
  apply completion_contradiction hAd (show h+q = a.r by unfold q; omega) rows
    (fun i => rankPairRow b hmB (Y i)) holes hAcc
  · intro x hx
    by_cases H : x ∈ rankPairRow b hmB Z
    · rw [rankPairRow_union] at H
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp H
      exact Or.inl ⟨i,hi⟩
    · apply Or.inr
      have h := complement_covers_unused b hmB Z x H
      have hhole : x.val ∉ discardInitial V trim ∪ discardInitial U bRight.card :=
        fun he => hx (mem_positionRow.mpr he)
      rcases mem_union.mp h with h | h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hA (mem_sdiff.mpr ⟨h,fun h => hhole (mem_union_left _ h)⟩))
        exact ⟨i, by rw [hrows₂]; exact mem_positionRow.mpr (mem_union_left _ hi)⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hB (mem_sdiff.mpr ⟨h,fun h => hhole (mem_union_right _ h)⟩))
        exact ⟨i, by rw [hrows₂]; exact mem_positionRow.mpr (mem_union_right _ hi)⟩
  · have hHoles : holes.card ≤ trim+bRight.card := by
      rw [positionRow_card]
      · exact (card_union_le _ _).trans_eq (by rw [discard_initial_card V trim htrimV,
          discard_initial_card U bRight.card hBRight])
      · intro z hz
        rcases mem_union.mp hz with hv | hu
        · exact (complement_inside_label b hmB Z z (discard_initial_subset V trim hv)).trans_le hm
        · exact (complement_outside_label b hmB Z z (discard_initial_subset U bRight.card hu)).2
    simpa only [hrows₁] using (Nat.add_le_add_right hHoles loss).trans_lt hLast

end WindowRanks
