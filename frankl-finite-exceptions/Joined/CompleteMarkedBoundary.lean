module

public import Joined.CentralCover
public import Joined.MarkedRankLinks
public import Joined.NaturalRankReference

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

set_option maxHeartbeats 1100000 in
open Classical in
/-- Erased-mark targets of rank one can be restored after completing
their central complement. At most t−1 labels are left uncovered. -/
theorem complete_marked_boundary (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved z : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        0 < K → 0 < a.d-K → z ≤ 1 → moved+1 < a.r →
        1 ≤ a.t → 0 ≤ a.u → (moved+1)*(1+z) ≤ a.t+moved →
        let b := shiftedSplit a K moved
        let h := moved+1
        let Z₀ : RowPair b.m b.N := (∅,∅)
        let V₀ := complementInside b hm Z₀
        let U₀ := complementOutside b hm Z₀
        let F₀ := naturalRankFamily a V₀ U₀ D (K+1) (b.g-1)
        ∀ M ⊆ U₀, ∀ X Y : Fin h → Finset ℕ,
          (∀ i, (X i,Y i) ∈ markedProjection V₀ U₀ M (K+1) (b.g-1) z F₀) →
          (∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) →
          let V := V₀ \ univ.biUnion X
          let U := U₀ \ univ.biUnion Y
          let E := naturalRankFamily a V U D K b.g
          let S := V.powersetCard K ×ˢ U.powersetCard b.g
          b.g ≤ U.card → 5*τ*(b.m : ℝ) ≤ ((a.t-1 : ℕ) : ℝ)*K →
          density S (· ∉ E) ≤ τ →
          ∀ w ∈ U, (∀ y ∈ U, w ≤ y) → a₀ ≤ density (S.filter (fun X => w ∈ X.2)) (· ∈ E) →
          False := by
  classical
  obtain ⟨τ,hτ,hτsmall,HC⟩ := regular_central_cover a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved z D hm hD hAd hK hg hz hhr ht hu hd
    b h Z₀ V₀ U₀ F₀ M hM X Y hXY hDis V U E S hUlo hBad hMiss w hw hMin hLink
  have hmB : b.m ≤ a.n := hm
  have hVk (i : Fin h) : (X i).card = K+1 :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp (hXY i)).1).1).2
  have hUl (i : Fin h) : (Y i).card = b.g-1-z :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp (hXY i)).1).2).2
  have hXsub (i : Fin h) : X i ⊆ V₀ :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp (hXY i)).1).1).1
  have hYsub (i : Fin h) : Y i ⊆ U₀ :=
    ((mem_powersetCard.mp (mem_product.mp (mem_filter.mp (hXY i)).1).2).1).trans sdiff_subset
  have hXs : univ.biUnion X ⊆ V₀ := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hXsub i hi
  have hYs : univ.biUnion Y ⊆ U₀ := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact hYsub i hi
  have hXV : (univ.biUnion X).card = h*(K+1) := by
    rw [card_biUnion (fun i _ j _ hij => (hDis i j hij).1),sum_congr rfl (fun i _ => hVk i)]
    simp [nsmul_eq_mul]
  have hYU : (univ.biUnion Y).card = h*(b.g-1-z) := by
    rw [card_biUnion (fun i _ j _ hij => (hDis i j hij).2),sum_congr rfl (fun i _ => hUl i)]
    simp [nsmul_eq_mul]
  have hV₀ : V₀.card = b.m := by
    rw [show V₀ = complementInside b hmB Z₀ from rfl,complement_inside_card]
    simp [Z₀]
  have hU₀ : U₀.card = b.N := by
    rw [show U₀ = complementOutside b hmB Z₀ from rfl,complement_outside_card]
    simp [Z₀]
  have hV : V.card = (a.r-h)*K+(a.t-1) := by
    rw [show V = V₀ \ univ.biUnion X from rfl,card_sdiff_of_subset hXs,hXV,hV₀]
    change a.t+a.r*K+moved - h*(K+1) = _
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have H := Nat.mul_le_mul_right K hhr.le
    have Hh : h = moved+1 := rfl
    have Hhk : (moved+1)*K = h*K := rfl
    omega
  have hUhi : U.card ≤ (a.r-h)*b.g := by
    have hN : (b.N : ℤ) = (a.r : ℤ)*b.g-((a.t : ℤ)+a.u+moved) := by
      have H := (target_complement_lengths a K moved 0 0 0 (Nat.zero_le _) (show K ≤ a.d by
        have H : 0 < a.d-K := hg
        omega) hm).2
      simpa [b] using H
    have hYu := (card_le_card hYs).trans_eq hU₀
    rw [hYU] at hYu
    have hr' : (h : ℤ) ≤ a.r := by exact_mod_cast hhr.le
    have hB : (h : ℤ)*(1+z) ≤ (a.t : ℤ)+moved := by exact_mod_cast hd
    have hT : (h : ℤ)*((b.g-1-z : ℕ) : ℤ) ≥ (h : ℤ)*(b.g-1-z : ℤ) := by
      have H₁ : (b.g : ℤ)-1 ≤ (b.g-1 : ℕ) := by
        rw [Nat.cast_sub (show 1 ≤ b.g from hg)]
        norm_num
      have H₂ : ((b.g-1 : ℕ) : ℤ)-z ≤ (b.g-1-z : ℕ) := by
        by_cases hz : z ≤ b.g-1
        · rw [Nat.cast_sub hz]
        · have H : ((b.g-1 : ℕ) : ℤ) ≤ z := by exact_mod_cast not_le.mp hz |>.le
          omega
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith only [H₁,H₂]
    have H : (U.card : ℤ) ≤ ((a.r-h : ℕ) : ℤ)*b.g := by
      rw [show U = U₀ \ univ.biUnion Y from rfl,card_sdiff_of_subset hYs,hYU,hU₀,Nat.cast_sub hYu,
        Nat.cast_mul,Nat.cast_sub hhr.le,hN]
      nlinarith only [hT,hB,hu]
    exact_mod_cast H
  have hVmem (x : ℕ) (hx : x ∈ V) : x < b.m :=
    complement_inside_label b hmB Z₀ x ((mem_sdiff.mp hx).1)
  have hUmem (x : ℕ) (hx : x ∈ U) : b.m ≤ x ∧ x < a.n :=
    complement_outside_label b hmB Z₀ x ((mem_sdiff.mp hx).1)
  have hReal (x : ℕ) (hx : x ∈ V ∪ U) : x < a.n := by
    rcases mem_union.mp hx with hx | hx
    · exact (hVmem x hx).trans_le hmB
    · exact (hUmem x hx).2
  have hFLeft := natural_rank_left_shift b.m hmB V U hVmem hUmem D hD K b.g
  have hFRight := natural_rank_right_shift b.m V U hVmem hUmem D hD K b.g
  have hSize (A B : Finset ℕ) (hAB : (A,B) ∈ E) :
      A.card = K ∧ B.card = b.g ∧ positionRow a.n (A ∪ B) ∈ D := by
    obtain ⟨hprod,hD⟩ := mem_filter.mp hAB
    exact ⟨(mem_powersetCard.mp (mem_product.mp hprod).1).2,
      (mem_powersetCard.mp (mem_product.mp hprod).2).2,hD⟩
  have hLinkAll (y : ℕ) (hy : y ∈ U) : a₀ ≤ density (S.filter (fun X => y ∈ X.2)) (· ∈ E) :=
    hLink.trans (product_right_link_mono V U K b.g E hFRight
      (fun X Y h => (hSize X Y h).2.1) w y hw hy (hMin y hy))
  have hBudget : 5*τ*(V.card : ℝ) ≤ ((a.t-1 : ℕ) : ℝ)*K :=
    (mul_le_mul_of_nonneg_left (show (V.card : ℝ) ≤ b.m by
      rw [show V = V₀ \ univ.biUnion X from rfl,card_sdiff_of_subset hXs,hV₀]
      exact_mod_cast Nat.sub_le _ _) (by positivity)).trans hBad
  have hMarks (i : Fin h) : ∃ L ∈ M.powersetCard z, (X i,Y i ∪ L) ∈ F₀ :=
    (mem_filter.mp (hXY i)).2
  choose L hL hAcc using hMarks
  let A (i : Fin h) := positionRow a.n (X i ∪ (Y i ∪ L i))
  let B (i : Fin h) := positionRow a.n (X i ∪ Y i)
  have hPass (i : Fin h) : A i ∈ D := (mem_filter.mp (hAcc i)).2
  have hNoLoss (i : Fin h) : B i \ A i = ∅ := by
    apply sdiff_eq_empty_iff_subset.mpr
    intro z hz
    apply mem_positionRow.mpr
    rcases mem_union.mp (mem_positionRow.mp hz) with hx | hy
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_union_left _ hy)
  refine HC a D hAd h (a.r-h) K b.g (a.t-1) V U E (by omega)
    (by omega) hK hg hReal hV hUlo hUhi hBudget hSize hFLeft hFRight hMiss hLinkAll A B hPass ?_ ?_
  · intro x
    have hx := complement_covers_unused b hmB Z₀ x (by simp [Z₀,rankPairRow])
    change x.val ∈ V₀ ∪ U₀ at hx
    rcases mem_union.mp hx with hx | hx
    · by_cases HH : x.val ∈ univ.biUnion X
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp HH
        exact Or.inl ⟨i,mem_positionRow.mpr (mem_union_left _ hi)⟩
      · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hx,HH⟩))
    · by_cases HH : x.val ∈ univ.biUnion Y
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp HH
        exact Or.inl ⟨i,mem_positionRow.mpr (mem_union_right _ hi)⟩
      · exact Or.inr (mem_union_right _ (mem_sdiff.mpr ⟨hx,HH⟩))
  · simp only [hNoLoss,card_empty,sum_const_zero,Nat.add_zero]
    omega

end WindowRanks
