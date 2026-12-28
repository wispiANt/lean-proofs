module

public import Joined.BoundaryGreedyTargets
public import Joined.BoundaryRankOneGeometry
public import Joined.CompleteMarkedBoundary
public import Joined.NaturalRankMissing

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

set_option maxHeartbeats 1400000 in
open Classical in
theorem rank_one_marked_trial (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved z : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        0 < K → z+1 < a.d-K → z ≤ 1 → moved+1 < a.r →
        1 ≤ a.t → 0 ≤ a.u → (moved+1)*(1+z) ≤ a.t+moved →
        let b := shiftedSplit a K moved
        let h := moved+1
        let k := K+1
        let l := b.g-1-z
        let Z₀ : RowPair b.m b.N := (∅,∅)
        let V₀ := complementInside b hm Z₀
        let U₀ := complementOutside b hm Z₀
        let F₀ := naturalRankFamily a V₀ U₀ D k (b.g-1)
        ∀ M ⊆ U₀, let W₀ := U₀ \ M
        let E := markedProjection V₀ U₀ M k (b.g-1) z F₀
        ∀ (x y w : ℕ) (s Δ ρ : ℝ),
          x ∈ V₀ → y ∈ W₀ → w ∈ W₀ →
          (∀ u ∈ V₀, u ≤ x) → (∀ u ∈ W₀, u ≤ y) → (∀ u ∈ U₀, w ≤ u) →
          2 ≤ s → 0 < Δ → Δ ≤ 1 → 0 < ρ → 3*Δ/s ≤ ρ/4 →
          (s+2)*max k K+3+(h : ℝ)*k ≤ V₀.card →
          (s+2)*max l b.g+3+(h : ℝ)*l ≤ W₀.card →
          (M.card : ℝ)/s ≤ min (τ/2) a₀ →
          5*τ*(b.m : ℝ) ≤ ((a.t-1 : ℕ) : ℝ)*K →
          let F (X Y : Finset ℕ) : ℝ := if (X,Y) ∈ E then 1 else 0
          let G (X Y : Finset ℕ) : ℝ := if positionRow a.n (X ∪ Y) ∉ D then 1 else 0
          let err := 16/(s*Real.sqrt ρ)
          ρ+(h : ℝ)*(32*Real.sqrt (Real.sqrt Δ)/s+64/s^2) ≤ partitionMean V₀ W₀ k l F →
          (Δ = 1 ∨ boundaryTestMean V₀ W₀ k l F (.left x)+(h : ℝ)*err ≤ Δ) →
          (Δ = 1 ∨ boundaryTestMean V₀ W₀ k l F (.right y)+(h : ℝ)*err ≤ Δ) →
          partitionMean V₀ W₀ K b.g G+(h : ℝ)*err ≤ τ/2 →
          boundaryTestMean V₀ W₀ K b.g G (.right w)+(h : ℝ)*err ≤ 1-2*a₀ →
          False := by
  classical
  obtain ⟨τ,hτ,hτsmall,HC⟩ := complete_marked_boundary a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved z D hm hD hAd hK hg hz hhr ht hu hsum
    b h k l Z₀ V₀ U₀ F₀ M hM W₀ E x y w s Δ ρ hx hy hw hXmax hYmax hWmin hs hΔ hΔ₁ hρ
    hGuard hV₀ hW₀ hMarks hTrim F G err hInit hX hY hG hW
  have hmB : b.m ≤ a.n := hm
  have hVm (x : ℕ) (hx : x ∈ V₀) : x < b.m := complement_inside_label b hmB Z₀ x hx
  have hUm (x : ℕ) (hx : x ∈ U₀) : b.m ≤ x ∧ x < a.n := complement_outside_label b hmB Z₀ x hx
  have hSize (X Y : Finset ℕ) (hXY : (X,Y) ∈ E) : X.card = k ∧ Y.card = l :=
    ⟨(mem_powersetCard.mp (mem_product.mp (mem_filter.mp hXY).1).1).2,
      (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hXY).1).2).2⟩
  obtain ⟨hLeft,hRight⟩ := marked_projection_shifted V₀ U₀ M k (b.g-1) z F₀
    (natural_rank_left_shift b.m hmB V₀ U₀ hVm hUm D hD k (b.g-1))
    (natural_rank_right_shift b.m V₀ U₀ hVm hUm D hD k (b.g-1))
  have hl : 0 < l := by change z+1 < b.g at hg; dsimp [l]; omega
  have hg₀ : 0 < b.g := by change z+1 < b.g at hg; omega
  obtain ⟨X,Y,hXY,hDis,hw',hMiss,hLink⟩ := greedy_protected_rank_targets V₀ W₀ k l K b.g h x y w
    (by dsimp [k]; omega) hl hK hg₀ hx hy hw hXmax hYmax E G
    (fun A B => by dsimp [G]; split_ifs <;> norm_num)
    (fun A B => by dsimp [G]; split_ifs <;> norm_num) hSize hLeft hRight
    s Δ ρ (τ/2) (1-2*a₀) hs hΔ hΔ₁ hρ hGuard hV₀ hW₀ hInit hX hY hG hW
  let V := V₀ \ univ.biUnion X
  let U := U₀ \ univ.biUnion Y
  let U' := W₀ \ univ.biUnion Y
  let D₁ := naturalRankFamily a V U D K b.g
  let D₂ := naturalRankFamily a V U' D K b.g
  let S := V.powersetCard K ×ˢ U.powersetCard b.g
  let S' := V.powersetCard K ×ˢ U'.powersetCard b.g
  have hMM : M ⊆ U := by
    intro m hm
    refine mem_sdiff.mpr ⟨hM hm,?_⟩
    intro H
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp H
    exact (mem_sdiff.mp ((hXY i).2.1 hi)).2 hm
  have hSdiff : U' = U \ M := by
    change (U₀ \ M) \ univ.biUnion Y = (U₀ \ univ.biUnion Y) \ M
    rw [sdiff_sdiff,sdiff_sdiff,union_comm]
  have hUs : U' ⊆ U := by rw [hSdiff]; exact sdiff_subset
  have hwU : w ∈ U := hUs hw'
  have hwM : w ∉ M := (mem_sdiff.mp (mem_sdiff.mp hw').1).2
  have hYsz : (univ.biUnion Y).card = h*l := by
    rw [card_biUnion (fun i _ j _ hij => (hDis i j hij).2)]
    rw [sum_congr rfl (fun i _ => (hXY i).2.2.2.1)]
    simp
  have hYsub : univ.biUnion Y ⊆ W₀ := by
    intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact (hXY i).2.1 hi
  have hYlt : h*l ≤ W₀.card := by rw [← hYsz]; exact card_le_card hYsub
  have hMax : max l b.g = b.g := max_eq_right (by dsimp [l]; omega)
  have hSizeU' : (s+2)*b.g+3 ≤ U'.card := by
    rw [show U' = W₀ \ univ.biUnion Y from rfl,card_sdiff_of_subset hYsub,hYsz,
      Nat.cast_sub hYlt,Nat.cast_mul]
    rw [hMax] at hW₀
    linarith only [hW₀]
  have hSizeU : (s+2)*b.g+3 ≤ U.card :=
    hSizeU'.trans (by exact_mod_cast card_le_card hUs)
  have hSz : (s : ℝ)*b.g+1 ≤ U.card := by
    linarith only [hSizeU,Nat.cast_nonneg (α := ℝ) b.g]
  have hUlo : b.g ≤ U.card := by
    have H := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ s by linarith only [hs])
      (Nat.cast_nonneg (α := ℝ) b.g)
    exact_mod_cast (show (b.g : ℝ) ≤ U.card by linarith only [hSz,H])
  obtain ⟨hLift₀,hLift₁⟩ := central_mark_initial_error a V U M hMM D K b.g w s
    (by linarith only [hs]) hg₀ (by rw [← hSdiff]; exact hw') hSz
  have hMissFull : density S (· ∉ D₁) ≤ τ := by
    rw [natural_rank_missing_mean]
    change partitionMean V U K b.g G ≤ τ
    change partitionMean V U' K b.g G ≤ τ/2 at hMiss
    change |partitionMean V U K b.g G - partitionMean V (U \ M) K b.g G| ≤ _ at hLift₀
    rw [← hSdiff] at hLift₀
    linarith only [(le_abs_self _).trans hLift₀,hMiss,hMarks.trans (min_le_left _ _)]
  have hLinkFull : a₀ ≤ density (S.filter (fun X => w ∈ X.2)) (· ∈ D₁) := by
    have hNe : (S.filter (fun X => w ∈ X.2)).Nonempty := by
      have hVpos : K ≤ V.card := by
        have H := hV₀
        have hs' : (1 : ℝ) ≤ s+2 := by linarith only [hs]
        have HH := (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) (max k K)))
        have hcard : V.card = V₀.card-h*k := by
          have H' : univ.biUnion X ⊆ V₀ := by
            intro x hx
            obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
            exact (hXY i).1 hi
          rw [show V = V₀ \ univ.biUnion X from rfl,card_sdiff_of_subset H',
            card_biUnion (fun i _ j _ hij => (hDis i j hij).1),
            sum_congr rfl (fun i _ => (hXY i).2.2.1)]
          simp
        have Hc : (V.card : ℝ)+(h : ℝ)*k = V₀.card := by
          have hBV : h*k ≤ V₀.card := by
            have hA := mul_le_mul_of_nonneg_right (by linarith only [hs] : 0 ≤ s+2) (Nat.cast_nonneg (α := ℝ) (max k K))
            exact_mod_cast (show (h : ℝ)*k ≤ V₀.card by linarith only [hV₀,hA])
          rw [hcard,Nat.cast_sub hBV,Nat.cast_mul]
          ring
        have H' : (K : ℝ) ≤ (max k K : ℕ) := by exact_mod_cast le_max_right k K
        exact_mod_cast (show (K : ℝ) ≤ V.card by linarith only [Hc,HH,hV₀,H'])
      obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr hVpos
      obtain ⟨B,hB⟩ : ((U.erase w).powersetCard (b.g-1)).Nonempty := powersetCard_nonempty.mpr (by
        rw [card_erase_of_mem hwU]; omega)
      obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
      have hBw : w ∉ B := fun H => (notMem_erase _ _) (hBs H)
      exact ⟨(A,insert w B),mem_filter.mpr ⟨mem_product.mpr
        ⟨hA,mem_powersetCard.mpr ⟨insert_subset hwU (hBs.trans (erase_subset _ _)),by
          rw [card_insert_of_notMem hBw,hBc]; omega⟩⟩,mem_insert_self _ _⟩⟩
    have hFull := natural_rank_missing_right_mean a V U D K b.g w hg₀ hwU
    dsimp only at hFull
    change density (S.filter (fun X => w ∈ X.2)) (· ∉ D₁) =
      boundaryTestMean V U K b.g G (.right w) at hFull
    rw [partition_density_complement _ hNe (· ∈ D₁)] at hFull
    change boundaryTestMean V U' K b.g G (.right w) ≤ 1-2*a₀ at hLink
    change |boundaryTestMean V U K b.g G (.right w) - boundaryTestMean V (U \ M) K b.g G (.right w)| ≤ _ at hLift₁
    rw [← hSdiff] at hLift₁
    linarith only [(le_abs_self _).trans hLift₁,hLink,hFull,hMarks.trans (min_le_right _ _)]
  exact HC a K moved z D hm hD hAd hK hg₀ hz hhr ht hu hsum M hM X Y
    (fun i => (hXY i).2.2.2.2) hDis hUlo hTrim hMissFull w hwU
    (fun y hy => hWmin y ((mem_sdiff.mp hy).1)) hLinkFull

end WindowRanks
