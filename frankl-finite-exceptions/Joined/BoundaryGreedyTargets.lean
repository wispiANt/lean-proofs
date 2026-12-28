module

public import Joined.BoundaryGreedyStep

@[expose] public section

open Finset Window LastStretch WindowCompare
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 1600000 in
open Classical in
/-- Iterate the protected deletions while tracking the two largest
target links, the least outside central link and the central density. -/
theorem greedy_protected_rank_targets (V₀ W₀ : Finset ℕ) (k l a c h x y z : ℕ)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < a) (hc : 0 < c)
    (hx : x ∈ V₀) (hy : y ∈ W₀) (hz : z ∈ W₀)
    (hmaxL : ∀ w ∈ V₀, w ≤ x) (hmaxR : ∀ w ∈ W₀, w ≤ y)
    (E : Finset (Finset ℕ × Finset ℕ)) (G : Finset ℕ → Finset ℕ → ℝ)
    (hG₀' : ∀ A B, 0 ≤ G A B) (hG₁ : ∀ A B, G A B ≤ 1)
    (hSize : ∀ X Y, (X,Y) ∈ E → X.card = k ∧ Y.card = l)
    (hLeft : ∀ X Y, (X,Y) ∈ E → ∀ u ∈ X, ∀ w ∈ V₀, w ∉ X → u < w →
      (insert w (X.erase u),Y) ∈ E)
    (hRight : ∀ X Y, (X,Y) ∈ E → ∀ u ∈ Y, ∀ w ∈ W₀, w ∉ Y → u < w →
      (X,insert w (Y.erase u)) ∈ E)
    (s Δ ρ τ e₀ : ℝ) (hs : 2 ≤ s) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hρ : 0 < ρ)
    (hGuard : 3*Δ/s ≤ ρ/4)
    (hFloorV : (s+2)*max k a+3+(h : ℝ)*k ≤ V₀.card)
    (hFloorW : (s+2)*max l c+3+(h : ℝ)*l ≤ W₀.card) :
    let F (A B : Finset ℕ) : ℝ := if (A,B) ∈ E then 1 else 0
    let loss := 32*Real.sqrt (Real.sqrt Δ)/s + 64/s^2
    let err := 16/(s*Real.sqrt ρ)
    ρ+(h : ℝ)*loss ≤ partitionMean V₀ W₀ k l F →
    (Δ = 1 ∨ boundaryTestMean V₀ W₀ k l F (.left x)+(h : ℝ)*err ≤ Δ) →
    (Δ = 1 ∨ boundaryTestMean V₀ W₀ k l F (.right y)+(h : ℝ)*err ≤ Δ) →
    partitionMean V₀ W₀ a c G+(h : ℝ)*err ≤ τ →
    boundaryTestMean V₀ W₀ a c G (.right z)+(h : ℝ)*err ≤ e₀ →
    ∃ X Y : Fin h → Finset ℕ,
      (∀ i, X i ⊆ V₀ ∧ Y i ⊆ W₀ ∧ (X i).card = k ∧ (Y i).card = l ∧ (X i,Y i) ∈ E) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) ∧
      let V := V₀ \ univ.biUnion X
      let W := W₀ \ univ.biUnion Y
      z ∈ W ∧ partitionMean V W a c G ≤ τ ∧ boundaryTestMean V W a c G (.right z) ≤ e₀ := by
  classical
  intro F loss err hρ₀ hx₀ hy₀ hG₀ hz₀
  let H₁ := max k a
  let H₂ := max l c
  let P (j : ℕ) (V W : Finset ℕ) :=
    V ⊆ V₀ ∧ W ⊆ W₀ ∧ x ∈ V ∧ y ∈ W ∧ z ∈ W ∧
    V.card+(h-j)*k = V₀.card ∧ W.card+(h-j)*l = W₀.card ∧
    ρ+(j : ℝ)*loss ≤ partitionMean V W k l F ∧
    (Δ = 1 ∨ boundaryTestMean V W k l F (.left x)+(j : ℝ)*err ≤ Δ) ∧
    (Δ = 1 ∨ boundaryTestMean V W k l F (.right y)+(j : ℝ)*err ≤ Δ) ∧
    partitionMean V W a c G+(j : ℝ)*err ≤ τ ∧
    boundaryTestMean V W a c G (.right z)+(j : ℝ)*err ≤ e₀
  have hS₀ : 0 < s := by linarith only [hs]
  have hLoss : 0 ≤ loss := by dsimp [loss]; positivity
  have hErr : 0 ≤ err := by dsimp [err]; positivity
  have hF₀ (A B : Finset ℕ) : 0 ≤ F A B := by simp [F]; split_ifs <;> norm_num
  have hF₁ (A B : Finset ℕ) : F A B ≤ 1 := by simp [F]; split_ifs <;> norm_num
  have hInit : P h V₀ W₀ := by
    simp only [P,Nat.sub_self,zero_mul,Nat.add_zero]
    exact ⟨Subset.refl _,Subset.refl _,hx,hy,hz,trivial,trivial,hρ₀,hx₀,hy₀,hG₀,hz₀⟩
  have hStep (j : ℕ) (hj : j < h) (V W : Finset ℕ) (hP : P (j+1) V W) :
      ∃ B ⊆ V, B.card = k ∧ ∃ C ⊆ W, C.card = l ∧ (B,C) ∈ E ∧ P j (V \ B) (W \ C) := by
    obtain ⟨hV₀,hW₀,hxV,hyW,hzW,hVcard,hWcard,hμ,hX,hY,hG,hZ⟩ := hP
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let μ := partitionMean V W k l F
    have hV : (s+2)*H₁+3 ≤ V.card := by
      have HC : (V.card : ℝ)+((h-(j+1) : ℕ) : ℝ)*k = V₀.card := by exact_mod_cast hVcard
      have H := mul_le_mul_of_nonneg_right
        (show ((h-(j+1) : ℕ) : ℝ) ≤ h by exact_mod_cast Nat.sub_le h (j+1)) (Nat.cast_nonneg (α := ℝ) k)
      linarith only [HC,H,hFloorV]
    have hW : (s+2)*H₂+3 ≤ W.card := by
      have HC : (W.card : ℝ)+((h-(j+1) : ℕ) : ℝ)*l = W₀.card := by exact_mod_cast hWcard
      have H := mul_le_mul_of_nonneg_right
        (show ((h-(j+1) : ℕ) : ℝ) ≤ h by exact_mod_cast Nat.sub_le h (j+1)) (Nat.cast_nonneg (α := ℝ) l)
      linarith only [HC,H,hFloorW]
    have hLink₁ (w : ℕ) (hw : w ∈ V) : density (S.filter (fun X => w ∈ X.1)) (· ∈ E) ≤ Δ := by
      have H := product_left_link_mono V W k l E
        (fun A B hE u hu t ht htA hut => hLeft A B hE u hu t (hV₀ ht) htA hut)
        (fun A B hE => (hSize A B hE).1) w x hw hxV (hmaxL w (hV₀ hw))
      refine H.trans ?_
      rcases hX with hΔeq | hX'
      · rw [hΔeq]
        unfold density
        apply div_le_one_of_le₀ (by exact_mod_cast card_filter_le ..) (Nat.cast_nonneg _)
      · rw [(boundary_tagged_event_mean V W k l hk hl E).1 x hxV]
        exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hErr)).trans hX'
    have hLink₂ (w : ℕ) (hw : w ∈ W) : density (S.filter (fun X => w ∈ X.2)) (· ∈ E) ≤ Δ := by
      have H := product_right_link_mono V W k l E
        (fun A B hE u hu t ht htA hut => hRight A B hE u hu t (hW₀ ht) htA hut)
        (fun A B hE => (hSize A B hE).2) w y hw hyW (hmaxR w (hW₀ hw))
      refine H.trans ?_
      rcases hY with hΔeq | hY'
      · rw [hΔeq]
        unfold density
        apply div_le_one_of_le₀ (by exact_mod_cast card_filter_le ..) (Nat.cast_nonneg _)
      · rw [(boundary_tagged_event_mean V W k l hk hl E).2 y hyW]
        exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hErr)).trans hY'
    have hμ' : ρ ≤ μ :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hLoss)).trans hμ
    obtain ⟨R,hRS,hRE,hPl,hPr,hRegular,hObsL,hObsR,hObsG,hObsZ⟩ :=
      boundary_greedy_step V W k l a c x y z hk hl hxV hyW hzW E G hG₀' hG₁
        s Δ ρ hs hΔ hΔ₁ hρ hGuard hV hW hμ' hLink₁ hLink₂
    obtain ⟨hA,hB⟩ := mem_product.mp hRS
    obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
    obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
    refine ⟨R.1,hAs,hAc,R.2,hBs,hBc,hRE,?_⟩
    have hVcard' : (V \ R.1).card+(h-j)*k = V₀.card := by
      have H : h-j = (h-(j+1))+1 := by omega
      rw [card_sdiff_of_subset hAs,hAc,H,Nat.add_mul,one_mul,← hVcard]
      have HC := card_le_card hAs
      omega
    have hWcard' : (W \ R.2).card+(h-j)*l = W₀.card := by
      have H : h-j = (h-(j+1))+1 := by omega
      rw [card_sdiff_of_subset hBs,hBc,H,Nat.add_mul,one_mul,← hWcard]
      have HC := card_le_card hBs
      omega
    refine ⟨sdiff_subset.trans hV₀,sdiff_subset.trans hW₀,
      mem_sdiff.mpr ⟨hxV,fun H => disjoint_left.mp hPl H (mem_singleton_self _)⟩,
      mem_sdiff.mpr ⟨hyW,fun H => disjoint_left.mp hPr H (mem_insert_self ..)⟩,
      mem_sdiff.mpr ⟨hzW,fun H => disjoint_left.mp hPr H (mem_insert_of_mem (mem_singleton_self _))⟩,
      hVcard',hWcard',?_,?_,?_,?_,?_⟩
    · change μ-loss ≤ partitionMean (V \ R.1) (W \ R.2) k l F at hRegular
      rw [Nat.cast_add,Nat.cast_one] at hμ
      linarith only [hRegular,hμ]
    · rcases hX with hΔeq | hX'
      · exact Or.inl hΔeq
      · right
        have H := hObsL
        rw [Nat.cast_add,Nat.cast_one] at hX'
        linarith only [H,hX']
    · rcases hY with hΔeq | hY'
      · exact Or.inl hΔeq
      · right
        have H := hObsR
        rw [Nat.cast_add,Nat.cast_one] at hY'
        linarith only [H,hY']
    · have H := hObsG
      rw [Nat.cast_add,Nat.cast_one] at hG
      linarith only [H,hG]
    · have H := hObsZ
      rw [Nat.cast_add,Nat.cast_one] at hZ
      linarith only [H,hZ]
  obtain ⟨X,Y,hRows,hDis,hFinal⟩ := iterate_rank_deletion h P (fun A B => (A,B) ∈ E) k l hStep V₀ W₀ hInit
  refine ⟨X,Y,hRows,hDis,?_⟩
  obtain ⟨_,_,_,_,hz',_,_,_,_,_,hG',hZ'⟩ := hFinal
  exact ⟨hz',by simpa using hG',by simpa using hZ'⟩

end WindowRanks
