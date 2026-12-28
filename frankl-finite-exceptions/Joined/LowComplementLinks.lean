module

public import Joined.TargetCompletionDensities

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem missing_indicator_avg (V W : Finset ℕ) (k l : ℕ)
    (hk : k ≤ V.card) (hl : l ≤ W.card) (D : Finset (Finset ℕ × Finset ℕ)) :
    sliceAvg V k (fun X => sliceAvg W l (fun Y => if (X,Y) ∉ D then (1 : ℝ) else 0)) =
      1 - sliceAvg V k (fun X => sliceAvg W l (fun Y => if (X,Y) ∈ D then 1 else 0)) := by
  have he (X Y : Finset ℕ) :
      (if (X,Y) ∉ D then (1 : ℝ) else 0) = 1 - (if (X,Y) ∈ D then 1 else 0) := by
    split_ifs <;> norm_num
  simp_rw [he, avg_sub, avg_const hl, avg_const hk]

/-- The bad links in either part are sparse when the missing density is
small, with the explicit factor needed in §22.3(1). This version charges
the right part. -/
theorem product_right_low_link_count (V W : Finset ℕ) (k l : ℕ) (hk : k ≤ V.card)
    (hl : l+1 ≤ W.card) (D : Finset (Finset ℕ × Finset ℕ)) (τ : ℝ) (hτ : τ ≤ 1/20)
    (hMissing : density (V.powersetCard k ×ˢ W.powersetCard (l+1)) (· ∉ D) ≤ τ) :
    let B := W.filter fun z =>
      density ((V.powersetCard k ×ˢ W.powersetCard (l+1)).filter fun X => z ∈ X.2) (· ∈ D) < 1/2
    (B.card : ℝ) ≤ 5*τ * ((W.card : ℝ) / (l+1)) := by
  classical
  intro B
  let F (X Y : Finset ℕ) := if (X,Y) ∉ D then (1 : ℝ) else 0
  have hδ : sliceAvg W (l+1) (fun Y => sliceAvg V k (fun X => F X Y)) ≤ τ := by
    rw [← sliceAvg_commute V W k (l+1)]
    have h := missing_indicator_avg V W k (l+1) hk hl D
    rw [← product_slice_passing_density] at h
    rw [show sliceAvg V k (fun X => sliceAvg W (l+1) (F X)) = _ from h]
    have hS := (powersetCard_nonempty.mpr hk).product (powersetCard_nonempty.mpr hl)
    have he : density (V.powersetCard k ×ˢ W.powersetCard (l+1)) (· ∉ D) +
        density (V.powersetCard k ×ˢ W.powersetCard (l+1)) (· ∈ D) = 1 := by
      unfold density
      rw [← add_div, filter_notMem_eq_sdiff, filter_mem_eq_inter, ← Nat.cast_add,
        card_sdiff_add_card_inter, div_self (by exact_mod_cast hS.card_ne_zero)]
    linarith only [he,hMissing]
  have hκ (z : ℕ) (hz : z ∈ B) : 1 - (1/2 : ℝ) ≤
      sliceAvg (W.erase z) l (fun Y => sliceAvg V k (fun X => F X (insert z Y))) := by
    obtain ⟨hzW,hzbad⟩ := mem_filter.mp hz
    rw [product_slice_right_link V W k l D z hzW] at hzbad
    rw [← sliceAvg_commute V (W.erase z) k l]
    have hle : l ≤ (W.erase z).card := by rw [card_erase_of_mem hzW]; omega
    have hre (X Y : Finset ℕ) :
        F X (insert z Y) = 1 - (if (X,insert z Y) ∈ D then 1 else 0) := by
      simp only [F]
      split_ifs <;> norm_num
    simp_rw [hre,avg_sub,avg_const hk,avg_const hle]
    linarith only [hzbad]
  have h := bad_links_product V W B k l (filter_subset _ _) hk hl F
    (fun X Y => by unfold F; split_ifs <;> norm_num) τ (1/2) hδ hκ
  have hW : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
  have hL : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) ≤ B.card := by positivity
  have hfac : (0 : ℝ) ≤ (l+1)*B.card/W.card := by positivity
  have hkτ : (1/5 : ℝ) ≤ 1 - 1/2 - τ - 1/4 := by linarith only [hτ]
  have he := (mul_le_mul_of_nonneg_left hkτ hfac).trans h
  have he' : (l+1)*(B.card : ℝ) ≤ 5*τ*(W.card : ℝ) := by
    have hd := (div_le_iff₀ hW).mp (show ((l+1)*(B.card : ℝ)) / W.card ≤ 5*τ from by linarith only [he])
    exact hd
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hL).mpr (by nlinarith only [he'])


/-- The least right labels are the ones with deficient links. This is
the increasing link comparison on an arbitrary ordered complement. -/
theorem product_right_link_mono (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ))
    (hs : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ W, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (hsize : ∀ X Y, (X,Y) ∈ D → Y.card = l)
    (x y : ℕ) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≤ y) :
    density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => x ∈ X.2) (· ∈ D) ≤
      density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => y ∈ X.2) (· ∈ D) := by
  classical
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hdummy : ∀ x ∈ W, ∀ y ∈ (∅ : Finset ℕ), x < y := by simp
  have H := padded_outside_link_mono (D := D) (U := W) (P := ∅) hdummy hs
    (V.powersetCard k) l x y (mem_union_left _ hx) (mem_union_left _ hy) hxy
  simp only [union_empty] at H
  have hEq (z : ℕ) :
      density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => z ∈ X.2)
        (fun X => paddingAccepts D W X.1 X.2) =
      density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => z ∈ X.2) (· ∈ D) := by
    let S := (V.powersetCard k ×ˢ W.powersetCard l).filter fun X => z ∈ X.2
    have hp : S.filter (fun X => paddingAccepts D W X.1 X.2) = S.filter (· ∈ D) := by
      ext X
      simp only [S, mem_filter, mem_product]
      exact and_congr_right fun hX =>
        padding_passes_iff_real hsize (mem_powersetCard.mp hX.1.2).1 (mem_powersetCard.mp hX.1.2).2
    change density S (fun X => paddingAccepts D W X.1 X.2) = density S (· ∈ D)
    unfold density
    rw [hp]
  simpa only [hEq] using H

private def swapRowParts : (Finset ℕ × Finset ℕ) ↪ (Finset ℕ × Finset ℕ) :=
  (Equiv.prodComm _ _).toEmbedding

private theorem product_density_swap (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) :
    density (W.powersetCard l ×ˢ V.powersetCard k) (· ∉ D.map swapRowParts) =
      density (V.powersetCard k ×ˢ W.powersetCard l) (· ∉ D) := by
  have he : (V.powersetCard k ×ˢ W.powersetCard l).map swapRowParts =
      W.powersetCard l ×ˢ V.powersetCard k := by
    ext X
    simp [swapRowParts,mem_map_equiv,mem_product,and_comm]
  rw [← he,density,density,filter_map,card_map,card_map]
  congr 1
  apply congrArg (fun S : Finset (Finset ℕ × Finset ℕ) => (S.card : ℝ))
  ext X
  simp [swapRowParts,mem_map_equiv]

private theorem product_link_swap (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (z : ℕ) :
    density ((W.powersetCard l ×ˢ V.powersetCard k).filter fun X => z ∈ X.2) (· ∈ D.map swapRowParts) =
      density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => z ∈ X.1) (· ∈ D) := by
  have he : ((V.powersetCard k ×ˢ W.powersetCard l).filter (fun X => z ∈ X.1)).map swapRowParts =
      (W.powersetCard l ×ˢ V.powersetCard k).filter (fun X => z ∈ X.2) := by
    ext X
    simp [swapRowParts,mem_map_equiv,mem_product,and_comm]
  rw [← he,density,density,filter_map,card_map,card_map]
  congr 1
  apply congrArg (fun S : Finset (Finset ℕ × Finset ℕ) => (S.card : ℝ))
  ext X
  simp [swapRowParts,mem_map_equiv]

theorem product_left_low_link_count (V W : Finset ℕ) (k l : ℕ) (hk : k+1 ≤ V.card)
    (hl : l ≤ W.card) (D : Finset (Finset ℕ × Finset ℕ)) (τ : ℝ) (hτ : τ ≤ 1/20)
    (hMissing : density (V.powersetCard (k+1) ×ˢ W.powersetCard l) (· ∉ D) ≤ τ) :
    let B := V.filter fun z =>
      density ((V.powersetCard (k+1) ×ˢ W.powersetCard l).filter fun X => z ∈ X.1) (· ∈ D) < 1/2
    (B.card : ℝ) ≤ 5*τ * ((V.card : ℝ) / (k+1)) := by
  have H := product_right_low_link_count W V l k hl hk (D.map swapRowParts) τ hτ
    (by rw [product_density_swap]; exact hMissing)
  simpa only [product_link_swap] using H

theorem product_left_link_mono (V W : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ))
    (hs : ∀ X Y, (X,Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      (insert y (X.erase x),Y) ∈ D)
    (hsize : ∀ X Y, (X,Y) ∈ D → X.card = k)
    (x y : ℕ) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) :
    density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => x ∈ X.1) (· ∈ D) ≤
      density ((V.powersetCard k ×ˢ W.powersetCard l).filter fun X => y ∈ X.1) (· ∈ D) := by
  have hshift (X Y : Finset ℕ) (hXY : (X,Y) ∈ D.map swapRowParts) (x : ℕ) (hx : x ∈ Y)
      (y : ℕ) (hy : y ∈ V) (hn : y ∉ Y) (hlt : x < y) :
      (X,insert y (Y.erase x)) ∈ D.map swapRowParts := by
    change (X,insert y (Y.erase x)) ∈ D.map (Equiv.prodComm _ _).toEmbedding
    rw [mem_map_equiv]
    change (insert y (Y.erase x),X) ∈ D
    apply hs Y X _ x hx y hy hn hlt
    simpa [swapRowParts,mem_map_equiv] using hXY
  have hsize' (X Y : Finset ℕ) (hXY : (X,Y) ∈ D.map swapRowParts) : Y.card = k :=
    hsize Y X (by simpa [swapRowParts,mem_map_equiv] using hXY)
  have H := product_right_link_mono W V l k (D.map swapRowParts) hshift hsize' x y hx hy hxy
  simpa only [product_link_swap] using H

end WindowRanks
