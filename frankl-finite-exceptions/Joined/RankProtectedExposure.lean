module

public import Joined.PartitionTransport
public import Joined.ProtectedCompletion
public import Joined.ProtectedTargetCast

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

set_option maxHeartbeats 1000000 in
open Classical in
/-- One actual accepted target can be selected together with regular
central draws avoiding and containing the protected outside label.
Reference densities are measured on the original rank coordinates. -/
theorem rank_protected_exposure {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) {n k l g₀ g₁ : ℕ} (hN : n+1 = b.N) (y : Fin b.N)
    (hk : k+g₀ ≤ b.m) (hl : l+g₁+1 ≤ n+1) (hg : 0 < g₁)
    (B δ₀ δ₁ : ℝ) (hB : 0 ≤ B) :
    let Y := (rankPairOutside b hm y).val
    let Z₀ : RowPair b.m b.N := (∅,∅)
    let S := productSlice b.m n k l
    let G := S.filter fun Z =>
      protectedPairTo hN y false Z ∈ acceptedRankPairs b hm D k l
    let V₀ := complementInside b hm Z₀
    let U₀ := complementOutside b hm Z₀
    let F₀ := complementAccepted b hm Z₀ D g₀ g₁
    let C₀ := V₀.powersetCard g₀ ×ˢ U₀.powersetCard g₁
    G.Nonempty →
    -Real.log ((G.card : ℝ)/S.card) ≤ B →
    density (C₀.filter (fun X => Y ∉ X.2)) (· ∉ F₀) +
      2*Real.sqrt (max ((g₀ : ℝ)/(b.m-k : ℕ)) ((g₁ : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/2)-Real.log (1/2))) < δ₀ →
    density (C₀.filter (fun X => Y ∈ X.2)) (· ∉ F₀) +
      2*Real.sqrt (max ((g₀ : ℝ)/(b.m-k : ℕ)) (((g₁-1 : ℕ) : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/2)-Real.log (1/2))) < δ₁ →
    ∃ Z ∈ acceptedRankPairs b hm D k l,
      let V := complementInside b hm Z
      let U := complementOutside b hm Z
      let E := complementAccepted b hm Z D g₀ g₁
      let C := V.powersetCard g₀ ×ˢ U.powersetCard g₁
      Y ∈ U ∧ U.card = n+1-l ∧ g₁ ≤ (U.erase Y).card ∧
      density (C.filter (fun X => Y ∉ X.2)) (· ∉ E) < δ₀ ∧
      1-δ₁ < density (C.filter (fun X => Y ∈ X.2)) (· ∈ E) := by
  classical
  intro Y Z₀ S G V₀ U₀ F₀ C₀ hG hB₀ h₀ h₁
  let f (p : Bool) := if p then g₁-1 else g₁
  let A := acceptedRankPairs b hm D g₀ g₁
  let A' (p : Bool) := (productSlice b.m n g₀ (f p)).filter
    (fun X => protectedPairTo hN y p X ∈ A)
  have hf (p : Bool) : f p+p.toNat = g₁ := by cases p <;> simp [f] <;> omega
  have hconvert (p : Bool) (Z : RowPair b.m n) :
      let X := protectedPairTo hN y false Z
      let V := complementInside b hm X
      let U := complementOutside b hm X
      let E := complementAccepted b hm X D g₀ g₁
      density ((productSlice b.m n g₀ (f p)).filter (PartDisjoint Z)) (· ∉ A' p) =
        density ((V.powersetCard g₀ ×ˢ U.powersetCard g₁).filter (fun X => Y ∈ X.2 ↔ p = true))
          (· ∉ E) := by
    intro X V U E
    have H := protectedPairTo_complement_density hN y p Z (k := g₀) (l := f p) A
    dsimp only at H
    rw [hf,filter_comm] at H
    exact H.trans (complement_tagged_right_density b hm X D g₀ g₁ y p).symm
  have hRef (p : Bool) :
      density (productSlice b.m n g₀ (f p)) (· ∉ A' p) =
        density (C₀.filter (fun X => Y ∈ X.2 ↔ p = true)) (· ∉ F₀) := by
    have H := protectedPairTo_reference_density hN y p (k := g₀) (l := f p) A
    dsimp only at H
    rw [hf] at H
    have H' := complement_tagged_right_density b hm Z₀ D g₀ g₁ y p
    dsimp only at H'
    have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z₀ X := by simp [PartDisjoint,Z₀]
    simp only [hEmpty,filter_true] at H'
    exact H.trans H'.symm
  have hE₀ := hRef false
  have hE₁ := hRef true
  simp only [f,Bool.false_eq_true,iff_false,ite_false] at hE₀
  simp only [f,iff_true,ite_true] at hE₁
  rw [← hE₀] at h₀
  rw [← hE₁] at h₁
  have hcap : l+g₁ ≤ n := by omega
  obtain ⟨Z,hZG,hGood₀,hGood₁⟩ :=
    choose_regular_protected_union hk hcap (show l+(g₁-1) ≤ n by omega) G
      (A' false) (A' true) B δ₀ δ₁ (filter_subset _ _) hG hB hB₀ h₀ h₁
  let X := protectedPairTo hN y false Z
  let V := complementInside b hm X
  let U := complementOutside b hm X
  let E := complementAccepted b hm X D g₀ g₁
  let C := V.powersetCard g₀ ×ˢ U.powersetCard g₁
  have hX : X ∈ acceptedRankPairs b hm D k l := (mem_filter.mp hZG).2
  have hy : Y ∈ U := by
    apply mem_map_of_mem
    exact mem_compl.mpr (by simpa using protectedPairTo_mem_label hN y false Z)
  have hUc : U.card = n+1-l := by
    rw [show U = complementOutside b hm X from rfl,complement_outside_card,
      (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hX).1).2).2]
    omega
  have hEr : g₁ ≤ (U.erase Y).card := by rw [card_erase_of_mem hy,hUc]; omega
  refine ⟨X,hX,hy,hUc,hEr,?_,?_⟩
  · have H := hconvert false Z
    dsimp only at H
    simp only [f,ite_false,Bool.false_eq_true,iff_false] at H
    exact H ▸ hGood₀
  · have H := hconvert true Z
    dsimp only at H
    simp only [f,ite_true,iff_true] at H
    have hMiss : density (C.filter (fun X => Y ∈ X.2)) (· ∉ E) < δ₁ := H ▸ hGood₁
    have hV : g₀ ≤ V.card := by
      rw [show V = complementInside b hm X from rfl,complement_inside_card,
        (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hX).1).1).2]
      omega
    have hne : (C.filter (fun X => Y ∈ X.2)).Nonempty := by
      obtain ⟨P,hP⟩ := powersetCard_nonempty.mpr hV
      obtain ⟨Q,hQ⟩ : ((U.erase Y).powersetCard (g₁-1)).Nonempty :=
        powersetCard_nonempty.mpr (by omega)
      obtain ⟨hQs,hQc⟩ := mem_powersetCard.mp hQ
      have hyQ : Y ∉ Q := fun h => (notMem_erase _ _) (hQs h)
      exact ⟨(P, insert Y Q),mem_filter.mpr ⟨mem_product.mpr ⟨hP,
        mem_powersetCard.mpr ⟨insert_subset hy (hQs.trans (erase_subset _ _)),by
          rw [card_insert_of_notMem hyQ,hQc]; omega⟩⟩,mem_insert_self _ _⟩⟩
    have hsum := partition_density_complement (C.filter (fun X => Y ∈ X.2)) hne (· ∈ E)
    linarith only [hsum,hMiss]

end WindowRanks
