module

public import Joined.BoundaryMarks

@[expose] public section

open Finset Window

namespace WindowRanks

/-- More than one mark has quadratic probability on the outside slice. -/
theorem multiple_marks_probability (U M : Finset ℕ) (l : ℕ) (hM : M ⊆ U)
    (hU : 1 < U.card) (hl : l ≤ U.card) :
    density (U.powersetCard l) (fun X => 2 ≤ (X ∩ M).card) ≤
      (((l : ℝ)/(U.card-1 : ℕ))*(M.card : ℝ))^2 := by
  classical
  let S := U.powersetCard l
  have hs : 0 < (S.card : ℝ) := by
    exact_mod_cast (powersetCard_nonempty.mpr hl).card_pos
  have hU₁ : (0 : ℝ) < (U.card-1 : ℕ) := by exact_mod_cast (show 0 < U.card-1 by omega)
  have hU₀ : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  let L := ((l : ℝ)/(U.card-1 : ℕ))^2*(S.card : ℝ)
  have hL : 0 ≤ L := by positivity
  let P (z : ℕ × ℕ) := S.filter (fun X => z.1 ∈ X ∧ z.2 ∈ X)
  have hPair (z : ℕ × ℕ) (hz : z ∈ M.offDiag) : (P z).card ≤ L := by
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hz
    by_cases h₀ : l = 0
    · have hZ : P z = ∅ := by simp [P,S,h₀]
      rw [hZ,card_empty,Nat.cast_zero]
      exact hL
    have hL' : l-1+1 = l := by omega
    have H := slice_double_tagged_count U (l-1) z.1 z.2 (hM hx) (hM hy) hxy
    rw [hL'] at H
    have HH := slice_tagged_count U l z.1 (hM hx)
    have H1 : ((U.card-1 : ℕ) : ℝ)*(P z).card =
        ((l-1 : ℕ) : ℝ)*((S.filter (fun X => z.1 ∈ X)).card : ℝ) := by
      exact_mod_cast H
    have H2 : (U.card : ℝ)*((S.filter (fun X => z.1 ∈ X)).card : ℝ) = (l : ℝ)*S.card := by
      exact_mod_cast HH
    have H1' : (P z).card = ((l-1 : ℕ) : ℝ)/(U.card-1 : ℕ)*(S.filter (fun X => z.1 ∈ X)).card := by
      apply mul_left_cancel₀ hU₁.ne'
      rw [H1,← mul_assoc,mul_div_cancel₀ _ hU₁.ne']
    have H2' : ((S.filter (fun X => z.1 ∈ X)).card : ℝ) = (l : ℝ)/U.card*S.card := by
      apply mul_left_cancel₀ hU₀.ne'
      rw [H2,← mul_assoc,mul_div_cancel₀ _ hU₀.ne']
    have hq₁ : ((l-1 : ℕ) : ℝ)/(U.card-1 : ℕ) ≤ (l : ℝ)/(U.card-1 : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le l 1) hU₁.le
    have hq₂ : (l : ℝ)/U.card ≤ (l : ℝ)/(U.card-1 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) hU₁ (by exact_mod_cast Nat.sub_le U.card 1)
    rw [H1',H2',← mul_assoc]
    unfold L
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hq₁ hq₂ (by positivity) (by positivity)) hs.le
  have hBad : S.filter (fun X => 2 ≤ (X ∩ M).card) ⊆ M.offDiag.biUnion P := by
    intro X hX
    obtain ⟨hX,hbad⟩ := mem_filter.mp hX
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (X ∩ M).card by omega)
    exact mem_biUnion.mpr ⟨(x,y),mem_offDiag.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2,hxy⟩,
      mem_filter.mpr ⟨hX,(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩⟩
  have H : ((S.filter (fun X => 2 ≤ (X ∩ M).card)).card : ℝ) ≤ (M.card : ℝ)^2*L := by
    calc
      _ ≤ ((M.offDiag.biUnion P).card : ℝ) := by exact_mod_cast card_le_card hBad
      _ ≤ ∑ z ∈ M.offDiag, ((P z).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ ∈ M.offDiag, L := sum_le_sum hPair
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hL
        have H := card_le_card (show M.offDiag ⊆ M ×ˢ M from fun z hz => mem_product.mpr ⟨(mem_offDiag.mp hz).1,(mem_offDiag.mp hz).2.1⟩)
        rw [card_product] at H
        exact_mod_cast (by simpa only [pow_two] using H : M.offDiag.card ≤ M.card^2)
  unfold density
  change ((S.filter (fun X => 2 ≤ (X ∩ M).card)).card : ℝ)/S.card ≤ _
  apply (div_le_iff₀ hs).mpr
  dsimp [L] at H
  convert H using 1 <;> ring

end WindowRanks
