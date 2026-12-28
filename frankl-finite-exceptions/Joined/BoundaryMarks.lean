module

public import Joined.TaggedRankCounting

@[expose] public section

open Finset Window

namespace WindowRanks

/-- A family of density γ can have at most γ divided by the sampling
fraction and the link threshold many heavy outside labels. -/
theorem heavy_outside_mark_count (V U M : Finset ℕ) (k l : ℕ)
    (hM : M ⊆ U) (hU : 0 < U.card) (E : Finset (Finset ℕ × Finset ℕ)) (ε : ℝ) :
    let S := V.powersetCard k ×ˢ U.powersetCard l
    S.Nonempty →
    (∀ y ∈ M, ε ≤ density (S.filter (fun X => y ∈ X.2)) (· ∈ E)) →
    ε*((l : ℝ)/U.card)*(M.card : ℝ) ≤ density S (· ∈ E)*l := by
  classical
  intro S hS hLinks
  have hU₀ : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hS₀ : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTag (y : ℕ) (hy : y ∈ M) :
      ((S.filter (fun X => y ∈ X.2)).card : ℝ) = (l : ℝ)/U.card*S.card := by
    have htag := slice_tagged_count U l y (hM hy)
    have H : S.filter (fun X => y ∈ X.2) =
        V.powersetCard k ×ˢ ((U.powersetCard l).filter (fun X => y ∈ X)) := by
      ext X
      simp only [S,mem_filter,mem_product]
      tauto
    rw [H,card_product,show S.card = (V.powersetCard k).card*(U.powersetCard l).card from card_product ..]
    have htag' : (U.card : ℝ)*((U.powersetCard l).filter (fun X => y ∈ X)).card =
        (l : ℝ)*(U.powersetCard l).card := by exact_mod_cast htag
    apply mul_left_cancel₀ hU₀.ne'
    push_cast
    field_simp [hU₀.ne']
    linear_combination ((V.powersetCard k).card : ℝ)*htag'
  let A := S ∩ E
  have hi (y : ℕ) (hy : y ∈ M) :
      ε*((l : ℝ)/U.card)*S.card ≤ ((A.filter (fun X => y ∈ X.2)).card : ℝ) := by
    have H := hLinks y hy
    let P := S.filter (fun X => y ∈ X.2)
    have he : P.filter (· ∈ E) = A.filter (fun X => y ∈ X.2) := by
      ext X
      simp only [P,A,mem_filter,mem_inter]
      tauto
    rw [density,he] at H
    by_cases hl : l = 0
    · rw [hl]
      simp
    · have hpos : (0 : ℝ) < P.card := by
        rw [show P = S.filter (fun X => y ∈ X.2) from rfl,hTag y hy]
        have hl' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl
        positivity
      have h := mul_le_mul_of_nonneg_right H hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h
      rw [show P = S.filter (fun X => y ∈ X.2) from rfl,hTag y hy] at h
      simpa only [mul_assoc] using h
  have hSum : (∑ y ∈ M, ((A.filter (fun X => y ∈ X.2)).card : ℝ)) ≤ (A.card : ℝ)*l := by
    have hCount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A) (t := M) (fun (X : Finset ℕ × Finset ℕ) y => y ∈ X.2)
    have he (X : Finset ℕ × Finset ℕ) : (M.bipartiteAbove (fun (X : Finset ℕ × Finset ℕ) y => y ∈ X.2) X) =
        M ∩ X.2 := by
      ext y
      simp [Finset.bipartiteAbove]
    have hBound : (∑ y ∈ M, (A.filter (fun X => y ∈ X.2)).card) ≤ A.card*l := by
      calc
        _ = ∑ X ∈ A, (M ∩ X.2).card := by simpa [Finset.bipartiteBelow,he] using hCount.symm
        _ ≤ ∑ _ ∈ A, l := by
          refine sum_le_sum fun X hX => (card_le_card inter_subset_right).trans_eq ?_
          exact (mem_powersetCard.mp (mem_product.mp (mem_inter.mp hX).1).2).2
        _ = _ := by simp [Nat.mul_comm]
    exact_mod_cast hBound
  have H := (sum_le_sum hi).trans hSum
  rw [sum_const,nsmul_eq_mul] at H
  rw [density,filter_mem_eq_inter]
  change ε*((l : ℝ)/U.card)*(M.card : ℝ) ≤ ((A.card : ℝ)/S.card)*l
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hS₀).mpr
  convert H using 1 <;> ring

/-- At a positive density γ, a small probability of two marks leaves
a definite accepted mass at either zero marks or one mark. -/
theorem mark_zero_or_one {Ω : Type*} [DecidableEq Ω] (S E : Finset Ω)
    (marks : Ω → ℕ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hE : γ ≤ density S (· ∈ E))
    (hM : density S (fun X => 2 ≤ marks X) ≤ γ/3) :
    ∃ z ≤ 1, γ/3 ≤ density S (fun X => X ∈ E ∧ marks X = z) := by
  classical
  by_contra! H
  have hsum : density S (· ∈ E) ≤
      density S (fun X => X ∈ E ∧ marks X = 0) +
      density S (fun X => X ∈ E ∧ marks X = 1) +
      density S (fun X => 2 ≤ marks X) := by
    simp only [density,← add_div,← Nat.cast_add]
    gcongr
    have he : S.filter (· ∈ E) ⊆
        (S.filter (fun X => X ∈ E ∧ marks X = 0) ∪ S.filter (fun X => X ∈ E ∧ marks X = 1)) ∪
          S.filter (fun X => 2 ≤ marks X) := by
      intro X hX
      obtain ⟨hX,hXE⟩ := mem_filter.mp hX
      by_cases h₀ : marks X = 0
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hX,hXE,h₀⟩))
      by_cases h₁ : marks X = 1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hX,hXE,h₁⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hX,by omega⟩)
    exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  linarith only [hsum,hE,hM,H 0 (by decide),H 1 (by decide)]

end WindowRanks
