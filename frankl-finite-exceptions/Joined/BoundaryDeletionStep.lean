module

public import Joined.BoundaryGreedyCore
public import Joined.BoundaryProtectedHits

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

open Classical in
/-- Select an accepted deletion while protecting prescribed labels and
keeping a finite collection of auxiliary tests within their budgets. -/
theorem choose_boundary_deletion (V W : Finset ℕ) (k l : ℕ)
    (A : Finset (Finset ℕ × Finset ℕ)) (Pl Pr : Finset ℕ)
    (Bad : Finset ℕ × Finset ℕ → Prop) (More : Finset ℕ × Finset ℕ → Prop)
    (Δ ρ : ℝ) (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    let S := V.powersetCard k ×ˢ W.powersetCard l
    ρ ≤ density S (· ∈ A) → Pl ⊆ V → Pr ⊆ W →
    (∀ y ∈ Pl, density (S.filter (fun X => y ∈ X.1)) (· ∈ A) ≤ Δ) →
    (∀ y ∈ Pr, density (S.filter (fun X => y ∈ X.2)) (· ∈ A) ≤ Δ) →
    (Pl.card : ℝ)*(Δ*((k : ℝ)/V.card)) + (Pr.card : ℝ)*(Δ*((l : ℝ)/W.card)) ≤ ρ/4 →
    density S Bad ≤ density S (· ∈ A)/8 →
    density S More ≤ ρ/4 →
    ∃ X ∈ S, X ∈ A ∧ Disjoint X.1 Pl ∧ Disjoint X.2 Pr ∧ ¬ Bad X ∧ ¬ More X := by
  classical
  intro S hρA hPl hPr hPlLink hPrLink hGuard hBad hMore
  let B₁ (X : Finset ℕ × Finset ℕ) := X ∈ A ∧ ¬ Disjoint X.1 Pl
  let B₂ (X : Finset ℕ × Finset ℕ) := X ∈ A ∧ ¬ Disjoint X.2 Pr
  have hsum₁ : density S B₁ ≤ (Pl.card : ℝ)*(Δ*((k : ℝ)/V.card)) := by
    have hs : S.filter B₁ ⊆ Pl.biUnion (fun y => S.filter (fun X => X ∈ A ∧ y ∈ X.1)) := by
      intro X hX
      obtain ⟨hXS,hXA,hNot⟩ := mem_filter.mp hX
      obtain ⟨y,hyX,hyP⟩ := not_disjoint_iff.mp hNot
      exact mem_biUnion.mpr ⟨y,hyP,mem_filter.mpr ⟨hXS,hXA,hyX⟩⟩
    have H := (card_le_card hs).trans card_biUnion_le
    have H' : ((S.filter B₁).card : ℝ) ≤ ∑ y ∈ Pl, ((S.filter (fun X => X ∈ A ∧ y ∈ X.1)).card : ℝ) :=
      by exact_mod_cast H
    unfold density
    have H'' := div_le_div_of_nonneg_right H' (Nat.cast_nonneg (α := ℝ) S.card)
    rw [sum_div] at H''
    refine H''.trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun y hy => accepted_left_tag_mass V W k l y (hPl hy) A Δ (hPlLink y hy))
  have hsum₂ : density S B₂ ≤ (Pr.card : ℝ)*(Δ*((l : ℝ)/W.card)) := by
    have hs : S.filter B₂ ⊆ Pr.biUnion (fun y => S.filter (fun X => X ∈ A ∧ y ∈ X.2)) := by
      intro X hX
      obtain ⟨hXS,hXA,hNot⟩ := mem_filter.mp hX
      obtain ⟨y,hyX,hyP⟩ := not_disjoint_iff.mp hNot
      exact mem_biUnion.mpr ⟨y,hyP,mem_filter.mpr ⟨hXS,hXA,hyX⟩⟩
    have H := (card_le_card hs).trans card_biUnion_le
    have H' : ((S.filter B₂).card : ℝ) ≤ ∑ y ∈ Pr, ((S.filter (fun X => X ∈ A ∧ y ∈ X.2)).card : ℝ) :=
      by exact_mod_cast H
    unfold density
    have H'' := div_le_div_of_nonneg_right H' (Nat.cast_nonneg (α := ℝ) S.card)
    rw [sum_div] at H''
    refine H''.trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun y hy => accepted_right_tag_mass V W k l y (hPr hy) A Δ (hPrLink y hy))
  let events : Fin 4 → Finset ℕ × Finset ℕ → Prop := ![B₁,B₂,Bad,More]
  have hE : ∑ i : Fin 4, density S (events i) < density S (· ∈ A) := by
    simp only [Fin.sum_univ_succ,events,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_unique,
      Fin.default_eq_zero,Finset.sum_singleton]
    have H' : 0 < density S (· ∈ A) := hρ.trans_le hρA
    have he₁ : @density _ S B₁ (fun x => Classical.propDecidable (events 0 x)) = density S B₁ :=
      congrArg (fun d => @density _ S B₁ d) (Subsingleton.elim _ _)
    have he₂ : @density _ S B₂ (fun x => Classical.propDecidable (![B₂,Bad,More] (0 : Fin 3) x)) = density S B₂ :=
      congrArg (fun d => @density _ S B₂ d) (Subsingleton.elim _ _)
    rw [he₁,he₂]
    apply (add_le_add hsum₁ (add_le_add hsum₂ (add_le_add hBad hMore))).trans_lt
    linarith only [hGuard,hρA,H']
  obtain ⟨X,hXS,hA,hXgood⟩ := pick_outside_exceptions S A (univ : Finset (Fin 4)) events hE
  have h₀ := hXgood 0 (mem_univ _)
  have h₁ := hXgood 1 (mem_univ _)
  have h₂ := hXgood 2 (mem_univ _)
  have h₃ := hXgood 3 (mem_univ _)
  exact ⟨X,hXS,hA,not_not.mp (fun h => h₀ ⟨hA,h⟩),
    not_not.mp (fun h => h₁ ⟨hA,h⟩),h₂,h₃⟩

end WindowRanks
