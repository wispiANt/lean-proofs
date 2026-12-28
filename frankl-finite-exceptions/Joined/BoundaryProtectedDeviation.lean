module

public import Joined.BoundaryDeviation
public import Joined.TargetCompletionDensities

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

theorem product_deletion_event_density (V W : Finset ℕ) (k l : ℕ)
    (E : Finset ℕ × Finset ℕ → Prop) [DecidablePred E] :
    density (V.powersetCard k ×ˢ W.powersetCard l) E =
      partitionMean V W k l (fun X Y => if E (X,Y) then 1 else 0) := by
  classical
  let S := V.powersetCard k ×ˢ W.powersetCard l
  let A := S.filter E
  have H := product_slice_passing_density V W k l A
  have H' : density S (· ∈ A) = density S E := by
    unfold density
    have he : S.filter (· ∈ A) = S.filter E := by
      ext X
      simp [A]
    rw [he]
  change density S (· ∈ A) = partitionMean V W k l (fun X Y => if (X,Y) ∈ A then 1 else 0) at H
  rw [H'] at H
  refine H.trans ?_
  apply avg_congr
  intro X hX hXc
  apply avg_congr
  intro Y hY hYc
  have hP : (X,Y) ∈ S := mem_product.mpr ⟨mem_powersetCard.mpr ⟨hX,hXc⟩,
    mem_powersetCard.mpr ⟨hY,hYc⟩⟩
  simp [A,hP]

/-- Measuring a restricted event against the full sample can only
decrease its probability. -/
theorem density_restricted_event {Ω : Type*} (S T : Finset Ω) (hT : T ⊆ S)
    (E : Ω → Prop) [DecidablePred E] [DecidablePred (· ∈ T)] :
    density S (fun X => X ∈ T ∧ E X) ≤ density T E := by
  classical
  have H : S.filter (fun X => X ∈ T ∧ E X) = T.filter E := by
    ext X
    simp only [mem_filter]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hT h.1,h⟩⟩
  unfold density
  rw [H]
  by_cases h : T.Nonempty
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast h.card_pos)
      (by exact_mod_cast card_le_card hT)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

noncomputable def rightTaggedMean (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (y : ℕ) : ℝ :=
  partitionMean V (W.erase y) k (l-1) (fun A B => F A (insert y B))

/-- The probability that a protected right link changes too far and
its tag survives the deletion. The deviation is measured on the
population with the tag removed. -/
theorem protected_right_deviation (V W : Finset ℕ) (a b c d y : ℕ) (s γ : ℝ)
    (hab : a+b ≤ V.card) (ha : a < V.card)
    (hcd : c-1+d ≤ (W.erase y).card) (hc : c-1 < (W.erase y).card)
    (hVr : s^2*(a*b) ≤ (V.card-a)*(V.card-b))
    (hWr : s^2*((c-1 : ℕ)*d) ≤ ((W.erase y).card-(c-1 : ℕ))*((W.erase y).card-d))
    (hs : 0 < s) (hγ : 0 < γ) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A C, 0 ≤ F A C) (hF₁ : ∀ A C, F A C ≤ 1) :
    density (V.powersetCard b ×ˢ W.powersetCard d)
      (fun X => y ∉ X.2 ∧ 16/(s*Real.sqrt γ) <
        |rightTaggedMean (V \ X.1) (W \ X.2) a c F y - rightTaggedMean V W a c F y|) ≤ γ/64 := by
  classical
  let S := V.powersetCard b ×ˢ W.powersetCard d
  let T := V.powersetCard b ×ˢ (W.erase y).powersetCard d
  let E (X : Finset ℕ × Finset ℕ) := 16/(s*Real.sqrt γ) <
    |rightTaggedMean (V \ X.1) (W \ X.2) a c F y - rightTaggedMean V W a c F y|
  have H : S.filter (fun X => y ∉ X.2 ∧ E X) = S.filter (fun X => X ∈ T ∧ E X) := by
    ext X
    simp only [mem_filter,S,T,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨⟨hA,hB,hC⟩,hY,hE⟩
      exact ⟨⟨hA,hB,hC⟩,⟨hA,fun x hx => mem_erase.mpr ⟨fun h => hY (h ▸ hx),hB hx⟩,hC⟩,hE⟩
    · rintro ⟨hS,⟨_,hB,_⟩,hE⟩
      exact ⟨hS,fun H => (notMem_erase _ _) (hB H),hE⟩
  have hTS : T ⊆ S := fun X h => mem_product.mpr ⟨(mem_product.mp h).1,
    mem_powersetCard.mpr ⟨((mem_powersetCard.mp (mem_product.mp h).2).1).trans (erase_subset _ _),
      (mem_powersetCard.mp (mem_product.mp h).2).2⟩⟩
  change density S (fun X => y ∉ X.2 ∧ E X) ≤ _
  unfold density
  rw [H]
  change density S (fun X => X ∈ T ∧ E X) ≤ _
  refine (density_restricted_event S T hTS E).trans ?_
  rw [show T = _ by rfl,product_deletion_event_density]
  have HD := boundary_deletion_deviation hab ha hcd hc hVr hWr hs hγ
    (fun A B => F A (insert y B)) (fun _ _ => hF₀ _ _) (fun _ _ => hF₁ _ _)
  dsimp only at HD
  have hErase (Q : Finset ℕ) : (W \ Q).erase y = W.erase y \ Q := by ext x; simp; tauto
  simpa [E,rightTaggedMean,hErase] using HD

end WindowRanks
