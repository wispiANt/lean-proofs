module

public import NCK.Step
public import NCK.Statement

@[expose] public section

/-! The words `N_d`: their colours, their multiplicities and their levels. -/

namespace NecklaceCuts

theorem family_succ (d o : ℕ) : family (d + 1) o =
    let C : ℕ → List ℕ := fun i => family d (o + 2 + i * numColours d)
    nest o o o o o o (o + 1) (o + 1) o o (C 0 ++ (C 1 ++ C 2)) (C 3 ++ (C 4 ++ C 5))
      (C 6 ++ (C 7 ++ C 8)) := rfl

theorem mem_nest {σ : Type*} {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : σ} {A B C : List σ} {x : σ} :
    x ∈ nest x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ A B C ↔
      x ∈ [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C := by
  rw [(nest_perm ..).mem_iff]; simp only [List.mem_append]

theorem mem_family (d : ℕ) : ∀ o x, x ∈ family d o ↔ o ≤ x ∧ x < o + numColours d := by
  induction d with
  | zero => intro o x; simp [family, numColours]; omega
  | succ d ih =>
    intro o x
    rw [family_succ]
    simp only [mem_nest, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false, numColours]
    omega

theorem family_colours (d o : ℕ) : (family d o).toFinset.card = numColours d := by
  have : (family d o).toFinset = Finset.Ico o (o + numColours d) := by
    ext x; simp [mem_family]
  rw [this, Nat.card_Ico]; omega

theorem four_numColours (d : ℕ) : 4 * numColours d + 1 = 9 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ, ← ih, numColours]; ring

theorem numColours_eq (d : ℕ) : numColours d = (9 ^ (d + 1) - 1) / 4 := by
  have := four_numColours d; omega

theorem numColours_even (d : ℕ) : numColours d % 2 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [numColours]; omega

theorem family_necklace (d : ℕ) : ∀ o, IsNecklace (family d o) := by
  induction d with
  | zero =>
    intro o c
    simp only [family, List.count_cons, List.count_nil]
    by_cases h : o = c <;> by_cases h' : o + 1 = c <;> simp [h, h'] <;> decide
  | succ d ih =>
    intro o c
    rw [family_succ]
    dsimp only
    rw [(nest_perm ..).count_eq]
    simp only [List.count_append]
    refine Even.add ?_ (((ih _ c).add ((ih _ c).add (ih _ c))).add
      (((ih _ c).add ((ih _ c).add (ih _ c))).add ((ih _ c).add ((ih _ c).add (ih _ c)))))
    simp only [List.count_cons, List.count_nil]
    by_cases h : o = c <;> by_cases h' : o + 1 = c <;> simp [h, h'] <;> decide

/-- The levels run `(2, 2), (4, 2), (4, 4), (6, 4), …`. -/
theorem family_good (d : ℕ) : ∀ o, ∃ z,
    Good (family d o) (numColours d) (2 + 2 * ((d + 1) / 2)) (2 + 2 * (d / 2)) z := by
  induction d with
  | zero => intro o; exact ⟨_, base_good (a := o) (b := o + 1) (by omega)⟩
  | succ d ih =>
    choose z hz using ih
    intro o
    have h := nest_good (a := o) (b := o + 1) (numColours_even d) (by omega)
      ⟨by omega, ?_, ?_, ?_, ?_⟩
      ⟨hz (o + 2 + 0 * numColours d), hz (o + 2 + 1 * numColours d),
        hz (o + 2 + 2 * numColours d), ?_, ?_⟩
      ⟨hz (o + 2 + 3 * numColours d), hz (o + 2 + 4 * numColours d),
        hz (o + 2 + 5 * numColours d), ?_, ?_⟩
      ⟨hz (o + 2 + 6 * numColours d), hz (o + 2 + 7 * numColours d),
        hz (o + 2 + 8 * numColours d), ?_, ?_⟩
    · rw [show min (2 + 2 * ((d + 1) / 2)) (2 + 2 * (d / 2)) + 2 = 2 + 2 * ((d + 1 + 1) / 2) by omega,
        show min (2 + 2 * ((d + 1) / 2)) (2 + 2 * (d / 2) + 2) = 2 + 2 * ((d + 1) / 2) by omega] at h
      exact ⟨_, h⟩
    all_goals
      simp only [List.mem_append, mem_family]
      omega

end NecklaceCuts
