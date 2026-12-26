module

public import CrossUniform.Dense
public import CrossUniform.Diagonal
public import CrossUniform.Half

@[expose] public section

namespace CrossUniform

/-- What remains after the elementary reductions. No shiftedness,
nonemptiness, or ordering of the two family sizes is assumed. -/
def Interior : Prop :=
  ∀ n k t : ℕ, 1 ≤ t → t < k → k ≤ n → 2*k < n+t → ¬(t = 1 ∧ n = 2*k) →
    ∀ A B : Family n,
      (admissible k t A B → A.card * B.card ≤ C n k t ^ 2) ∧
      ((admissible k t A B ∧ A.card * B.card = C n k t ^ 2) ↔
        ∃ (j : ℕ) (S : Finset (Fin n)), optimal n k t j ∧ S.card = t + 2*j ∧
          A = model k t j S ∧ B = model k t j S)

theorem reduce (main : Interior) : TheoremOne := by
  intro n k t ht htk hk
  have pairs (A B : Family n) :
      (admissible k t A B → A.card * B.card ≤ C n k t ^ 2) ∧
      ((admissible k t A B ∧ A.card * B.card = C n k t ^ 2) ↔ extremal k t A B) := by
    rcases le_or_gt (n+t) (2*k) with hd | hd
    · exact dense htk hk hd A B
    by_cases hx : t = 1 ∧ n = 2*k
    · obtain ⟨rfl,hn⟩ := hx
      exact half htk hn A B
    rcases htk.eq_or_lt with he | hl
    · subst t
      exact diagonal hk hd hx A B
    rw [extremal, ite_eq_right hd.not_ge, ite_eq_right hx]
    exact main n k t ht hl hk hd hx A B
  exact ⟨attainment htk hk, fun A B => (pairs A B).1, fun A B => (pairs A B).2⟩

end CrossUniform
