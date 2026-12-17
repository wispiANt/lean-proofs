module
public import Biclique
public section
namespace Biclique
variable {L R C : Type}

theorem universal [Fintype C] (f : L → R → C) (x : L) (y : R) :
    ∃ T, Covers f T ∧ T.card ≤ 2 * Fintype.card C - 1 := endpoint f x y

theorem words (M : ℕ) (h : 100*rank^2 ≤ M) :
    Obstruction (rank*small*M) := wordConstruction M h

theorem progression (M : ℕ) (h : 100*rank^2 ≤ M) :
    Sharp (rank*small*M) := fromWords (words M h)

theorem counterexample : ¬ GyárfásLehel :=
  refute largeEnough (progression _ le_rfl)

theorem eventual : ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    IsLeast {b | Budget k b} (2*k-1) ∧ Sharp k := eventual_of_layouts layouts

end Biclique
