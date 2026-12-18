module

public import Nikiforov.Balanced
public import Nikiforov.Indicators
public import Nikiforov.Transfer
public import Nikiforov.Balance
public import Nikiforov.Norm
public import Nikiforov.Secant
public import Nikiforov.Integral
public import Nikiforov.Cloning
public import Nikiforov.Replace
public import Nikiforov.Completion
public import Nikiforov.Density
public import Nikiforov.Quartic
public import Nikiforov.Certificate
public import Nikiforov.Bipartite
public import Nikiforov.Partition
public import Nikiforov.Fill

/-! Nikiforov 4.48 and the forbidden-clique extension. -/
public section
namespace Nikiforov

theorem cliqueFree :
    CliqueFreeTarget := by
  intro n r p hr hn hp G hG
  exact cliqueFree_of_steps (by linarith) (Balanced.balanced (by omega) hn (by linarith)) (Cloning.clone hp) hG

theorem colorable_ge_three {n r : ℕ} {p : ℝ} (hr : 2 ≤ r) (hn : r ≤ n) (hp : 3 ≤ p)
    (G : SimpleGraph (Fin n)) (hG : G.Colorable r) : UniqueMaximum (schatten p) r G :=
  cliqueFree hr hn hp G (hG.cliqueFree (Nat.lt_succ_self r))

theorem colorable_reduction
    (fill : ∀ {n r : ℕ} {p : ℝ}, 3 ≤ r → r ≤ n → 2 < p → p < 3 → CompletionStep n r p) :
    Conjecture448 := by
  intro n r p hr hn hp G hG
  rcases hr.eq_or_lt with h | h
  · subst r
    exact bipartite hp hG
  have bal := Balanced.balanced (show 0 < r by omega) hn hp
  rcases lt_or_ge p 3 with hl | hl
  · exact colorable_of_completion (by linarith) hn bal (fill h hn hp hl) hG
  exact cliqueFree_of_steps (by linarith) bal (Cloning.clone hl) (hG.cliqueFree (Nat.lt_succ_self r))

end Nikiforov
