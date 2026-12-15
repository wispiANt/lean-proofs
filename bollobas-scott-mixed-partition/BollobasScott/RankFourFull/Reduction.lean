module

public import BollobasScott.RankFourFull.ChainFamily
public import BollobasScott.RankFourFull.BoxMap

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

/-- Every odd feedback u with |u| ≤ 237/500 that is not identically zero admits a reversal-symmetric self-consistent law. -/
theorem self_consistent (small : ∀ s, |u s| ≤ 237/500) (odd : ∀ s, u (reverse s) = -u s)
    (nz : ∃ s, u s ≠ 0) :
    ∃ μ, Fixed u μ ∧ ∀ s, μ (reverse s) = μ s := by
  obtain ⟨law,ct,st,supp,sym⟩ := Chain.family V u small odd
  exact fixed_of_family (closed_box V) small nz law ct st supp sym

/-- Only real scalar inequalities remain as inputs to this finite reduction. -/
theorem finite_of_scalar (cert : ScalarChecks) : FiniteProblem :=
  finite_of_checks (fun X _ _ => closed_box X) Chain.family cert

theorem good_of_scalar (cert : ScalarChecks) : Good 2 1 4 :=
  good_of_finite (finite_of_scalar cert)

theorem published_of_scalar (cert : ScalarChecks) : AsymptoticBound 4 :=
  published_of_finite (finite_of_scalar cert)

example : BoxProperty (Fin 0) := closed_box _
example : ∃ d ∈ scoreBox (Fin 2) 1, (fun i => -d i) = d := by
  apply closed_box (Fin 2) 1 zero_lt_one (fun d i => -d i)
  · exact (continuous_pi fun i => (continuous_apply i).neg).continuousOn
  intro d hd
  constructor
  · intro i
    exact neg_le_neg (hd.2 i)
  intro i
  exact neg_le.mp (hd.1 i)

end
end BollobasScott.RankFour.Full
