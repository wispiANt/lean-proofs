module

public import EF.Challenge
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Tokushige, arXiv:2203.17158v2, pp. 1–3, 25–26, §6.1 Conjecture 2.
Repeated choices are allowed. All statements below are definitions only. -/
namespace Brace
open EF Filter
noncomputable section

def Feasible (r : ℕ) {n : ℕ} (A : Family n) : Prop :=
  Cross 1 (fun _ : Fin r => A) ∧ ∀ i : Fin n, ∃ X ∈ A, i ∉ X

def value (r : ℕ) (p : ℝ) : ℝ := p ^ r * ((r : ℝ) + 1 - r * p)

def maximum (r n : ℕ) (p : ℝ) : ℝ :=
  sSup (insert 0 {m : ℝ | ∃ A : Family n, Feasible r A ∧ μ p A = m})

def Half : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ A : Family n, Feasible r A →
    2 ^ (r + 1) * A.card ≤ (r + 2) * 2 ^ n

def Bound : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    ∀ A : Family n, Feasible r A → μ p A ≤ value r p

def Witness : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    ∃ C : PointSet n, C.card = r + 1 ∧ Feasible r (omissions C 1) ∧
      μ p (omissions C 1) = value r p

def FiniteMaximum : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    maximum r n p = value r p

def SourceLimit : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    Tendsto (fun n => maximum r n p) atTop (nhds (value r p))

end
end Brace
