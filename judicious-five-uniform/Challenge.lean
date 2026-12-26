module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Powerset

@[expose] public section

open Filter Asymptotics
namespace RankFive
variable {V : Type*}

def Uniform (E : Finset (Finset V)) : Prop := ∀ e ∈ E, e.card = 5

noncomputable def inside (E : Finset (Finset V)) (c : V → Bool) (b : Bool) : ℕ := by
  classical
  exact (E.filter fun e => ∀ v ∈ e, c v = b).card

def Bound (E : Finset (Finset V)) (t : ℝ) : Prop :=
  ∃ c : V → Bool, ∀ b, (inside E c b : ℝ) ≤ t

def Explicit (V : Type*) : Prop :=
  ∀ E : Finset (Finset V), Uniform E →
    Bound E ((E.card : ℝ) / 32 + 4 * (E.card : ℝ) ^ (4 / 5 : ℝ))

def Asymptotic.{u} : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ {W : Type u} (E : Finset (Finset W)), Uniform E → Bound E ((E.card : ℝ) / 32 + r E.card)

def complete (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard 5

def Sharp : Prop :=
  ∀ a : ℝ, a < 1 / 32 → ∀ r : ℕ → ℝ, r =o[atTop] (fun m : ℕ => (m : ℝ)) →
    ∀ᶠ n in atTop, ¬ Bound (complete n) (a * (complete n).card + r (complete n).card)
end RankFive


/-! Bollobás and Scott, Problems and results on judicious partitions,
display (14), for five-element edges and two classes. -/

namespace RankFive

theorem partition (V : Type*) : Explicit V := by
  sorry

theorem asymptotic_bound.{u} : Asymptotic.{u} := by
  sorry

theorem optimal : Sharp := by
  sorry

end RankFive
