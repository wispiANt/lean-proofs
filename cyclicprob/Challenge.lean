module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
namespace Spectrum

/-- Definition 1.1, with the full ordered square as sample space. -/
noncomputable def probability (G : Type) [Group G] [Fintype G] : ℚ := by
  classical
  exact ((Finset.univ.filter fun p : G × G =>
    IsCyclic (Subgroup.closure ({p.1, p.2} : Set G))).card : ℚ) / (Fintype.card G : ℚ)^2

def values : Set ℝ := {x | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
  (probability G : ℝ) = x}

def limits : Set ℝ := {x | AccPt x (Filter.principal values)}

theorem no_interval : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ closure values := by
  sorry

theorem isolated_limit : ∃ x ∈ limits, ¬ AccPt x (Filter.principal limits) := by
  sorry

end Spectrum
