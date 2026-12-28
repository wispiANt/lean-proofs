module

public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter
open scoped Topology

namespace Bounded45

/-- A sequence of deficits either diverges or has a constant subsequence. -/
theorem deficitSubsequence (d : ℕ → ℕ) :
    Tendsto d atTop atTop ∨
      ∃ D : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, d (φ i) = D := by
  classical
  by_cases h : Tendsto d atTop atTop
  · exact Or.inl h
  · right
    rw [tendsto_atTop] at h
    push Not at h
    obtain ⟨B, hB⟩ := h
    have hb : ∃ᶠ i in atTop, ∃ D ∈ Finset.range B, d i = D :=
      hB.mono fun i hi => ⟨d i, Finset.mem_range.mpr hi, rfl⟩
    obtain ⟨D, -, hD⟩ := (Finset.frequently_exists (Finset.range B)).mp hb
    obtain ⟨φ, hφ, hEq⟩ := extraction_of_frequently_atTop hD
    exact ⟨D, φ, hφ, hEq⟩

/-- Extract the finite limit of t/r before splitting on the deficit. -/
theorem ratioSubsequence {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ᶠ i in atTop, f i ∈ Set.Icc lo hi) :
    ∃ L ∈ Set.Icc lo hi, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 L) :=
  isCompact_Icc.tendsto_subseq' h.frequently

end Bounded45
