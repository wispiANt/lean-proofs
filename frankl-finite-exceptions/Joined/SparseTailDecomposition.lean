module

public import Mathlib.Algebra.BigOperators.Intervals
public import Joined.SparseCoreProbability

@[expose] public section

/-! Reindex the two one-sided tails of the split law and track their
mass outside the local expansion. -/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

private theorem split_count_law_tail_sum {l h s k : ℕ} (hh : h ≤ l) (hs : s ≤ l) (hk : k ≤ h)
    (right : Bool) (P : ℕ → Prop) [DecidablePred P] :
    let N := if right then h+1-k else k+1
    let f (j : ℕ) := if right then k+j else k-j
    (splitCountLaw l h s).real {y | (if right then k ≤ y else y ≤ k) ∧ P y} =
      ∑ j ∈ range N, if P (f j) then splitAtom l s h (f j) else 0 := by
  intro N f
  let ν := splitCountLaw l h s
  have : IsProbabilityMeasure ν := split_count_law_prob hh _
  have hcover : ν.real (↑(range (h+1)) : Set ℕ)ᶜ = 0 := by
    rw [measureReal_compl MeasurableSet.of_discrete, split_count_total_mass hh]
    simp [measureReal_def]
  let S : Set ℕ := {y | (if right then k ≤ y else y ≤ k) ∧ P y}
  let s₀ := if right then Ico k (h+1) else range (k+1)
  have he : S \ (↑(range (h+1)) : Set ℕ)ᶜ = ↑(s₀.filter P) := by
    ext y
    cases right
    · change ((y ≤ k ∧ P y) ∧ ¬ ¬ y ∈ range (h+1)) ↔ y ∈ (range (k+1)).filter P
      simp only [not_not,mem_range,mem_filter,Nat.lt_succ_iff]
      exact ⟨fun h => h.1,fun h => ⟨h,h.1.trans hk⟩⟩
    · change ((k ≤ y ∧ P y) ∧ ¬ ¬ y ∈ range (h+1)) ↔ y ∈ (Ico k (h+1)).filter P
      simp only [not_not,mem_range,mem_filter,mem_Ico]
      tauto
  have hS : ν.real S = ν.real (↑(s₀.filter P)) := by
    rw [← he, measureReal_sdiff_null hcover]
  change ν.real S = _
  rw [hS, ← sum_measureReal_singleton, sum_filter]
  simp only [ν, split_count_law_atom hs]
  cases right
  · simpa [s₀,N,f,Nat.add_sub_cancel] using
      (sum_range_reflect (fun j => if P j then splitAtom l s h j else 0) (k+1)).symm
  · simp [s₀,N,f,sum_Ico_eq_sum_range]

/-- Each one-sided tail is the sum of central atoms on its half-lattice
plus a nonnegative remainder bounded by the two-sided outer mass. -/
theorem split_count_tail_decomposition {l h s k : ℕ}
    (hh : h ≤ l) (hs : s ≤ l) (hk : k ≤ h) (c : ℝ) (hc : 0 ≤ c)
    (right : Bool) :
    let μ := (h : ℝ)*s/l
    let N := if right then h+1-k else k+1
    let f (j : ℕ) := if right then k+j else k-j
    let S := (range N).filter (fun j : ℕ => |(f j : ℝ)-μ| < c*h)
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ 2*Real.exp (-(c^2*h/8)) ∧
      (splitCountLaw l h s).real (if right then Set.Ici k else Set.Iic k) =
        (∑ j ∈ S, splitAtom l s h (f j))+R := by
  intro μ N f S
  let ν := splitCountLaw l h s
  have : IsProbabilityMeasure ν := split_count_law_prob hh _
  let A := {y : ℕ | (if right then k ≤ y else y ≤ k) ∧ |(y : ℝ)-μ| < c*h}
  let B := {y : ℕ | (if right then k ≤ y else y ≤ k) ∧ c*h ≤ |(y : ℝ)-μ|}
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun y hy hz => not_lt_of_ge hz.2 hy.2)
  have hu : A ∪ B = if right then Set.Ici k else Set.Iic k := by
    ext y
    cases right <;> simp only [A,B,Bool.false_eq_true,↓reduceIte,Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_Ici,Set.mem_Iic] <;> by_cases h : |(y : ℝ)-μ| < c*h <;> simp_all [not_lt]
  have hC : ν.real A = ∑ j ∈ S, splitAtom l s h (f j) := by
    have he := split_count_law_tail_sum hh hs hk right (fun y : ℕ => |(y : ℝ)-μ| < c*h)
    change ν.real A = ∑ j ∈ range N, if |(f j : ℝ)-μ| < c*h then splitAtom l s h (f j) else 0 at he
    exact he.trans (sum_filter _ _).symm
  have hB : ν.real B ≤ 2*Real.exp (-(c^2*h/8)) :=
    (measureReal_mono (s₁ := B) (fun y hy => hy.2)).trans (split_count_law_outer_tail hh hs c hc)
  exact ⟨ν.real B,measureReal_nonneg,hB,by rw [← hu,measureReal_union hd MeasurableSet.of_discrete,hC]⟩

end Diffuse
