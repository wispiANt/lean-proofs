module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Window.Pairs
noncomputable section

/-- A fixed smooth cutoff which is constant on both tails has a single
finite bound on its derivatives through any prescribed finite order. -/
theorem compact_profile_jet_bound (f : ℝ → ℝ) (N : ℕ) (hf : ContDiff ℝ N f)
    (R value : ℝ) (hR : 0 ≤ R) (hconst : ∀ t, R < |t| → f t = value) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ t, ‖iteratedFDeriv ℝ i f t‖ ≤ C := by
  have hb (i : ℕ) (hi : i ≤ N) :
      ∃ K : ℝ, ∀ t ∈ Icc (-R) R, ‖iteratedFDeriv ℝ i f t‖ ≤ K := by
    have hc := (hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩) hc.continuousOn
    exact ⟨_, fun x hx => hmax hx⟩
  classical
  let g (i : ℕ) : ℝ := if h : i ≤ N then Classical.choose (hb i h) else 0
  let C := |value| + ∑ i ∈ Finset.range (N+1), max 0 (g i)
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro i hi t
  by_cases ht : t ∈ Icc (-R) R
  · have hh := Classical.choose_spec (hb i hi) t ht
    have hsel : Classical.choose (hb i hi) = g i := by simp [g,hi]
    rw [hsel] at hh
    refine hh.trans ((le_max_right (0 : ℝ) (g i)).trans ?_)
    exact (Finset.single_le_sum (f := fun i => max 0 (g i)) (fun _ _ => le_max_left _ _)
      (Finset.mem_range.mpr (by omega : i < N+1))).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  · have ht' : R < |t| := lt_of_not_ge (fun hh => ht (abs_le.mp hh))
    have ho : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
    have he : f =ᶠ[𝓝 t] (fun _ => value) := by
      filter_upwards [ho.mem_nhds ht'] with s hs using hconst s hs
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    by_cases heq : i = 0
    · rw [heq, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    · rw [iteratedFDeriv_const_of_ne heq, Pi.zero_apply, norm_zero]
      exact hC

end
end Window.Pairs
