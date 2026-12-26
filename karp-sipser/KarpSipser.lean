module

public import KSStatement
public import KSLocalMoment

@[expose] public section

/-!
# Exact bipartite Karp–Sipser matching bound away from the critical value

Theorem `KarpSipser.exact_matching` gives the bipartite matching prediction
in §13.1 of Glasgow–Kwan–Sah–Sawhney (arXiv:2303.05435v1).
See KSStatement for the explicit Bernoulli sum and the quantification
over all legal terminal peeling sequences.
-/
namespace KarpSipser
open KS KSRandom KSAssembly KSAttachment Filter Topology

theorem good_law {c : ℝ} (hc : 0 ≤ c) : GoodLaw c := by
  intro t η he z hz
  unfold Cost
  simp only [not_le]
  exact KSLocal.good_tail hc t he hz

theorem hit_law {c : ℝ} (hc : 0 ≤ c) : HitLaw c := by
  intro t η he z hz
  unfold Cost FewHits
  simp only [not_le]
  exact KSLocal.double_tail hc t he hz

/-- For fixed nonnegative c ≠ e, the maximum matching size equals n minus
the larger terminal isolate count with probability tending to one. -/
theorem exact_matching_canonical (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => probability n (c/n) (fun E =>
      nu E = n - max (iso E) (iso (rev E)))) atTop (𝓝 1) := by
  simp_rw [probability_eq]
  change Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n => Exact n (net s))) _ _
  rcases hc.eq_or_lt with h | h
  · subst c
    simp only [zero_case]
    exact tendsto_const_nhds
  exact finish h hne (good_law hc) (hit_law hc)

/-- The same conclusion simultaneously for every legal order. Capping
the probability at one makes the graph law valid also for small n. -/
theorem exact_matching (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => probability n (min 1 (c/n)) Attains) atTop (𝓝 1) := by
  have h := exact_matching_canonical c hc hne
  simp_rw [probability_eq] at h
  exact h.congr' (eventually_equal c).symm

#print axioms exact_matching_canonical
#print axioms exact_matching
end KarpSipser
