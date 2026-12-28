module

public import Joined.PairProjectionFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The actual first-stop approximation reduces to the sum of the
conditional discrepancies at each pair of observed ranks. -/
theorem pair_projection_first_stop_budget {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) :
    let I := Icc (-(M : ℤ)) (M : ℤ)
    let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    f.average (fun o u =>
      let i := f.cutoff o u
      |(i : ℝ)-pairProjectionFieldValue f ((chainOfOrders o).row i)|) ≤
    ∑ i ∈ I, ∑ z ∈ Z,
      f.average (fun o u => if f.cutoff o u = i then
        |(pairContainingField f z).value b ((chainOfOrders o).row i)-
          pairAvoidingExtended f (z-i) ((chainOfOrders o).row i)| else 0) := by
  classical
  intro I Z
  let A (o : ChainOrders b) (i z : ℤ) :=
    |(pairContainingField f z).value b ((chainOfOrders o).row i)-
      pairAvoidingExtended f (z-i) ((chainOfOrders o).row i)|
  have hClip (o : ChainOrders b) (u : Fin f.count) : f.cutoff o u ∈ I := by
    have hV := hf.2.2 u
    have hL₀ : -(M : ℤ) ≤ L := hV.2.2.2.2.2.2.1
    have hL₁ : L ≤ M := hV.2.2.2.2.2.2.2.1
    have h := clippedCutoff_bounds (-(M : ℤ)) L hL₀
      (fun i => f.test u i ((chainOfOrders o).row i) = true)
    exact mem_Icc.mpr ⟨h.1,h.2.trans hL₁⟩
  have hPoint (o : ChainOrders b) (u : Fin f.count) :
      |(f.cutoff o u : ℝ)-pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u))| ≤
      ∑ i ∈ I, ∑ z ∈ Z, if f.cutoff o u = i then A o i z else 0 := by
    have H := pair_projection_first_stop_discrepancy f (f.cutoff o u) (hClip o u)
      ((chainOfOrders o).row (f.cutoff o u))
    refine H.trans_eq ?_
    rw [sum_eq_single_of_mem (f.cutoff o u) (hClip o u)]
    · simp [A,Z]
    · intro i _ hi
      simp [Ne.symm hi]
  have hO (o : ChainOrders b) :
      (∑ u, f.weight u*|(f.cutoff o u : ℝ)-
        pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u))|) ≤
      ∑ i ∈ I, ∑ z ∈ Z, ∑ u, f.weight u*(if f.cutoff o u = i then A o i z else 0) := by
    refine (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hPoint o u) (hf.1 u))).trans_eq ?_
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  simp only [PrivateRankTests.average,Window.expectation,← expect_eq_sum_div_card]
  simp only [← expect_sum_comm]
  exact expect_le_expect (fun o _ => hO o)

end WindowRanks
