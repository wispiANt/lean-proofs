module

public import Joined.ActualFirstStopBudget
public import Joined.AggregatePrivateSecondMoment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The rank budget can be restricted to the private clip and its
two-row sum. The deterministic tails contribute zero. -/
theorem pair_projection_first_stop_budget_clip {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ M) :
    let I := Icc (-(M : ℤ)) L
    let Z := Ioc (-2*(M : ℤ)) (L+L)
    f.average (fun o u =>
      let i := f.cutoff o u
      |(i : ℝ)-pairProjectionFieldValue f ((chainOfOrders o).row i)|) ≤
    ∑ i ∈ I, ∑ z ∈ Z,
      f.average (fun o u => if f.cutoff o u = i then
        |(pairContainingField f z).value b ((chainOfOrders o).row i)-
          pairAvoidingExtended f (z-i) ((chainOfOrders o).row i)| else 0) := by
  classical
  intro I Z
  let I' := Icc (-(M : ℤ)) (M : ℤ)
  let Z' := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let F (i z : ℤ) := f.average (fun o u => if f.cutoff o u = i then
    |(pairContainingField f z).value b ((chainOfOrders o).row i)-
      pairAvoidingExtended f (z-i) ((chainOfOrders o).row i)| else 0)
  have hI : I ⊆ I' := fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hHi⟩
  have hZ : Z ⊆ Z' := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    exact mem_Ioc.mpr ⟨h₁,by omega⟩
  have hCut (o : ChainOrders b) (u : Fin f.count) : f.cutoff o u ∈ I :=
    mem_Icc.mpr (clippedCutoff_bounds _ _ hLo _)
  have hOutside (i : ℤ) (_ : i ∈ I') (hi : i ∉ I) :
      (∑ z ∈ Z', F i z) = 0 := by
    apply sum_eq_zero
    intro z _
    have hNo (o : ChainOrders b) (u : Fin f.count) : f.cutoff o u ≠ i :=
      fun he => hi (he ▸ hCut o u)
    simp only [F,PrivateRankTests.average,Window.expectation,hNo,if_false,mul_zero,sum_const_zero,zero_div]
  have hAbove (i : ℤ) (hi : i ∈ I) (z : ℤ) (hz : z ∈ Z') (hz' : z ∉ Z) : F i z = 0 := by
    have hZ' : 2*L < z := by
      have h := (mem_Ioc.mp hz).1
      by_contra! he
      exact hz' (mem_Ioc.mpr ⟨h,by omega⟩)
    have hJ : L < z-i := by have := (mem_Icc.mp hi).2; omega
    have hB : ¬ z-i ≤ -(M : ℤ) := by omega
    have hH (X : Row a.n) : (pairContainingField f z).value b X = 0 := by
      unfold HiddenField.value Window.expectation pairContainingField
      simp only [aggregate_trial_above_clip f z hZ',sum_const_zero,zero_div]
    have hQ₀ (X : Row a.n) : private_rank_mean f (z-i) X = 0 := by
      unfold private_rank_mean
      refine sum_eq_zero (fun u _ => ?_)
      have H := (hf.2.2 u).2.2.2.2.2.2.2.2.2.2.1 (z-i) hJ X
      dsimp only at H
      rw [H,mul_zero]
    have hQ (X : Row a.n) : pairAvoidingExtended f (z-i) X = 0 := by
      unfold pairAvoidingExtended
      rw [if_neg hB]
      split_ifs with hc
      · rfl
      · unfold pairAvoidingField HiddenField.value Window.expectation
        simp only [hQ₀,sum_const_zero,zero_div]
    unfold F PrivateRankTests.average Window.expectation
    simp only [hH,hQ,sub_self,abs_zero,ite_self,mul_zero,sum_const_zero,zero_div]
  refine (pair_projection_first_stop_budget f hf).trans_eq ?_
  change (∑ i ∈ I', ∑ z ∈ Z', F i z) = ∑ i ∈ I, ∑ z ∈ Z, F i z
  rw [← sum_subset hI hOutside]
  exact sum_congr rfl (fun i hi => (sum_subset hZ (hAbove i hi)).symm)

end WindowRanks
