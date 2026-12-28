module

public import Joined.MatchingLabelKernel

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem phase_sum_mul (x y : ℝ) : roundingPhase (x+y) = roundingPhase x*roundingPhase y := by
  unfold roundingPhase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The conditional phase of the actual two label permutations
factors over the two independent matching coin sets. -/
theorem matching_joint_label_phase {n m k l : ℕ}
    (c : Fin n → ℝ) (d : Fin m → ℝ) (S : ℝ)
    (π o : Equiv.Perm (Fin n)) (τ q : Equiv.Perm (Fin m))
    (X : SlicePoint n k) (Y : SlicePoint m l)
    (hX : X.val = orderedPrefix o k) (hY : Y.val = orderedPrefix q l) :
    let p := 1/(((4 : ℕ) : ℝ)*S^2)
    let u (σ : Equiv.Perm (Fin n)) :=
      score c (orderedPrefix (o.trans σ) k)-score c (orderedPrefix o k)
    let v (σ : Equiv.Perm (Fin m)) :=
      score d (orderedPrefix (q.trans σ) l)-score d (orderedPrefix q l)
    (∑ σ : Equiv.Perm (Fin n), ∑ ω : Equiv.Perm (Fin m),
      ((matchingLabelWeight p π σ*matchingLabelWeight p τ ω : ℝ) : ℂ)*roundingPhase (u σ+v ω)) =
    matchingLinearPhase c S π X*matchingLinearPhase d S τ Y := by
  intro p u v
  have hOne {n k : ℕ} (c : Fin n → ℝ) (π o : Equiv.Perm (Fin n)) (X : SlicePoint n k)
      (hX : X.val = orderedPrefix o k) :
      (∑ σ : Equiv.Perm (Fin n), (matchingLabelWeight p π σ : ℂ)*roundingPhase
        (score c (orderedPrefix (o.trans σ) k)-score c (orderedPrefix o k))) =
        matchingLinearPhase c S π X := by
    exact (matching_label_weight_expectation p π (fun σ => roundingPhase
      (score c (orderedPrefix (o.trans σ) k)-score c (orderedPrefix o k)))).trans
      (matching_order_phase c S π o X hX)
  have hP (σ : Equiv.Perm (Fin n)) (ω : Equiv.Perm (Fin m)) :
      ((matchingLabelWeight p π σ*matchingLabelWeight p τ ω : ℝ) : ℂ)*roundingPhase (u σ+v ω) =
        ((matchingLabelWeight p π σ : ℂ)*roundingPhase (u σ))*
          ((matchingLabelWeight p τ ω : ℂ)*roundingPhase (v ω)) := by
    rw [Complex.ofReal_mul,phase_sum_mul]
    ring
  simp only [hP,← mul_sum,← sum_mul]
  rw [hOne c π o X hX,hOne d τ q Y hY]

end WindowRanks
