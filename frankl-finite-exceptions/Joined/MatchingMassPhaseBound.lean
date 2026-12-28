module

public import Joined.MatchingActiveMass
public import Joined.MatchingNoiseOutcomes

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem integer_distance_sq_neg (t : ℝ) : integerDistanceSq (-t) = integerDistanceSq t := by
  have h (u : ℝ) : integerDistanceSq (-u) ≤ integerDistanceSq u := by
    have he : -u-((-(round u) : ℤ) : ℝ) = -(u-(round u : ℤ)) := by push_cast; ring
    have H := round_le (-u) (-(round u))
    rw [he,abs_neg] at H
    unfold integerDistanceSq
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  exact le_antisymm (h t) (by simpa using h (-t))

/-- At the paper's matching swap rate, the conditional phase of the
actual linear-score change contracts by the exponential of the active
mass on the observed row. -/
theorem matching_active_mass_phase_bound {n k : ℕ} (c : Fin n → ℝ)
    (S : ℝ) (hS : 1 ≤ S) (π : Equiv.Perm (Fin n)) (X : SlicePoint n k) :
    let p := 1/(((4 : ℕ) : ℝ)*S^2)
    let L := (consecutiveMatching n π).map (fun e =>
      relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2))
    ‖((matchingNoiseOutcomes p L).map (fun y => (y.2 : ℂ)*roundingPhase
        (score c (y.1 X).val-score c X.val))).sum‖ ≤
      Real.exp (-matchingActiveMass c S π X.val) := by
  classical
  intro p L
  have hS₀ : 0 < S^2 := sq_pos_of_pos (by linarith)
  have hp : p ∈ Set.Icc 0 (1/2 : ℝ) := by
    refine ⟨by dsimp [p]; positivity,?_⟩
    dsimp [p]
    apply (div_le_iff₀ (mul_pos (by norm_num) hS₀)).mpr
    nlinarith only [hS,sq_nonneg (S-1)]
  rw [matching_noise_outcomes_phase p L (fun Y => roundingPhase (score c Y.val-score c X.val)) X]
  have H := matching_linear_phase_contraction c (consecutiveMatching n π) p hp
    (consecutive_matching_pairwise n π) X
  dsimp only at H
  refine H.trans_eq ?_
  apply congrArg Real.exp
  congr 1
  unfold consecutiveMatching matchingActiveMass
  rw [List.map_ofFn,List.sum_ofFn,mul_sum]
  apply sum_congr rfl
  intro i _
  let x := π (consecutiveMatchingEmbedding n (i,false))
  let y := π (consecutiveMatchingEmbedding n (i,true))
  change 4*p*integerDistanceSq ((c y-c x)*((if x ∈ X.val then (1 : ℝ) else 0)-
      (if y ∈ X.val then 1 else 0))) =
    if (x ∈ X.val ∧ y ∉ X.val) ∨ (x ∉ X.val ∧ y ∈ X.val)
    then matchingPairWeight c S x y else 0
  unfold matchingPairWeight
  by_cases hx : x ∈ X.val <;> by_cases hy : y ∈ X.val
  · simp [hx,hy,integerDistanceSq]
  · simp only [hx,hy,ite_true,ite_false,sub_zero,mul_one,true_and,false_and,or_false]
    rw [show c y-c x = -(c x-c y) by ring,integer_distance_sq_neg]
    unfold integerDistanceSq
    dsimp only [p]
    simp [div_eq_mul_inv, ← mul_assoc, mul_comm, mul_left_comm, ne_of_gt hS₀]
  · simp only [hx,hy,ite_true,ite_false,zero_sub,true_and,false_and,false_or]
    rw [show (c y-c x)* -(1 : ℝ) = c x-c y by ring]
    unfold integerDistanceSq
    dsimp only [p]
    simp [div_eq_mul_inv, ← mul_assoc, mul_comm, mul_left_comm, ne_of_gt hS₀]
  · simp [hx,hy,integerDistanceSq]

end WindowRanks
