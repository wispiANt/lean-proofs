module

public import Joined.Tree.SurvivalRanks

@[expose] public section

open Finset WindowMerge
open scoped BigOperators

namespace WindowTree

/-- For the first rank indexed from the clip bottom to its top, the
shift of one in the joint cutoff law leaves only the overlap difference
at interior ranks. The boundary terms are the second marginal and zero. -/
theorem merger_boundary_sum (N : ℕ) (q q' : ℕ → ℝ) (p : ℝ)
    (h0 : q 0 = p) (h1 : q' (N+1) = 0) :
    (∑ i ∈ range (N+1), (q i-q' (i+1)))-p =
      ∑ i ∈ range N, (q (i+1)-q' (i+1)) := by
  rw [sum_sub_distrib, sum_range_succ', sum_range_succ (f := fun i => q' (i+1)),
    sum_sub_distrib, h0, h1]
  ring

/-- Summing the indicator of a positive integer cutoff gives that
cutoff, with the corresponding finite weighted expectation identity. -/
theorem nat_cutoff_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (Y : Ω → ℕ) (D : ℕ) (hY : ∀ o, Y o ≤ D) :
    (∑ o, w o * (Y o : ℝ)) =
      ∑ j ∈ range D, ∑ o, w o * (if j+1 ≤ Y o then (1 : ℝ) else 0) := by
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← mul_sum]
  congr 1
  have he : (range D).filter (fun j => j+1 ≤ Y o) = range (Y o) := by
    ext j
    simp only [mem_filter,mem_range]
    have := hY o
    omega
  rw [← sum_filter,he]
  simp

/-- Sum the joint stopping probabilities over the realized first cutoff.
Finite summation by parts then yields the mean correction in (24.2). -/
theorem greedy_mean_overlap_sum {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X Y Yref : Ω → ℕ) (N D : ℕ)
    (hx : ∀ o, X o ≤ N) (hy : ∀ o, Y o ≤ D) (href : ∀ o, Yref o ≤ D)
    (q q' : ℕ → ℕ → ℝ)
    (h0 : ∀ j, q 0 j = ∑ o, w o * (if j+1 ≤ Yref o then (1 : ℝ) else 0))
    (h1 : ∀ j, q' (N+1) j = 0)
    (hjoint : ∀ i ∈ range (N+1), ∀ j ∈ range D,
      (∑ o, w o * (if X o = i ∧ j+1 ≤ Y o then (1 : ℝ) else 0)) =
        q i j-q' (i+1) j) :
    (∑ o, w o * ((X o : ℝ)+Y o))-(∑ o, w o*(X o : ℝ))-(∑ o, w o*(Yref o : ℝ)) =
      ∑ j ∈ range D, ∑ i ∈ range N, (q (i+1) j-q' (i+1) j) := by
  have hr (j : ℕ) (hj : j ∈ range D) :
      (∑ o, w o * (if j+1 ≤ Y o then (1 : ℝ) else 0)) =
        ∑ i ∈ range (N+1), (q i j-q' (i+1) j) := by
    simp_rw [← sum_congr rfl (fun i hi => hjoint i hi j hj)]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_eq_single (X o)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun hn => (hn (mem_range.mpr (Nat.lt_succ_of_le (hx o)))).elim
  simp only [mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [nat_cutoff_mean w Y D hy, nat_cutoff_mean w Yref D href, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hr j hj, ← h0 j]
  exact merger_boundary_sum N (fun i => q i j) (fun i => q' i j) _ rfl (h1 j)

/-- The square-root marginal bounds in (24.2) produce a product of the
two centered moment scales, including when either scale is less than one. -/
theorem discrete_merger_mean_bound {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (w : Ω → ℝ) (v : Ξ → ℝ) (X : Ω → ℤ) (Y : Ξ → ℤ)
    (ilo jlo : ℤ) (N D : ℕ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hn : ∑ x, w x = 1) (hm : ∑ y, v y = 1) (mx my sx sy h C : ℝ)
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hh : 2 < h) (hC : 0 ≤ C)
    (hx : ∑ x, w x * |(X x : ℝ)-mx|^h ≤ sx^h)
    (hy : ∑ y, v y * |(Y y : ℝ)-my|^h ≤ sy^h)
    (Δ : ℕ → ℕ → ℝ)
    (hpoint : ∀ j ∈ range D, ∀ i ∈ range N, |Δ i j| ≤
      C*cutoffSurvivalSpread w (fun x => (X x : ℝ)) ((ilo : ℝ)+i+1)*
        cutoffSurvivalSpread v (fun y => (Y y : ℝ)) ((jlo : ℝ)+j+1)) :
    |∑ j ∈ range D, ∑ i ∈ range N, Δ i j| ≤ C*(2+4/(h-2))^2*sx*sy := by
  let A (i : ℕ) := cutoffSurvivalSpread w (fun x => (X x : ℝ)) ((ilo : ℝ)+i+1)
  let B (j : ℕ) := cutoffSurvivalSpread v (fun y => (Y y : ℝ)) ((jlo : ℝ)+j+1)
  let J : ℝ := 2+4/(h-2)
  have ha : (∑ i ∈ range N, A i) ≤ J*sx :=
    integer_survival_spread_bound w X ilo N hw hn mx sx h hsx hh hx
  have hb : (∑ j ∈ range D, B j) ≤ J*sy :=
    integer_survival_spread_bound v Y jlo D hv hm my sy h hsy hh hy
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hB : 0 ≤ ∑ j ∈ range D, B j := sum_nonneg fun j _ => Real.sqrt_nonneg _
  calc
    _ ≤ ∑ j ∈ range D, ∑ i ∈ range N, |Δ i j| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ j ∈ range D, ∑ i ∈ range N, C*A i*B j :=
      sum_le_sum fun j hj => sum_le_sum (hpoint j hj)
    _ = C*(∑ i ∈ range N, A i)*(∑ j ∈ range D, B j) := by
      simp only [← sum_mul, ← mul_sum]
    _ ≤ C*(J*sx)*(J*sy) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb hB (by positivity)
    _ = _ := by dsimp [J]; ring

end WindowTree
