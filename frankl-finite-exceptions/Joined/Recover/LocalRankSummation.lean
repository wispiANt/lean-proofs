module

public import Joined.Recover.LocalCountSums
public import Joined.Recover.LocalNegativeRanks

@[expose] public section

open Finset

namespace Window.Recover

theorem sum_rank_sides {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {J d : ℕ} (hJ : J ≤ d) :
    ∑ k ∈ range (d+1), f k =
      (∑ i ∈ range (J+1), f (J-i)) + ∑ i ∈ range (d-J), f (J+1+i) := by
  have hd : d+1=(J+1)+(d-J) := by omega
  conv_lhs => rw [hd,sum_range_add]
  congr 1
  simpa using (sum_range_reflect f (J+1)).symm

theorem sum_truncated_tail {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (D N : ℕ) :
    ∑ i ∈ range N, (if D ≤ i then f i else 0) ≤ ∑ i ∈ range N, f (D+i) := by
  rw [← sum_filter]
  have he : (∑ i ∈ (range N).filter (D ≤ ·), f i) =
      ∑ i ∈ range (N-D), f (D+i) := by
    symm
    refine sum_bij (fun i _ => D+i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    · intro i _ j _ he
      omega
    · intro i hi
      obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi
      have hi₂ := mem_range.mp hi₀
      exact ⟨i-D,mem_range.mpr (by omega),by omega⟩
    · intros
      rfl
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun i _ _ => h _)

set_option maxHeartbeats 1100000 in
/-- Sum the barrier-height bounds on nonpositive ranks, separating the
unconditional contribution of very negative offsets. -/
theorem local_barrier_negative_sum {v L H A c W : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1) (hL : v ≤ L) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (N : ℕ) (f : ℕ → ℝ)
    (hbase : ∀ i < N, f i ≤ W*Real.exp (-L*i))
    (hcond : ∀ i < N, v*i < H/2 → f i ≤ W*Real.exp (-L*i)*A*Real.exp (-c*H)) :
    ∑ i ∈ range N, f i ≤ (W/v)*(2*A*Real.exp (-c*H)+4*Real.exp (-H/4)) := by
  have hh₁ := local_negative_geometric hv hv' hL 0 N (by norm_num : (0 : ℝ) ≤ v*(0 : ℕ))
  have hh₂ := local_negative_geometric (show 0 < v/2 by positivity)
    (show v/2 ≤ 1 by linarith) (show v/2 ≤ v/2 from le_rfl) 0 N (show (0 : ℝ) ≤ (v/2)*(0 : ℕ) by norm_num)
  norm_num only [Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,one_mul,mul_one,zero_add] at hh₁ hh₂
  have ht : ∑ i ∈ range N, f i ≤
      ∑ i ∈ range N, (W*A*Real.exp (-c*H)*Real.exp (-L*i) +
        W*Real.exp (-H/4)*Real.exp (-(v/2)*i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases hh : v*i < H/2
    · have h0 : 0 ≤ W*Real.exp (-H/4)*Real.exp (-(v/2)*i) := by positivity
      have hj := hcond i hi' hh
      nlinarith only [hj,h0]
    · have hb := hbase i hi'
      have hE : Real.exp (-L*i) ≤ Real.exp (-H/4)*Real.exp (-(v/2)*i) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hf := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg i)
        linarith only [hf,not_lt.mp hh]
      have hj := mul_le_mul_of_nonneg_left hE hW
      have h0 : 0 ≤ W*A*Real.exp (-c*H)*Real.exp (-L*i) := by positivity
      nlinarith only [hb,hj,h0]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hh₁' := mul_le_mul_of_nonneg_left hh₁ (show 0 ≤ W*A*Real.exp (-c*H) by positivity)
  have hh₂' := mul_le_mul_of_nonneg_left hh₂ (show 0 ≤ W*Real.exp (-H/4) by positivity)
  refine ht.trans ((add_le_add hh₁' hh₂').trans_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
/-- A positive-rank sum with a local exponential bound and a separate
total bound for the ranks beyond the central inside size. -/
theorem local_positive_tail_sum {v b c A s : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (hb : 0 < b) (hc : 0 < c) (hcv : 4*v ≤ c) (hA : 0 ≤ A)
    (J N : ℕ) (f g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hcut : ∀ i < N, v*(i+1 : ℕ) < s → f i = 0)
    (hmid : ∀ i < N, i < J →
      f i ≤ A*Real.exp (3*v*(i+1 : ℕ)-c*min (((i+1 : ℕ) : ℝ)) (((i+1 : ℕ) : ℝ)^2*v^2/b)))
    (hfar : ∀ i < N, J ≤ i → f i ≤ g i) :
    ∑ i ∈ range N, f i ≤
      4*A*Real.exp (4*b/c)*Real.exp (-s/2)/v + ∑ i ∈ range N, g (J+i) := by
  let W := A*Real.exp (4*b/c)*Real.exp (-s/2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpos : ∑ i ∈ range N, f i ≤
      ∑ i ∈ range N, (W*Real.exp (-(v/2)*(i+1 : ℕ)) + if J ≤ i then g i else 0) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases hiJ : J ≤ i
    · rw [ite_eq_left hiJ]
      exact (hfar i hi' hiJ).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hiJ,add_zero]
      by_cases hs : v*(i+1 : ℕ) < s
      · rw [hcut i hi' hs]
        positivity
      · have he := nearby_rank_exp_envelope hv hb hc hcv (Nat.cast_nonneg (i+1))
        have hh : Real.exp (-v*(i+1 : ℕ)) ≤ Real.exp (-s/2)*Real.exp (-(v/2)*(i+1 : ℕ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [not_lt.mp hs])
        have hp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (4*b/c)).le
        calc
          _ ≤ _ := hmid i hi' (not_le.mp hiJ)
          _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hp) hA
          _ = _ := by unfold W; ring
  have hgeo := local_negative_geometric (show 0 < v/2 by positivity)
    (show v/2 ≤ 1 by linarith) (show v/2 ≤ v/2 from le_rfl) 1 N
    (show (0 : ℝ) ≤ v/2*(1 : ℕ) by positivity)
  norm_num only [neg_zero,Real.exp_zero,mul_one] at hgeo
  have he : ∑ i ∈ range N, Real.exp (-(v/2)*(i+1 : ℕ)) ≤ 2/(v/2) := by
    simpa only [add_comm] using hgeo
  rw [sum_add_distrib,← mul_sum] at hpos
  have hh := hpos.trans (add_le_add (mul_le_mul_of_nonneg_left he hW) (sum_truncated_tail hg J N))
  exact hh.trans_eq (by unfold W; ring)

end Window.Recover
