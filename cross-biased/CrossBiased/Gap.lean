module

public import CrossBiased.Benchmark

@[expose] public section
open Filter Topology Real Finset
namespace CrossBiased
noncomputable section
theorem split_tail {m k : ℕ} (hk : k ≤ m) (x : ℝ) :
    tail m x (k+1) = tail m x k - bin m x k := by
  have e : bin m x k = ∑ i ∈ range (m+1), if k = i then bin m x i else 0 := by
    simp [Nat.lt_succ_of_le hk]
  rw [e,tail,tail,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy k i with a|a|a
  · simp [a.ne,a.le,show k+1 ≤ i by omega]
  · simp [a]
  · simp [a.ne',a.not_ge,show ¬ k+1 ≤ i by omega]

def reject (t m : ℕ) := boundary t (leftBias t) m * (1-leftBias t m)^2
def accept (t m : ℕ) := boundary t (rightBias t) m * rightBias t m^2

variable {t : ℕ} (ht : 2 ≤ t)
include ht
theorem endpoints : between t (leftBias t) ∧ between t (rightBias t) := by
  have e := (eventually_ge_atTop t).mono fun _ h => (bias_order ht h).2.1.le
  exact ⟨e.mono fun _ a => ⟨le_rfl,a⟩,e.mono fun _ a => ⟨a,le_rfl⟩⟩

theorem correction :
    Tendsto (fun m : ℕ => (m:ℝ)*(accept t m-reject t m)) atTop (𝓝 0) := by
  have a := (edge_error ht (endpoints ht).1).sub (edge_error ht (endpoints ht).2)
  have b : Tendsto (rightBias t) atTop (𝓝 (1/2)) := bias_tendsto (-1)
  have c : Tendsto (leftBias t) atTop (𝓝 (1/2)) := bias_tendsto 1
  have d := (edge_limit ht (endpoints ht).1).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have e := (a.mul (b.pow 2)).add ((d.mul_const (1-(t:ℝ))).mul
    ((b.add (tendsto_const_nhds (x := (1:ℝ)))).sub c))
  norm_num at e
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  simp only [accept,reject,
    mul_div_cancel_left₀ _ (show √(m:ℝ) ≠ 0 by positivity)]
  have he : (m:ℝ)*(rightBias t m + leftBias t m - 1) = 1-(t:ℝ) := by
    unfold rightBias leftBias bias
    field_simp
    ring
  rw [←he]
  ring

theorem correction_weighted :
    Tendsto (fun m : ℕ => (m:ℝ)*(accept t m-reject t m)*tail m (leftBias t m) (edge t m))
      atTop (𝓝 0) := by
  apply (correction ht).zero_mul_isBoundedUnder_le
  refine ⟨1,?_⟩
  change ∀ᶠ m in atTop, ‖tail m (leftBias t m) (edge t m)‖ ≤ 1
  filter_upwards [eventually_ge_atTop t] with m hm
  obtain ⟨a,b,c⟩ := bias_order ht hm
  have e := mgf_bound m (m-edge t m) a (b.trans c) (le_refl 1)
  simp only [Real.norm_eq_abs,tail_H m _ _ (show edge t m ≤ m by unfold edge; omega),
    abs_of_nonneg e.1]
  simpa using e.2


/-- The scaled gap converges along all m. The benchmark is a length-m block when m ≥ t+1 and m ≡ t−1 (mod 2). -/
theorem benchmark_gap :
    Tendsto (fun m : ℕ => (m:ℝ)*(score (leftBias t m) (rightBias t m) (witness m t) -
      benchmark t m)) atTop (𝓝 (1/(8*π))) := by
  have b : Tendsto (rightBias t) atTop (𝓝 (1/2)) := bias_tendsto (-1)
  have c : Tendsto (leftBias t) atTop (𝓝 (1/2)) := bias_tendsto 1
  have r := edge_limit ht (endpoints ht).2
  have a := (edge_limit ht (endpoints ht).1).mul
    (((tendsto_const_nhds (x := (1:ℝ))).sub c).pow 2)
  have d := (correction_weighted ht).add (a.mul
    ((r.sub (tail_difference ht)).sub (r.mul (b.pow 2))))
  have he : 0 + √(2/π)*(1-1/2)^2*(√(2/π)-√(2/π)/2-√(2/π)*(1/2)^2) = 1/(8*π) := by
    linear_combination (1/16 : ℝ) * Real.sq_sqrt (show 0 ≤ 2/π by positivity)
  rw [he] at d
  refine d.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  rw [witness_score m t (by omega)]
  simp only [benchmark,accept,reject,boundary,edge]
  simp only [split_tail (show (m+(t-1))/2 ≤ m by omega)]
  ring_nf
  simp only [Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

end
end CrossBiased
