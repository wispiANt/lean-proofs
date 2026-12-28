module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

open Filter
open scoped Topology

namespace WindowTree

/-- A tree estimate proved with any positive upper density also holds
at the exact rejection density, including when every row passes. -/
theorem tree_exact_density_bound (a b c e d δ₀ p : ℝ)
    (hd : 0 ≤ d) (hδ₀ : 0 < δ₀) (hd₀ : d ≤ δ₀) (hp : 0 < p)
    (h : ∀ δ : ℝ, 0 < δ → d ≤ δ → δ ≤ δ₀ → a ≤ b+c*δ+e*δ^p) :
    a ≤ b+c*d+e*d^p := by
  rcases hd.eq_or_lt with he | he
  · have hzero : d = 0 := he.symm
    let t (k : ℕ) : ℝ := δ₀/((k : ℝ)+1)
    have htp (k : ℕ) : 0 < t k := div_pos hδ₀ (by positivity)
    have ht₀ (k : ℕ) : t k ≤ δ₀ := div_le_self hδ₀.le (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have ht : Tendsto t atTop (𝓝 0) := by
      have hf : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have hi := tendsto_inv_atTop_zero.comp hf
      simpa only [t,div_eq_mul_inv,mul_zero,Function.comp_def] using hi.const_mul δ₀
    have htp' : Tendsto (fun k => (t k)^p) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => x^p) 0 := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
      simpa only [Real.zero_rpow hp.ne',Function.comp_def] using hc.tendsto.comp ht
    have hlim : Tendsto (fun k => b+c*t k+e*(t k)^p) atTop (𝓝 b) := by
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (ht.const_mul c)).add (htp'.const_mul e)
    have hbound : a ≤ b := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k =>
      h _ (htp k) (by rw [hzero]; exact (htp k).le) (ht₀ k))
    simpa only [hzero,mul_zero,Real.zero_rpow hp.ne',add_zero] using hbound
  · exact h _ he le_rfl hd₀

end WindowTree
