module

public import Joined.Recover.BoundedWidthBenchmark

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

theorem choose_lower_index_ratio {n d k : ℕ} (hd : d ≤ n) (hk : k ≤ d) :
    (n.choose (d-k) : ℝ)/(n.choose d : ℝ) =
      (d.descFactorial k : ℝ)/((n-d+k).descFactorial k : ℝ) := by
  have h₁ : (n.choose d : ℝ)*d.factorial*(n-d).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd
  have h₂ : (n.choose (d-k) : ℝ)*(d-k).factorial*(n-d+k).factorial=n.factorial := by
    rw [show n-d+k = n-(d-k) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show d-k ≤ n by omega)
  have h₃ : ((d-k).factorial : ℝ)*d.descFactorial k=d.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have h₄ : ((n-d).factorial : ℝ)*(n-d+k).descFactorial k=(n-d+k).factorial := by
    have h : ((n-d+k-k).factorial : ℝ)*(n-d+k).descFactorial k=(n-d+k).factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial (show k ≤ n-d+k by omega)
    rwa [Nat.add_sub_cancel] at h
  have hc : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have hf : ((n-d+k).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ n-d+k by omega)).ne'
  field_simp [hc,hf]
  apply mul_right_cancel₀ (show ((d-k).factorial : ℝ)*(n-d).factorial ≠ 0 by positivity)
  calc
    _ = (n.choose (d-k) : ℝ)*(d-k).factorial*((n-d).factorial*(n-d+k).descFactorial k) := by ring
    _ = n.factorial := by rw [h₄,h₂]
    _ = _ := by rw [← h₁,← h₃]; ring

/-- Asymptotic Poisson factor for every fixed rank, given a no-hit limit
and small fractions of sampled and tested labels. -/
theorem bounded_rank_poisson_factor (n d m : ℕ → ℕ) {c : ℝ} (k : ℕ)
    (hN : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hD : Tendsto (fun i => (d i : ℝ)) atTop atTop)
    (hM : Tendsto (fun i => (m i : ℝ)) atTop atTop)
    (hFit : ∀ᶠ i in atTop, d i+m i ≤ n i)
    (hDρ : Tendsto (fun i => (d i : ℝ)/n i) atTop (𝓝 0))
    (hMρ : Tendsto (fun i => (m i : ℝ)/n i) atTop (𝓝 0))
    (hc : Tendsto (fun i => (m i : ℝ)*d i/n i) atTop (𝓝 c)) :
    Tendsto (fun i => (m i).choose k*((n i-m i).choose (d i-k) : ℝ)/
      (((n i-m i).choose (d i) : ℝ))) atTop (𝓝 (c^k/k.factorial)) := by
  let A (i j : ℕ) := (1-(j : ℝ)/m i)*(1-(j : ℝ)/d i)*
    ((m i : ℝ)*d i/n i)/(1-(m i : ℝ)/n i-(d i : ℝ)/n i+((k : ℝ)-j)/n i)
  have hA (j : ℕ) : Tendsto (fun i => A i j) atTop (𝓝 c) := by
    have hJM := (tendsto_const_nhds (x := (j : ℝ))).div_atTop hM
    have hJD := (tendsto_const_nhds (x := (j : ℝ))).div_atTop hD
    have hJN := (tendsto_const_nhds (x := (k : ℝ)-j)).div_atTop hN
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).sub hJM
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hJD
    have hn := (((tendsto_const_nhds (x := (1 : ℝ))).sub hMρ).sub hDρ).add hJN
    have hh := ((hm.mul hd).mul hc).div hn (by norm_num)
    change Tendsto (fun i => A i j) atTop (𝓝 _) at hh
    simpa using hh
  have hP : Tendsto (fun i => (∏ j ∈ range k, A i j)/(k.factorial : ℝ)) atTop
      (𝓝 (c^k/k.factorial)) := by
    simpa using ((tendsto_finsetProd (range k) (fun j _ => hA j)).div_const (k.factorial : ℝ))
  refine hP.congr' ?_
  filter_upwards [hFit,hD.eventually (eventually_ge_atTop (k : ℝ)),
    hM.eventually (eventually_ge_atTop (k : ℝ)),hN.eventually (eventually_ge_atTop 1)] with i hFit hd hm hn
  have hdk : k ≤ d i := by exact_mod_cast hd
  have hmk : k ≤ m i := by exact_mod_cast hm
  have hN' : (0 : ℝ) < n i := by linarith only [hn]
  have hC : (((n i-m i).choose (d i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : d i ≤ n i-m i)).ne'
  have hf : (0 : ℝ) < k.factorial := by positivity
  have he : ((m i).choose k : ℝ) = ((m i).descFactorial k : ℝ)/k.factorial := by
    apply (eq_div_iff hf.ne').mpr
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose (m i) k).symm
  rw [mul_div_assoc,choose_lower_index_ratio (by omega : d i ≤ n i-m i) hdk,he]
  rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    Nat.cast_prod,Nat.cast_prod,Nat.cast_prod]
  have hProd : (∏ j ∈ range k, A i j) =
      ((∏ j ∈ range k, ((m i-j : ℕ) : ℝ)) * ∏ j ∈ range k, ((d i-j : ℕ) : ℝ)) /
        ∏ j ∈ range k, (((n i-m i-d i+k)-j : ℕ) : ℝ) := by
    rw [← prod_mul_distrib,← prod_div_distrib]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have h₁ : j ≤ m i := by omega
    have h₂ : j ≤ d i := by omega
    have h₃ : j ≤ n i-m i-d i+k := by omega
    have h₄ : d i ≤ n i-m i := by omega
    have hm₀ : (0 : ℝ) < m i := by exact_mod_cast (show 0 < m i by omega)
    have hd₀ : (0 : ℝ) < d i := by exact_mod_cast (show 0 < d i by omega)
    have hCast : ((n i-m i-d i+k-j : ℕ) : ℝ) = (n i : ℝ)-m i-d i+k-j := by
      rw [Nat.cast_sub h₃,Nat.cast_add,Nat.cast_sub h₄,Nat.cast_sub (by omega : m i ≤ n i)]
    have h₅ : (0 : ℝ) < (n i : ℝ)-m i-d i+k-j := by
      rw [← hCast]
      exact_mod_cast (show 0 < n i-m i-d i+k-j by omega)
    have h₆ : 1-(m i : ℝ)/n i-(d i : ℝ)/n i+((k : ℝ)-j)/n i =
        ((n i : ℝ)-m i-d i+k-j)/n i := by
      field_simp [hN'.ne'] <;> ring
    unfold A
    rw [Nat.cast_sub h₁,Nat.cast_sub h₂,hCast,h₆]
    field_simp [hm₀.ne',hd₀.ne',hN'.ne',h₅.ne'] <;> ring
  rw [hProd]
  ring

end Window.Recover
