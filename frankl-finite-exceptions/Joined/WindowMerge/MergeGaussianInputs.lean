module

public import Joined.DisjointNormal

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowMerge

noncomputable section

private theorem row_coefficient_moment {n d q : ℕ} {P : Fin q → Window.Row n}
    (hP : P ∈ Window.disjointRows n d q) (a : Fin q → ℝ) (p : ℕ) (hp : p ≠ 0) :
    (∑ x, (WindowCompare.rowCoefficients P a x)^p) = (d:ℝ)*∑ i, (a i)^p := by
  classical
  have hpoint (x : Fin n) :
      (WindowCompare.rowCoefficients P a x)^p = ∑ i, if x ∈ P i then (a i)^p else 0 := by
    by_cases hx : ∃ i, x ∈ P i
    · obtain ⟨i,hi⟩ := hx
      have hh (j : Fin q) (hj : j ≠ i) : x ∉ P j :=
        fun h => disjoint_left.mp ((mem_filter.mp hP).2.2 j i hj) h hi
      unfold WindowCompare.rowCoefficients
      rw [sum_eq_single i (fun j _ hj => if_neg (hh j hj)) (by simp),if_pos hi,
        sum_eq_single i (fun j _ hj => if_neg (hh j hj)) (by simp),if_pos hi]
    · simp [WindowCompare.rowCoefficients, not_exists.mp hx, zero_pow hp]
  simp_rw [hpoint]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp ((mem_filter.mp hP).2.1 i)).2]

/-- The exact variance of a weighted combination of disjoint row scores.
Its correction depends only on the sum of the row coefficients. -/
theorem disjoint_score_linear_second_moment {n d q : ℕ} (hqd : q*d ≤ n) (hn : 1 < n) (hd : 0 < d)
    (v : Fin n → ℝ) (a : Fin q → ℝ) (hv : ∑ i, v i = 0)
    (hscale : (d:ℝ)*(∑ i, (v i)^2)/((n:ℝ)-1) = 1) :
    Window.expectation (Window.disjointRows n d q)
      (fun X => (∑ i, a i*Window.score v (X i))^2) =
    (∑ i, (a i)^2)-(d:ℝ)/(n:ℝ)*(∑ i, a i)^2 := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let P := WindowCompare.positionRows hqd
  have hP := WindowCompare.position_rows_mem hqd
  let c := WindowCompare.rowCoefficients P a
  let c₀ (i : Fin n) := c i - 𝔼 j, c j
  let F (X : Fin q → Window.Row n) := ∑ i, a i*Window.score v (X i)
  have hc₁ : (∑ i, c i) = (d:ℝ)*∑ i, a i := by
    simpa only [c,pow_one] using row_coefficient_moment hP a 1 (by decide)
  have hc₂ : (∑ i, (c i)^2) = (d:ℝ)*∑ i, (a i)^2 := row_coefficient_moment hP a 2 (by decide)
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < n)
  have hn₁ : (n:ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hn)).ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (∑ i, v i^2)/((n:ℝ)-1) = 1/(d:ℝ) := by
    apply (div_eq_div_iff hn₁ hd').2
    have hh := (div_eq_iff hn₁).1 hscale
    linarith only [hh]
  have hc : (∑ i, (c₀ i)^2) = (∑ i, (c i)^2)-(∑ i, c i)^2/(n:ℝ) := by
    let C := ∑ i, c i
    have he : (𝔼 j, c j) = C/n := by
      simp only [C,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    have hex (i : Fin n) : (c₀ i)^2 = (c i)^2 - (2*(C/n))*c i+(C/n)^2 := by
      dsimp only [c₀]
      rw [he]
      ring
    simp only [hex,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (∑ i, (c i)^2) - 2*(C/n)*C+(n:ℝ)*(C/n)^2 = _
    field_simp
    ring
  have hvmean : (𝔼 j, v j) = 0 := by simp [Fintype.expect_eq_sum_div_card,hv]
  have hF (π : Equiv.Perm (Fin n)) :
      WindowCompare.permutationScore c₀ v π = F (π • P) := by
    have h := WindowCompare.permutation_centered_score c v π
    simp only [hvmean,sub_zero,hv,mul_zero] at h
    exact h.trans (WindowCompare.permutation_score_rows P a v π)
  have hrow := WindowCompare.permutation_score_second_moment c₀ v
    (WindowCompare.centered_coefficient_sum c) hv (by simpa using hn)
  simp only [hF,Fintype.card_fin] at hrow
  have ho := WindowCompare.disjoint_row_orbit hP (fun X => (F X)^2)
  change (𝔼 π : Equiv.Perm (Fin n), F (π • P)^2) =
    (𝔼 X ∈ Window.disjointRows n d q, F X^2) at ho
  change Window.expectation (Window.disjointRows n d q) (fun X => (F X)^2) = _
  rw [Window.expectation,← expect_eq_sum_div_card,← ho,hrow,hc,hc₁,hc₂,mul_div_assoc,hv']
  field_simp

/-- For fixed row weights, the scalar projection converges to the
Gaussian with variance equal to the sum of the squared weights.
This uses the checked disjoint-row normal approximation directly. -/
theorem disjoint_score_linear_normal_limit
    (q : ℕ) (a : Fin q → ℝ) (A : ℝ) (hA : 0 < A) (ha : ∀ i, |a i| ≤ A)
    (hsa : 0 < ∑ i, (a i)^2)
    (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 1 < N k) (hd : ∀ k, 0 < d k)
    (hv : ∀ k, Window.Centered (v k))
    (hnorm : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2)/((N k:ℝ)-1) = 1)
    (hratio : Filter.Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) Filter.atTop (nhds 0))
    (hmax : Filter.Tendsto (fun k => Window.maxAbs (v k)) Filter.atTop (nhds 0))
    (x : ℝ) :
    Filter.Tendsto (fun k => Window.density (Window.disjointRows (N k) (d k) q)
      (fun X => (∑ i, a i*Window.score (v k) (X i)) ≤ x)) Filter.atTop
      (nhds (Window.normalCDF (x/Real.sqrt (∑ i, (a i)^2)))) := by
  classical
  let σ := Real.sqrt (∑ i, (a i)^2)
  have hσ : 0 < σ := Real.sqrt_pos.2 hsa
  let P (k : ℕ) := Window.disjointRows (N k) (d k) q
  let F (k : ℕ) (X : Fin q → Window.Row (N k)) := ∑ i, a i*Window.score (v k) (X i)
  let σk (k : ℕ) := Real.sqrt (Window.expectation (P k) (fun X => (F k X)^2))
  have hvk (k : ℕ) :
      Window.expectation (P k) (fun X => (F k X)^2) =
        (∑ i, (a i)^2)-(d k:ℝ)/(N k:ℝ)*(∑ i, a i)^2 :=
    disjoint_score_linear_second_moment (hqd k) (hN k) (hd k) (v k) a (hv k) (hnorm k)
  have hlim : Filter.Tendsto σk Filter.atTop (nhds σ) := by
    have hh : Filter.Tendsto (fun k => (∑ i, (a i)^2)-(d k:ℝ)/(N k:ℝ)*(∑ i, a i)^2)
        Filter.atTop (nhds (∑ i, (a i)^2)) := by
      simpa only [zero_mul,sub_zero] using
        (tendsto_const_nhds (x := ∑ i, (a i)^2)).sub (hratio.mul_const ((∑ i, a i)^2))
    exact (Real.continuous_sqrt.tendsto _).comp (hh.congr (fun k => (hvk k).symm))
  have hlower : ∀ᶠ k in Filter.atTop, σ/2 ≤ σk k :=
    (hlim.eventually (le_mem_nhds (by linarith : σ/2 < σ))).mono (fun _ h => h)
  obtain ⟨C,hC,hcomp⟩ := WindowCompare.disjoint_normal q A (σ/2) hA (by positivity)
  have herr : ∀ᶠ k in Filter.atTop,
      |Window.density (P k) (fun X => F k X ≤ x)-Window.normalCDF (x/σk k)| ≤ C*Window.maxAbs (v k) := by
    filter_upwards [hlower] with k hk
    exact hcomp (N k) (d k) (hqd k) (v k) a (hv k) (hnorm k) ha hk x
  have hcont : Continuous Window.normalCDF := by
    have he : Window.normalCDF = LastTools.Phi := by
      funext y
      rw [Window.normalCDF,LastTools.Phi_eq_gaussian]
      rfl
    rw [he]
    exact LastTools.continuous_Phi
  have hφ : Filter.Tendsto (fun k => Window.normalCDF (x/σk k)) Filter.atTop
      (nhds (Window.normalCDF (x/σ))) :=
    (hcont.tendsto (x/σ)).comp (tendsto_const_nhds.div hlim hσ.ne')
  have he : Filter.Tendsto (fun k => Window.density (P k) (fun X => F k X ≤ x) -
      Window.normalCDF (x/σk k)) Filter.atTop (nhds 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall := ((tendsto_const_nhds (x := C)).mul hmax).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using hε : C*0 < ε))
    filter_upwards [herr,hsmall] with k hk hk'
    simpa only [Real.dist_eq,sub_zero] using hk.trans_lt hk'
  simpa only [sub_add_cancel,zero_add] using he.add hφ


end
end WindowMerge
