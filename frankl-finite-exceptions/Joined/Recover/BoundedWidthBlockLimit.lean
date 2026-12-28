module

public import Joined.Recover.BoundedWidthAtoms
public import Joined.Recover.BoundedWidthRates
public import Joined.Recover.BridgeSliceMarginal
public import Joined.Recover.PoissonBenchmark
public import Joined.Recover.RankEventSum

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Window.Recover

theorem bounded_block_count (a : Parameters) (K : ℕ) (hK : K ≤ a.d)
    (hm : width a K ≤ a.n) :
    ((block a K).card : ℝ) = ∑ k ∈ range (K+1),
      ((width a K).choose k : ℝ)*((a.n-width a K).choose (a.d-k) : ℝ) := by
  let b := Split.pure a K
  let P (X : Row a.n) := Window.prefixCount (width a K) X ≤ K
  classical
  have h := sum_over_ranks b (fun X => if P X then (1 : ℝ) else 0)
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  change (∑ k ∈ range (a.d+1), (((b.rank ((k : ℤ)-b.K)).filter P).card : ℝ)) = ((block a K).card : ℝ) at h
  rw [← h]
  have he (k : ℕ) (hk : k ∈ range (a.d+1)) :
      (((b.rank ((k : ℤ)-b.K)).filter P).card : ℝ) =
        if k ≤ K then ((width a K).choose k : ℝ)*((a.n-width a K).choose (a.d-k) : ℝ) else 0 := by
    have hkD : k ≤ a.d := (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hP (X : Row a.n) (hX : X ∈ b.rank ((k : ℤ)-b.K)) : P X ↔ k ≤ K := by
      have hh := (mem_filter.mp hX).2
      change (((Window.prefixCount (width a K) X : ℕ) : ℤ)-(K : ℤ))=(k : ℤ)-K at hh
      unfold P
      omega
    by_cases hkK : k ≤ K
    · rw [if_pos hkK,filter_eq_self.mpr (fun X hX => (hP X hX).mpr hkK)]
      exact_mod_cast rank_card b hm k (a.d-k) (Nat.add_sub_of_le hkD)
    · rw [if_neg hkK,filter_eq_empty_iff.mpr (fun X hX h => hkK ((hP X hX).mp h)),card_empty,Nat.cast_zero]
  rw [sum_congr rfl he,← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_range]
  omega

private theorem poisson_Iic_finite (r : ℝ≥0) (K : ℕ) :
    (poissonMeasure r).real (Set.Iic K) =
      ∑ k ∈ range (K+1), Real.exp (-(r : ℝ))*(r : ℝ)^k/k.factorial := by
  have hset : Set.Iic K = ⋃ k ∈ (range (K+1) : Finset ℕ), ({k} : Set ℕ) := by
    ext k
    simp only [Set.mem_Iic,Set.mem_iUnion,mem_range,Set.mem_singleton_iff]
    exact ⟨fun hk => ⟨k,Nat.lt_succ_of_le hk,rfl⟩,by rintro ⟨j,hj,rfl⟩; omega⟩
  rw [hset,measureReal_biUnion_finset]
  · simp_rw [poissonMeasure_real_singleton]
  · exact fun i _ j _ hij => Set.disjoint_singleton.mpr hij
  · exact fun _ _ => measurableSet_singleton _

/-- Each fixed pure block has the Poisson limiting density claimed in (7.3). -/
theorem bounded_width_block_limit (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) (K : ℕ) :
    Tendsto (fun i => sliceFamilyMass (s.params i) (block (s.params i) K)) atTop
      (𝓝 ((poissonMeasure (⟨(K : ℝ)+lam₀,by have := hCase.1; positivity⟩ : ℝ≥0)).real (Set.Iic K))) := by
  let a := s.params
  let n (i : ℕ) := (a i).n
  let d (i : ℕ) := (a i).d
  let m (i : ℕ) := width (a i) K
  let c := lam₀+(K : ℝ)
  obtain ⟨hN,hD,hM,hDρ,hMρ,hc⟩ := bounded_width_rates s hs hCase K
  have hFit : ∀ᶠ i in atTop, 0<n i ∧ 4*d i ≤ n i ∧ 4*m i ≤ n i := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1),hDρ.eventually_lt_const (by norm_num : (0 : ℝ)<1/4),
      hMρ.eventually_lt_const (by norm_num : (0 : ℝ)<1/4)] with i hn hd hm
    have hn' : (0 : ℝ) < n i := by exact zero_lt_one.trans_le hn
    have hd' := (div_lt_iff₀ hn').mp hd
    have hm' := (div_lt_iff₀ hn').mp hm
    exact ⟨by exact_mod_cast hn',by exact_mod_cast (show (4 : ℝ)*d i ≤ n i by linarith only [hd']),
      by exact_mod_cast (show (4 : ℝ)*m i ≤ n i by linarith only [hm'])⟩
  have hCount : ∀ᶠ i in atTop, d i+m i ≤ n i :=
    hFit.mono fun i h => by have := h.2.1; have := h.2.2; omega
  have hZero := avoidance_probability_limit n d m hFit hDρ hMρ (show Tendsto (fun i => (m i : ℝ)*d i/n i) atTop (𝓝 c) from hc)
  let p (i k : ℕ) := ((m i).choose k : ℝ)*((n i-m i).choose (d i-k) : ℝ)/(n i).choose (d i)
  have hAtomic (k : ℕ) : Tendsto (fun i => p i k) atTop (𝓝 (Real.exp (-c)*c^k/k.factorial)) := by
    have hq := bounded_rank_poisson_factor n d m k hN hD hM hCount hDρ hMρ
      (show Tendsto (fun i => (m i : ℝ)*d i/n i) atTop (𝓝 c) from hc)
    have hq' := hq.mul hZero
    have hq'' : Tendsto (fun i => (m i).choose k*((n i-m i).choose (d i-k) : ℝ)/
      (((n i-m i).choose (d i) : ℝ)) * (((n i-m i).choose (d i) : ℝ)/((n i).choose (d i))))
      atTop (𝓝 (Real.exp (-c)*c^k/k.factorial)) := by
      convert hq' using 1
      congr 1
      ring
    refine hq''.congr' (hCount.mono fun i hi => ?_)
    have h : ((n i-m i).choose (d i) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show d i ≤ n i-m i by omega)).ne'
    dsimp [p]
    field_simp [h]
  let rate : ℝ≥0 := ⟨(K : ℝ)+lam₀,by have := hCase.1; positivity⟩
  change Tendsto _ atTop (𝓝 ((poissonMeasure rate).real (Set.Iic K)))
  rw [poisson_Iic_finite rate K]
  have hRate : (rate : ℝ) = c := by change (K : ℝ)+lam₀=lam₀+K; ring
  rw [hRate]
  have h := tendsto_finsetSum (range (K+1)) (fun k _ => hAtomic k)
  refine (show Tendsto (fun i => ∑ k ∈ range (K+1), p i k) atTop
    (𝓝 (∑ k ∈ range (K+1), Real.exp (-c)*c^k/k.factorial)) from h).congr' ?_
  filter_upwards [hCount,hD.eventually (eventually_ge_atTop (K : ℝ))] with i hfit hk
  have hK : K ≤ (a i).d := by exact_mod_cast hk
  have hm : width (a i) K ≤ (a i).n := by change m i ≤ n i; omega
  have hSlice : block (a i) K ⊆ Window.slice (a i).n (a i).d := filter_subset _ _
  rw [slice_measure_card _ _ hSlice,bounded_block_count _ _ hK hm,sum_div]

end Window.Recover
