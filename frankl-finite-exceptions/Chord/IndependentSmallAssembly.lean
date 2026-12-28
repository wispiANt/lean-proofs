module

public import Chord.IndependentSmallOptimum
public import Chord.IndependentSplitBenchmark

@[expose] public section

/-! Simultaneous induction for the small-dimensional independent bound
and the equality implication. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem independentSharp_succ_small {n : ℕ} (hd : n+2 ≤ 6) (sharp : IndependentSharp (n+1))
    (hcomp : ∀ {c x : ℝ}, 1 ≤ c → x ∈ Ioo 0 ((n+1 : ℕ) : ℝ) →
      ∃ (v : Fin (n+2) → ℝ) (ρ : ∀ i, UnitLaw (v i)) (t : ℝ),
        t ∈ Icc 0 ((n+2 : ℕ) : ℝ) ∧ x ≤ (∑ i, v i)-c*t ∧
        V (n+1) c (x/c) < independentLowerTail ρ t) :
    IndependentSharp (n+2) := by
  intro c x b hc hx hb m μ hdef
  let d := n+2
  have H (hν : ∀ i, UnitLaw (m i)) (h2 : ∀ i, (hν i).TwoPoint) :
      independentLowerTail hν b ≤ V d c (x/c) ∧
        (independentLowerTail hν b = V d c (x/c) → ∀ i, (hν i).Bernoulli) := by
    have hsum : (∑ i, m i) ≤ (d : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hν i).mean_mem.2
        _ = _ := by simp
    have hb' : b ∈ Icc 0 (d : ℝ) := ⟨hb,by
      have hcb := mul_nonneg (sub_nonneg.mpr hc) hb
      linarith only [hsum,hdef,hcb,hx.1]⟩
    obtain ⟨r,η,z,hη,hz,hDz,hM⟩ := exists_maximizingIndependent_twoPoint hν hb' hdef
    have hc₀ := zero_lt_one.trans_le hc
    have hV : 0 < V d c (x/c) := V_pos_of_deficit_lt_dim hc (div_pos hx.1 hc₀)
      (by rw [mul_div_cancel₀ _ hc₀.ne']; exact hx.2)
    obtain ⟨v,ρ,t,ht,hDt,hP⟩ := benchmark_attained_independent hc hx
    have hp : 0 < independentLowerTail η z := hV.trans_le (hP ▸ hM v ρ t ht hDt)
    have hgap (hx' : x < ((n+1 : ℕ) : ℝ)) :
        V (n+1) c (x/c) < independentLowerTail η z := by
      obtain ⟨v',ρ',t',ht',hDt',hP'⟩ := hcomp hc ⟨hx.1,hx'⟩
      exact hP'.trans_le (hM v' ρ' t' ht' hDt')
    have hreduced : ExcludesReducedDimension (n+1) c x (independentLowerTail η z) :=
      excludesReducedDimension_of_benchmark (j := n+1) (by omega) hc hx.1 hp sharp hgap
    have htop := (twoPoint_maximum_small_of_reduction hd hc hx η hη hz hDz hreduced hM).1
    refine ⟨(hM m hν b hb' hdef).trans htop,fun he => ?_⟩
    have hM' (v : Fin d → ℝ) (ρ : ∀ i, UnitLaw (v i)) (t : ℝ)
        (ht : t ∈ Icc 0 (d : ℝ)) (hDt : x ≤ (∑ i, v i)-c*t) :
        independentLowerTail ρ t ≤ independentLowerTail hν b := by
      rw [he]
      exact (hM v ρ t ht hDt).trans htop
    have hsame : independentLowerTail η z = independentLowerTail hν b :=
      (le_antisymm (htop.trans_eq he.symm) (hM m hν b hb' hdef))
    exact (twoPoint_maximum_small_of_reduction hd hc hx hν h2 hb' hdef
      (hsame ▸ hreduced) hM').2
  exact independentLowerTail_of_twoPoint H μ

theorem independentSharp_three : IndependentSharp 3 :=
  independentSharp_succ_small (n := 1) (by decide) independentSharp_two
    exists_split_above_previous_benchmark

theorem independentSharp_four : IndependentSharp 4 :=
  independentSharp_succ_small (n := 2) (by decide) independentSharp_three
    exists_split_above_previous_benchmark

theorem independentSharp_five : IndependentSharp 5 :=
  independentSharp_succ_small (n := 3) (by decide) independentSharp_four
    exists_split_above_previous_benchmark

theorem independentSharp_six : IndependentSharp 6 :=
  independentSharp_succ_small (n := 4) (by decide) independentSharp_five
    exists_split_above_previous_benchmark

end Chord
