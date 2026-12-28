module

public import Chord.IndependentUnitRangesAtMaximum
public import Chord.IndependentEqualRanges
public import Chord.IndependentToRanges
public import Chord.IndependentBenchmarkRealization

@[expose] public section

/-! A two-point optimizer has unit ranges and equal parameters in small
dimensions when there is a strict benchmark gap under deletion. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

set_option maxHeartbeats 400000 in
theorem twoPoint_maximum_small_of_reduction {n : ℕ} (hd : n+2 ≤ 6) {c x : ℝ} (hc : 1 ≤ c)
    (hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    {m : Fin (n+2) → ℝ} (μ : ∀ i, UnitLaw (m i)) (hμ : ∀ i, (μ i).TwoPoint)
    {b : ℝ} (hb : b ∈ Icc 0 ((n+2 : ℕ) : ℝ)) (hdef : x ≤ (∑ i, m i)-c*b)
    (hred : ExcludesReducedDimension (n+1) c x (independentLowerTail μ b))
    (hmax : ∀ (m' : Fin (n+2) → ℝ) (ν : ∀ i, UnitLaw (m' i)) (z : ℝ),
      z ∈ Icc 0 ((n+2 : ℕ) : ℝ) → x ≤ (∑ i, m' i)-c*z →
        independentLowerTail ν z ≤ independentLowerTail μ b) :
    independentLowerTail μ b ≤ V (n+2) c (x/c) ∧ ∀ i, (μ i).Bernoulli := by
  let d := n+2
  have hc₀ := zero_lt_one.trans_le hc
  have hl := div_pos hx.1 hc₀
  have hd₀ : 0 < (d : ℝ) := hx.1.trans hx.2
  have hcx : c*(x/c) = x := mul_div_cancel₀ _ hc₀.ne'
  have hV₀ : 0 < V d c (x/c) := V_pos_of_deficit_lt_dim hc hl (by rw [hcx]; exact hx.2)
  obtain ⟨m',ν,b',hb',hdef',hB⟩ := benchmark_attained_independent hc hx
  have hval : V d c (x/c) ≤ independentLowerTail μ b := by
    rw [← hB]
    exact hmax m' ν b' hb' hdef'
  obtain ⟨l,u,p,hw,hrange,hm,hprob,hBern⟩ := exists_independent_weighted_ranges μ hμ
  let w (i : Fin d) := u i-l i
  let z := b-∑ i, l i
  let η (i : Fin d) := weightedBernoulliUnit (p i) (hw i)
  have hprob' : independentLowerTail μ b = independentLowerTail η z := hprob b
  have hval' : V d c (x/c) ≤ independentLowerTail η z := by rwa [← hprob']
  have hred' : ExcludesReducedDimension (n+1) c x (independentLowerTail η z) := hprob' ▸ hred
  have hz₀ : 0 ≤ z := by
    by_contra! h
    rw [independentLowerTail_of_negative η h] at hval'
    exact (not_le_of_gt hV₀) hval'
  have hz₁ : z ≤ (d : ℝ) :=
    (sub_le_self _ (Finset.sum_nonneg fun i _ => (hrange i).1.1)).trans hb.2
  have hz : z ∈ Icc (0 : ℝ) (d : ℝ) := ⟨hz₀,hz₁⟩
  have hd' : x ≤ (∑ i, (p i : ℝ)*w i)-c*z :=
    hdef.trans (independent_range_deficit_ge hc (fun i => (hrange i).1.1) hm)
  have hbounds (m' : Fin d → ℝ) (ν : ∀ i, UnitLaw (m' i)) (t : ℝ)
      (ht : t ∈ Icc 0 (d : ℝ)) (hh : x ≤ (∑ i, m' i)-c*t) :
      independentLowerTail ν t ≤ independentLowerTail η z := by
    rw [← hprob']
    exact hmax m' ν t ht hh
  have hones : ∀ i, w i = 1 := weighted_maximum_unit_ranges_of_reduction hd p hw hc hx hz hd' hred' hval' hbounds
  have hpar : ∀ i j, p i = p j := weighted_maximum_equal_parameters_of_unit_ranges_of_reduction p hw hones hc hx hd'
    hred' (fun p' h => hbounds _ _ z hz h)
  let q := p 0
  have hp (i : Fin d) : p i = q := hpar i 0
  have he : independentLowerTail η z =
      independentLowerTail (fun i => weightedBernoulliUnit q (hw i)) z := by
    have hM (i : Fin d) : (η i).measure = (weightedBernoulliUnit q (hw i)).measure := by
      change Ber(w i,0,p i) = Ber(w i,0,q)
      rw [hp i]
    unfold independentLowerTail
    simp_rw [hM]
    rfl
  have hs : (∑ i, (p i : ℝ)*w i) = (d : ℝ)*(q : ℝ) := by
    calc
      _ = ∑ _i : Fin d, (q : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hones i,hp i,mul_one]
      _ = _ := by simp
  have hdz : x ≤ (d : ℝ)*(q : ℝ)-c*z := by
    rw [← hs]
    exact hd'
  have hzn : z < (d : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hc hz₀
    have h₂ := mul_le_mul_of_nonneg_left q.2.2 hd₀.le
    linarith only [hx.1,hdz,h₁,h₂]
  let k := ⌊z⌋₊
  have hk₀ : (k : ℝ) ≤ z := Nat.floor_le hz₀
  have hk₁ : z < (k : ℝ)+1 := Nat.lt_floor_add_one z
  have hkd : k < d := Nat.cast_lt.mp (hk₀.trans_lt hzn)
  have hf : c*((k : ℝ)+x/c) ≤ (d : ℝ)*(q : ℝ) := by
    rw [mul_add,hcx]
    have h := mul_le_mul_of_nonneg_left hk₀ hc₀.le
    linarith only [hdz,h]
  have hfeas : c*((k : ℝ)+x/c) ≤ d := hf.trans (by simpa using mul_le_mul_of_nonneg_left q.2.2 hd₀.le)
  have hP : c*((k : ℝ)+x/c)/(d : ℝ) ∈ Icc 0 1 :=
    ⟨by positivity,(div_le_one hd₀).mpr hfeas⟩
  have hq : c*((k : ℝ)+x/c)/(d : ℝ) ≤ (q : ℝ) := (div_le_iff₀ hd₀).mpr (by simpa only [mul_comm (q : ℝ)] using hf)
  refine ⟨?_,hBern hones⟩
  rw [hprob',he,independentLowerTail_bernoulli_const hkd.le q hw hones hk₀ hk₁]
  exact ((binCDF_strictAntiOn hkd).antitoneOn hP q.2 hq).trans
    (le_csSup (feasible_bounded hc hl) (mem_insert_of_mem _ ⟨k,hfeas,rfl⟩))

end Chord
