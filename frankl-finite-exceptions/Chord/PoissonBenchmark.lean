module

public import Chord.FiniteQuota
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace Chord

theorem tendsto_binCDF {p : ℕ → ℝ} {z : ℝ}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 z)) (k : ℕ) :
    Tendsto (fun n => binCDF n k (p n)) atTop (𝓝 (poisCDF k z)) := by
  unfold binCDF poisCDF
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa only [mul_div_assoc] using tendsto_choose_mul_pow_of_tendsto_mul_atTop j hp

theorem tendsto_candidate (c l : ℝ) (k : ℕ) :
    Tendsto (fun d => candidate d c l k) atTop
      (𝓝 (poisCDF k (c * (k + l)))) := by
  refine tendsto_binCDF ?_ k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp [mul_comm (d : ℝ), h]

theorem candidate_exp_bound {d k : ℕ} {c l : ℝ} (hc : 1 < c) (hl : 0 < l)
    (hk : c * (k + l) ≤ d) :
    candidate d c l k ≤ Real.exp ((Real.log c - (c - 1)) * k - (c - 1) * l) := by
  let z : ℝ := c * (k + l)
  have hc₀ : 0 < c := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hd : 0 < (d : ℝ) := hz.trans_le hk
  let p := z / d
  let q := c⁻¹
  have hp : 0 ≤ p := div_nonneg hz.le hd.le
  have hp₁ : p ≤ 1 := (div_le_one hd).mpr hk
  have hq : 0 ≤ q := inv_nonneg.mpr hc₀.le
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ hc.le
  have hqk : (k : ℝ) ≤ z := by
    dsimp [z]
    have hkl : 0 ≤ (k : ℝ) + l := by positivity
    have ht := mul_le_mul_of_nonneg_right hc.le hkl
    linarith
  have hkd : k ≤ d := by exact_mod_cast hqk.trans hk
  have hsum : q ^ k * binCDF d k p ≤ (p * q + (1 - p)) ^ d := by
    rw [binCDF, Finset.mul_sum, add_pow]
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), (p*q)^j * (1-p)^(d-j) * (d.choose j : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [mul_pow, show p^j * q^j * (1-p)^(d-j) * (d.choose j : ℝ) =
            q^j * ((d.choose j : ℝ) * p^j * (1-p)^(d-j)) by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq₁ hjk)
          (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hkd)) fun _ _ _ => by positivity
  have hpow : (p*q + (1-p))^d ≤ Real.exp ((d : ℝ) * (p*q - p)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity) _ _
    linarith [Real.add_one_le_exp (p*q-p)]
  have hscale : c^k * q^k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc₀.ne', one_pow]
  have hm : (d : ℝ) * (p*q-p) = -(c-1) * ((k : ℝ)+l) := by
    dsimp [p, q, z]
    field_simp
    ring
  calc
    candidate d c l k = c^k * (q^k * binCDF d k p) := by
      rw [← mul_assoc, hscale, one_mul]
      rfl
    _ ≤ c^k * Real.exp ((d : ℝ) * (p*q-p)) :=
      mul_le_mul_of_nonneg_left (hsum.trans hpow) (by positivity)
    _ = _ := by
      rw [← Real.exp_log hc₀, ← Real.exp_nat_mul, Real.exp_log hc₀, hm, ← Real.exp_add]
      congr 1
      ring

theorem poisson_benchmark_bddAbove {c l : ℝ} (hc : 0 < c) (hl : 0 < l) :
    BddAbove (Set.range (fun k : ℕ => poisCDF k (c * (k + l)))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  let z := c * ((k : ℝ) + l)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  change Real.exp (-z) * (∑ j ∈ Finset.range (k + 1), z ^ j / j.factorial) ≤ 1
  calc
    _ ≤ Real.exp (-z) * Real.exp z :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz _) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem tendsto_V_atTop {c l : ℝ} (hc : 1 < c) (hl : 0 < l) :
    Tendsto (fun d : ℕ => V d c l) atTop (𝓝 (Vinf c l)) := by
  have hc₀ : 0 < c := by linarith
  have hbdd := poisson_benchmark_bddAbove hc₀ hl
  have hp₀ : 0 < Vinf c l := by
    have h := le_ciSup hbdd 0
    have hz : (0 : ℝ) < poisCDF 0 (c * ((0 : ℕ) + l)) := by simp [poisCDF, Real.exp_pos]
    exact hz.trans_le h
  apply tendsto_order.2
  constructor
  · intro a ha
    change a < sSup (Set.range (fun k : ℕ => poisCDF k (c * (k + l)))) at ha
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) ha
    obtain ⟨N, hN⟩ := exists_nat_ge (c * ((k : ℝ) + l))
    filter_upwards [(tendsto_candidate c l k).eventually (Ioi_mem_nhds hk),
      eventually_ge_atTop N] with d h₁ h₂
    have hfeas := hN.trans (by exact_mod_cast h₂ : (N : ℝ) ≤ d)
    exact h₁.trans_le (le_csSup (feasible_bounded hc.le hl)
      (Set.mem_insert_of_mem _ ⟨k, hfeas, rfl⟩))
  · intro a ha
    obtain ⟨a', hv', ha'⟩ := exists_between ha
    have ha'₀ := hp₀.trans hv'
    have hlog := Real.log_lt_sub_one_of_pos hc₀ (ne_of_gt hc)
    let e (k : ℕ) := Real.exp ((Real.log c - (c - 1)) * k - (c - 1) * l)
    have hconst : Tendsto (fun k : ℕ => (Real.log c - (c - 1)) * (k : ℝ))
        atTop atBot :=
      (tendsto_const_mul_atBot_iff_neg tendsto_natCast_atTop_atTop).mpr (sub_neg.mpr hlog)
    have he : Tendsto e atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hconst)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (he.eventually (Iio_mem_nhds ha'₀))
    have hsmall : ∀ᶠ d in atTop, ∀ k ∈ Finset.range K, candidate d c l k < a' := by
      rw [Finset.eventually_all]
      intro k _
      exact (tendsto_candidate c l k).eventually (Iio_mem_nhds ((le_ciSup hbdd k).trans_lt hv'))
    filter_upwards [hsmall] with d hd
    apply lt_of_le_of_lt _ ha'
    unfold V
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨k, hfeas, rfl⟩
    · exact ha'₀.le
    · by_cases hk : k < K
      · exact (hd k (Finset.mem_range.mpr hk)).le
      · exact (candidate_exp_bound hc hl hfeas).trans (hK k (le_of_not_gt hk)).le

theorem poisson_candidate_exp_bound {k : ℕ} {c l : ℝ} (hc : 1 < c) (hl : 0 < l) :
    poisCDF k (c * (k + l)) ≤ Real.exp ((Real.log c - (c - 1)) * k - (c - 1) * l) := by
  have ⟨N, hN⟩ := exists_nat_ge (c * ((k : ℝ) + l))
  apply le_of_tendsto (tendsto_candidate c l k)
  filter_upwards [eventually_ge_atTop N] with d hd
  exact candidate_exp_bound hc hl (hN.trans (by exact_mod_cast hd))

theorem continuousAt_Vinf {c l : ℝ} (hc : 1 < c) (hl : 0 < l) :
    ContinuousAt (Vinf c) l := by
  have hc₀ : 0 < c := by linarith
  have hbdd := poisson_benchmark_bddAbove hc₀ hl
  have hp₀ : 0 < Vinf c l := by
    have h := le_ciSup hbdd 0
    have hz : (0 : ℝ) < poisCDF 0 (c * ((0 : ℕ) + l)) := by simp [poisCDF, Real.exp_pos]
    exact hz.trans_le h
  have hCandidate (k : ℕ) : Continuous (fun l : ℝ => poisCDF k (c * (k + l))) := by
    unfold poisCDF
    fun_prop
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    change a < sSup (Set.range (fun k : ℕ => poisCDF k (c * (k + l)))) at ha
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) ha
    filter_upwards [(hCandidate k).continuousAt.eventually (Ioi_mem_nhds hk),
      Ioi_mem_nhds hl] with l' h₁ h₂
    exact h₁.trans_le (le_ciSup (poisson_benchmark_bddAbove hc₀ h₂) k)
  · intro a ha
    obtain ⟨a', hv', ha'⟩ := exists_between ha
    have ha'₀ := hp₀.trans hv'
    have hlog := Real.log_lt_sub_one_of_pos hc₀ (ne_of_gt hc)
    have he : Tendsto (fun k : ℕ => Real.exp ((Real.log c - (c - 1)) * k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_iff_neg tendsto_natCast_atTop_atTop).mpr (sub_neg.mpr hlog))
    obtain ⟨K, hK⟩ := eventually_atTop.1 (he.eventually (Iio_mem_nhds ha'₀))
    have hsmall : ∀ᶠ l' in 𝓝 l, ∀ k ∈ Finset.range K, poisCDF k (c * (k + l')) < a' := by
      rw [Finset.eventually_all]
      intro k _
      exact (hCandidate k).continuousAt.eventually (Iio_mem_nhds ((le_ciSup hbdd k).trans_lt hv'))
    filter_upwards [hsmall, Ioi_mem_nhds hl] with l' hn hl'
    apply lt_of_le_of_lt _ ha'
    unfold Vinf
    apply ciSup_le
    intro k
    by_cases hk : k < K
    · exact (hn k (Finset.mem_range.mpr hk)).le
    · calc
        _ ≤ Real.exp ((Real.log c - (c - 1)) * k - (c - 1) * l') :=
          poisson_candidate_exp_bound hc hl'
        _ ≤ Real.exp ((Real.log c - (c - 1)) * k) :=
          Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc.le) hl'.le))
        _ ≤ _ := (hK k (le_of_not_gt hk)).le

theorem tendsto_one_add_div_pow_exp_varying {d : ℕ → ℕ} {z : ℕ → ℝ} {a : ℝ}
    (hd : Tendsto d atTop atTop) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => (1 + z n / (d n : ℝ)) ^ d n) atTop (𝓝 (Real.exp a)) := by
  have eval (t : ℝ) :
      Tendsto (fun n => (1 + t / (d n : ℝ)) ^ d n) atTop (𝓝 (Real.exp t)) :=
    (Real.tendsto_one_add_div_pow_exp t).comp hd
  have hD : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hpos (t : ℝ) : ∀ᶠ n in atTop, 0 < (d n : ℝ) ∧ 0 ≤ 1 + t / (d n : ℝ) := by
    filter_upwards [hD.eventually_gt_atTop (max 0 (-t))] with n hn
    refine ⟨(le_max_left _ _).trans_lt hn, ?_⟩
    have ht : -(d n : ℝ) ≤ t := by linarith [(le_max_right 0 (-t)).trans_lt hn]
    have ht' := (le_div_iff₀ ((le_max_left 0 (-t)).trans_lt hn)).mpr
      (show (-1 : ℝ) * d n ≤ t by simpa using ht)
    linarith
  apply tendsto_order.2
  constructor
  · intro b hb
    let t := if 0 < b then (Real.log b + a) / 2 else a - 1
    have hta : t < a := by
      dsimp [t]
      split_ifs with h
      · have hlog := Real.log_lt_log h hb
        rw [Real.log_exp] at hlog
        linarith
      · linarith
    have hbt : b < Real.exp t := by
      dsimp [t]
      split_ifs with h
      · have hlog : Real.log b < a := by simpa using Real.log_lt_log h hb
        calc
          b = Real.exp (Real.log b) := (Real.exp_log h).symm
          _ < _ := Real.exp_lt_exp.mpr (by linarith)
      · exact (le_of_not_gt h).trans_lt (Real.exp_pos _)
    filter_upwards [(eval t).eventually (Ioi_mem_nhds hbt),
      hz.eventually (Ioi_mem_nhds hta), hpos t] with n h₁ h₂ h₃
    exact h₁.trans_le (pow_le_pow_left₀ h₃.2
      (add_le_add le_rfl (div_le_div_of_nonneg_right h₂.le h₃.1.le)) _)
  · intro b hb
    have hb₀ : 0 < b := (Real.exp_pos _).trans hb
    let t := (a + Real.log b) / 2
    have htlog : a < Real.log b := by
      simpa using Real.log_lt_log (Real.exp_pos a) hb
    have hta : a < t := by dsimp [t]; linarith
    have hbt : Real.exp t < b := by
      rw [← Real.exp_log hb₀]
      exact Real.exp_lt_exp.mpr (by dsimp [t]; linarith)
    let s := a - 1
    have hsa : s < a := by dsimp [s]; linarith
    filter_upwards [(eval t).eventually (Iio_mem_nhds hbt),
      hz.eventually (Iio_mem_nhds hta), hz.eventually (Ioi_mem_nhds hsa), hpos s] with n h₁ h₂ h₃ h₄
    have hn : 0 ≤ 1 + z n / (d n : ℝ) := h₄.2.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right h₃.le h₄.1.le))
    exact (pow_le_pow_left₀ hn (add_le_add le_rfl (div_le_div_of_nonneg_right h₂.le h₄.1.le)) _).trans_lt h₁

end Chord
