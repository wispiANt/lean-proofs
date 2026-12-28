module

public import Joined.Short.Eventually

@[expose] public section

open WindowShort
open Filter
open Window
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_short_growth {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (hp : PrecisionBound s K p)
    (hS : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99/100:ℝ) ≤ (p i).scale) :
    let b i := Split.pure (s.params i) (K i)
    Tendsto (fun i => (p i).scale / (b i).P) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop,
    let a := s.params i
    let P := (b i).P
    let D := P^(1/100:ℝ)
    1 ≤ D ∧ 1 ≤ (p i).budget (b i) ∧ (p i).budget (b i) ≤ D ∧
    (a.t:ℝ) ≤ a.r*D ∧ P^2 ≤ 3*(b i).g ∧
    ∀ s z : ℕ, (b i).N+s+z = a.r*(b i).g →
      ((s:ℝ)+z)*P^2 ≤ a.r*(b i).g*D := by
  intro b
  have hP := location_scale_tendsto hs hCase hLoc
  have hsmall : Tendsto (fun i => (p i).scale / (b i).P) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hp.2.1 (ε^2/2) (by positivity),hP.eventually_gt_atTop 0] with i h hi
    rw [Real.dist_eq,sub_zero]
    have heq : (b i).P^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    change 0 < (b i).P at hi
    simp only [abs_of_nonneg (sq_nonneg (p i).scale),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (K i))] at h
    rw [abs_div,abs_of_pos hi,div_lt_iff₀ hi]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs,mul_pow,heq]
    have hk : (0:ℝ) < K i := by rw [← heq]; positivity
    exact h.trans_lt (mul_lt_mul_of_pos_right (half_lt_self (by positivity)) hk)
  refine ⟨hsmall,?_⟩
  obtain ⟨C,hC,hrate⟩ := location_rate_bound hs hCase hLoc
  filter_upwards [location_fractions hs hCase hLoc,location_feasible hs hCase hLoc,
    hs.2.1.eventually_ge_atTop 1,hrate,hS,hp.2.1 1 one_pos,
    location_rank_lambda_subpower hs hCase hLoc (1/400) (by norm_num),
    eventually_power_gap hP (show (1/200:ℝ) < 1/100 by norm_num) (2+C)]
    with i hfrac hf hr hrate' hs₀ hsq hlamBound hgap
  intro a P D
  obtain ⟨_,hKd,hP₁,hPK,_,_,_⟩ := hf
  have hpos : 0 < P := zero_lt_one.trans_le hP₁
  have hK₀ : (0:ℝ) < (b i).K := by rw [← hPK]; positivity
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have hlam : 0 ≤ a.lam := by unfold Parameters.lam; positivity
  have hx : a.lam ≤ P^(1/200:ℝ) := by
    refine hlamBound.trans_eq ?_
    change ((b i).K:ℝ)^(1/400:ℝ) = _
    rw [← hPK,← Real.rpow_natCast,← Real.rpow_mul hpos.le]
    norm_num
  have hu : 1 ≤ P^(1/200:ℝ) := Real.one_le_rpow hP₁ (by norm_num)
  change (2+C)*P^(1/200:ℝ) ≤ D at hgap
  have hD : 1+a.lam ≤ D := by nlinarith only [hu,hgap,hx,hC]
  have ht : (a.t:ℝ) ≤ a.r*D := by
    rw [mul_comm,← div_le_iff₀ hr']
    exact (le_add_of_nonneg_left zero_le_one).trans hD
  have hg : P^2 ≤ 3*(b i).g := by
    rw [hPK];linarith only [hfrac.2.2.1]
  refine ⟨(le_add_of_nonneg_right hlam).trans hD,budget_ge_one _ _ hlam,?_,ht,hg,?_⟩
  · refine le_trans ?_ hD
    unfold PrecisionScore.budget
    apply add_le_add le_rfl
    rw [div_le_iff₀ hK₀]
    apply mul_le_mul_of_nonneg_left _ hlam
    simpa only [abs_of_nonneg (sq_nonneg (p i).scale),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (K i)),one_mul] using! hsq
  intro s₁ z hn
  have hN : (0:ℝ) < (b i).N := by
    have : 0 < (b i).g := by exact_mod_cast (show (0:ℝ) < (b i).g by nlinarith only [hg,hpos])
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 4*(b i).g) hfrac.2.1)
  have hnr : ((b i).N:ℝ)+s₁+z = (a.r:ℝ)*(b i).g := by exact_mod_cast hn
  have hb : (b i).β*(b i).N = (s₁:ℝ)+z := by
    unfold Split.β Split.e
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne',one_mul,← hnr]
    ring
  have hkβ : P^2*(b i).β ≤ D := by
    rw [hPK]
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hrate'.1.le) hK₀.le)
      (hrate'.2.2.2.2.trans ?_)
    exact (mul_le_mul_of_nonneg_left hx hC.le).trans (by nlinarith only [hu,hgap])
  rw [← hb,show (b i).β*(b i).N*P^2 = (b i).N*(P^2*(b i).β) by ring]
  exact mul_le_mul (by linarith only [hnr,Nat.cast_nonneg (α:=ℝ) s₁,Nat.cast_nonneg (α:=ℝ) z])
    hkβ (mul_nonneg (sq_nonneg _) hrate'.2.1.le) (by positivity)

end Window.Pairs
