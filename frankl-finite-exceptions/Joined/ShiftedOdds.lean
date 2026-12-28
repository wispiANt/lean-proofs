module

public import Joined.PureTailAssembly

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

private theorem split_log_odds {a : Parameters} (v : Split a)
    (hm : (0 : ℝ) < v.m) (hN : (0 : ℝ) < v.N)
    (hK : (0 : ℝ) < v.K) (hg : (0 : ℝ) < v.g)
    (hu : 0 < (v.m : ℝ) - v.K) (hw : 0 < (v.N : ℝ) - v.g) :
    v.ell = Real.log ((v.m - (v.K : ℝ)) * v.g / ((v.K : ℝ) * (v.N - (v.g : ℝ)))) := by
  unfold Split.ell Split.a Split.e
  congr 1
  field_simp [hm.ne', hN.ne', hK.ne', hg.ne', hu.ne', hw.ne']

set_option maxHeartbeats 800000 in
/-- The exact change in the odds from moving labels across the cut.
Both logarithmic corrections are at most the moved fraction of the
corresponding available populations. -/
theorem shifted_log_odds_change {a : Parameters} (K b : ℕ)
    (hK : 0 < K) (hg : 0 < (Split.pure a K).g)
    (hcut : width a K + b ≤ a.n)
    (hI : (K : ℝ) < (Split.pure a K).m)
    (hO : ((shiftedSplit a K b).g : ℝ) < (shiftedSplit a K b).N) :
    let p := Split.pure a K
    let v := shiftedSplit a K b
    0 ≤ v.ell - p.ell ∧ v.ell - p.ell ≤
      (b : ℝ) / ((p.m : ℝ) - p.K) + (b : ℝ) / ((v.N : ℝ) - v.g) := by
  let p := Split.pure a K
  let v := shiftedSplit a K b
  let U := (p.m : ℝ) - p.K
  let V := (v.N : ℝ) - v.g
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hg₀ : (0 : ℝ) < p.g := by exact_mod_cast hg
  have hu : 0 < U := sub_pos.mpr hI
  have hv : 0 < V := sub_pos.mpr hO
  have hm : (v.m : ℝ) = (p.m : ℝ) + b := by
    change ((width a K + b : ℕ) : ℝ) = (width a K : ℝ) + b
    push_cast
    rfl
  have hN : (p.N : ℝ) = (v.N : ℝ) + b := by
    exact_mod_cast (show p.N = v.N + b by
      change a.n - width a K = a.n - (width a K + b) + b
      omega)
  have hm₀ : (0 : ℝ) < p.m := by unfold U at hu; linarith only [hu, hK₀]
  have hN₀ : (0 : ℝ) < v.N := by unfold V at hv; linarith only [hv, hg₀]
  have hm₁ : (0 : ℝ) < v.m := by linarith only [hm,hK₀, hm₀, Nat.cast_nonneg (α := ℝ) b]
  have hN₁ : (0 : ℝ) < p.N := by linarith only [hN,hN₀, Nat.cast_nonneg (α := ℝ) b]
  have hu₁ : (0 : ℝ) < (v.m : ℝ) - v.K := by
    change 0 < (v.m : ℝ) - p.K
    linarith only [hm, hu, Nat.cast_nonneg (α := ℝ) b, show 0 < (p.m : ℝ) - p.K from hu]
  have hv₁ : (0 : ℝ) < (p.N : ℝ) - p.g := by
    change 0 < (p.N : ℝ) - v.g
    linarith only [hN, show 0 < (v.N : ℝ) - v.g from hv, Nat.cast_nonneg (α := ℝ) b]
  have hp' := split_log_odds p hm₀ hN₁ hK₀ hg₀ hu hv₁
  have hv' := split_log_odds v hm₁ hN₀ hK₀ hg₀ hu₁ hv
  have hcore : v.ell - p.ell = Real.log (1 + b / U) + Real.log (1 + b / V) := by
    rw [hv', hp']
    have hpV : (p.N : ℝ) - p.g = V + b := by unfold V; change _ = (v.N : ℝ) - p.g + b; linarith only [hN]
    have hvU : (v.m : ℝ) - v.K = U + b := by unfold U; change _ = (p.m : ℝ) - v.K + b; linarith only [hm]
    have hU₀ : 0 < U + (b : ℝ) := add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg _)
    have hV₀ : 0 < V + (b : ℝ) := add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg _)
    rw [hpV, hvU]
    have hnum : 0 < (U + b) * (v.g : ℝ) / ((v.K : ℝ) * V) :=
      div_pos (mul_pos hU₀ hg₀) (mul_pos hK₀ hv)
    have hden : 0 < U * (p.g : ℝ) / ((p.K : ℝ) * (V + b)) :=
      div_pos (mul_pos hu hg₀) (mul_pos hK₀ hV₀)
    rw [← Real.log_div hnum.ne' hden.ne', ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    change ((U + b) * (p.g : ℝ) / ((K : ℝ) * V)) /
      (U * p.g / ((K : ℝ) * (V + b))) = (1 + b / U) * (1 + b / V)
    field_simp [hu.ne', hv.ne', hK₀.ne', hg₀.ne']
    <;> ring
  change 0 ≤ v.ell - p.ell ∧ v.ell - p.ell ≤ (b : ℝ) / U + (b : ℝ) / V
  rw [hcore]
  refine ⟨add_nonneg (Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) b) hu.le]))
    (Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) b) hv.le])), ?_⟩
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1 + (b : ℝ) / U by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + (b : ℝ) / V by positivity)
  change Real.log (1 + b / U) + Real.log (1 + b / V) ≤ (b : ℝ) / U + (b : ℝ) / V
  linarith only [h₁, h₂]


set_option maxHeartbeats 1050000 in
/-- The original transition width is still small on the shifted
log-odds scale. The shift contributes O(1/K), uniformly in g/K. -/
theorem shifted_short_scale_small (c₁ δ : ℝ) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (s : Sequence) (K b : ℕ → ℕ) (h : TailSetting s K c₁ δ)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (shiftedSplit (s.params i) (K i) (b i)).ell * ShortWidth s δ K i ≤ ε := by
  intro ε hε
  let C : ℝ := 2 + 4 / c₁
  have hC : 0 < C := by unfold C; positivity
  let p i := Split.pure (s.params i) (K i)
  let w := ShortWidth s δ K
  let μ := min 1 (ε / 2)
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  have hB := boundary_of_tail_setting s K h
  have hA := h.2.2.2.2.1
  have hWH := short_width_scale_small h.1 h.2.2.1 hc₁ hδ hA rank_ratios h.2.2.2.1
  have hPure := (short_width_scales h.1 h.2.2.1 hc₁ hA rank_ratios).2
  have hP := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hA.1)
  filter_upwards [shifted_rank_populations c₁ hc₁ s K b hB hb,
    rank_window_numbers c₁ hc₁ s K b hB hb, hA.2.1, hPure,
    (tendsto_order.mp hWH).2 μ hμ, (tendsto_atTop.mp hP) (2 * C / ε),
    hb 1 (by norm_num)] with i HC HD HG HL HS HP HB
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  let p₀ := p i
  have hw : 0 < w i := zero_lt_one.trans_le (shortWidth_pos s hδ.le K i)
  obtain ⟨_, _, hK, hr, _, hout⟩ := HC
  have hr' : (100 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < a.r := by linarith only [hr']
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast HD.K_large.trans_lt' (by decide : 0 < 8)
  have hg₀ : (0 : ℝ) < p₀.g := by exact_mod_cast HD.g_large.trans_lt' (by decide : 0 < 8)
  have hwm : (a.r : ℝ) * K i ≤ p₀.m := by
    exact_mod_cast (show a.r * K i ≤ width a (K i) by unfold width; omega)
  have hU : (a.r : ℝ) * K i / 2 ≤ (p₀.m : ℝ) - p₀.K := by
    change _ ≤ (p₀.m : ℝ) - (K i : ℝ)
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a.r by linarith only [hr']) hK₀.le
    linarith only [hh, hwm]
  have hout' : (a.r : ℝ) * p₀.g ≤ 2 * v.N := hout
  have hV : (a.r : ℝ) * p₀.g / 4 ≤ (v.N : ℝ) - v.g := by
    have hh := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ a.r by linarith only [hr']) hg₀.le
    change _ ≤ (v.N : ℝ) - p₀.g
    linarith only [hh, hout']
  have hUr : 0 < (p₀.m : ℝ) - p₀.K := (div_pos (mul_pos hr₀ hK₀) (by norm_num)).trans_le hU
  have hVr : 0 < (v.N : ℝ) - v.g := (div_pos (mul_pos hr₀ hg₀) (by norm_num)).trans_le hV
  have hbR : (b i : ℝ) ≤ a.r := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] using HB
  have hBoundI : (b i : ℝ) / ((p₀.m : ℝ) - p₀.K) ≤ 2 / (K i : ℝ) := by
    apply (div_le_div_iff₀ hUr hK₀).mpr
    linarith only [mul_le_mul_of_nonneg_right hbR hK₀.le, hU]
  have hBoundO : (b i : ℝ) / ((v.N : ℝ) - v.g) ≤ 4 / (p₀.g : ℝ) := by
    apply (div_le_div_iff₀ hVr hg₀).mpr
    linarith only [mul_le_mul_of_nonneg_right hbR hg₀.le, hV]
  have hBoundG : 4 / (p₀.g : ℝ) ≤ (4 / c₁) / (K i : ℝ) := by
    change c₁ * (K i : ℝ) ≤ p₀.g at HG
    rw [← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hc₁ hK₀) (by simpa only [mul_comm] using HG)
  have hdif := (shifted_log_odds_change (K i) (b i) (by exact_mod_cast hK₀) (by exact_mod_cast hg₀)
    HD.width_le (sub_pos.mp hUr) (sub_pos.mp hVr)).2
  have hdif' : v.ell - p₀.ell ≤ C / (K i : ℝ) := by
    change v.ell - p₀.ell ≤ (b i : ℝ) / ((p₀.m : ℝ) - p₀.K) +
      (b i : ℝ) / ((v.N : ℝ) - v.g) at hdif
    refine hdif.trans ((add_le_add hBoundI (hBoundO.trans hBoundG)).trans_eq ?_)
    unfold C
    rw [add_div]
  have hP₀ : 0 < p₀.P := Real.sqrt_pos.mpr hK₀
  have hWH : w i * p₀.H ≤ μ := HS.le
  have hsmall : p₀.ell * w i ≤ ε / 2 := by
    have hh : p₀.ell ≤ p₀.H := by
      unfold Split.H
      exact le_add_of_nonneg_right (one_div_nonneg.mpr hP₀.le)
    exact (mul_comm _ _).le.trans
      ((mul_le_mul_of_nonneg_left hh hw.le).trans (hWH.trans (min_le_right _ _)))
  have hwP : w i ≤ p₀.P := by
    apply (div_le_one hP₀).mp
    have hh : 1 / p₀.P ≤ p₀.H := by
      unfold Split.H
      exact le_add_of_nonneg_left HL.2.2.le
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hh hw.le).trans (hWH.trans (min_le_left _ _))
  have hdiff : (v.ell - p₀.ell) * w i ≤ ε / 2 := by
    have hPP : p₀.P * p₀.P = (K i : ℝ) := Real.mul_self_sqrt hK₀.le
    calc
      _ ≤ (C / (K i : ℝ)) * w i := mul_le_mul_of_nonneg_right hdif' hw.le
      _ ≤ (C / (K i : ℝ)) * p₀.P := mul_le_mul_of_nonneg_left hwP (by positivity)
      _ = C / p₀.P := by
        rw [← hPP]
        field_simp [hP₀.ne']
      _ ≤ _ := by
        change 2 * C / ε ≤ p₀.P at HP
        apply (div_le_iff₀ hP₀).mpr
        linarith only [(div_le_iff₀ hε).mp HP]
  change v.ell * w i ≤ ε
  linarith only [hdiff, hsmall, show (v.ell - p₀.ell) * w i = v.ell * w i - p₀.ell * w i by ring]

end WindowRanks
