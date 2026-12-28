module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Window.LogRate
public import Joined.Window.RankMass
public import Joined.Window.ShortWidth

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window

theorem central_scale {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K) {c₁ : ℝ} (hA : AssumptionA s K c₁) :
    let b i := Split.pure (s.params i) (K i)
    Tendsto (fun i => (b i).H) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, 0 < (b i).H ∧ 0 ≤ (b i).ell ∧ 0 < (b i).P ∧
      0 < (b i).W 0 ∧ 0 < ((b i).m : ℝ) - (b i).K ∧
      0 < ((b i).N : ℝ) - (b i).g) := by
  let b i := Split.pure (s.params i) (K i)
  have hEll := log_odds_rate hs hPure hA
  have hLpos := hEll.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hKℝ : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPInf : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKℝ
  have hPos : ∀ᶠ i in atTop, 0 < (b i).α + (b i).β := by
    filter_upwards [hPure] with i hi
    obtain ⟨hα, hβ⟩ := width_identities (hs.1 i).1 (K i) hi.2 hi.1
    rw [hα, hβ]
    have ht : (0 : ℝ) < (s.params i).t := by exact_mod_cast ((hs.1 i).1.2.1 : 0 < (s.params i).t)
    have hm : (0 : ℝ) < (b i).m := by exact_mod_cast Nat.add_pos_left (show 0 < (s.params i).t from (hs.1 i).1.2.1) _
    have hu : (0 : ℝ) ≤ (s.params i).u := by exact_mod_cast (hs.1 i).2.2.1
    exact add_pos_of_pos_of_nonneg (div_pos ht hm) (by positivity)
  have hEllT : Tendsto (fun i => (b i).ell) atTop (𝓝 0) := by
    have ht := hEll.mul (hA.2.2.1)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hPos] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hHT : Tendsto (fun i => (b i).H) atTop (𝓝 0) := by
    have h := hEllT.add hPInf.inv_tendsto_atTop
    simpa only [Split.H, one_div, add_zero, Pi.inv_apply] using h
  refine ⟨hHT, ?_⟩
  have hr := hs.2.1.eventually_ge_atTop 4
  have hSm := hA.2.2.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hPure, hPos, hLpos, hKℝ.eventually_gt_atTop 0, hr, hSm] with i hi hPos hiL hki hri hsi
  let a := s.params i
  have hk : (0 : ℝ) < (b i).K := hki
  have hPp : 0 < (b i).P := Real.sqrt_pos.mpr hk
  have hEllp : 0 < (b i).ell := by simpa using (lt_div_iff₀ hPos).mp hiL
  have hHp : 0 < (b i).H := add_pos hEllp (div_pos zero_lt_one hPp)
  have hr' : (4 : ℝ) ≤ a.r := by exact_mod_cast hri
  obtain ⟨hα, _⟩ := width_identities (hs.1 i).1 (K i) hi.2 hi.1
  have hαn : 0 ≤ (b i).α := by rw [hα]; positivity
  have hN : (0 : ℝ) < (b i).N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hM : (0 : ℝ) < (b i).m := by exact_mod_cast Nat.add_pos_left (show 0 < a.t from (hs.1 i).1.2.1) _
  have hA : (b i).a ≤ 1/2 := by
    have h := hαn
    unfold Split.α at h
    have hn : 0 ≤ (b i).a := by unfold Split.a; positivity
    nlinarith
  have hE : (b i).e ≤ 1/2 := by
    change (b i).α + ((a.r : ℝ) * (b i).e - 1) < 1 at hsi
    have hn : 0 ≤ (b i).e := by unfold Split.e; positivity
    nlinarith
  have hkM := (div_le_iff₀ hM).mp hA
  have hgN := (div_le_iff₀ hN).mp hE
  have hU : (0 : ℝ) < (b i).m - (b i).K := by linarith
  have hV : (0 : ℝ) < (b i).N - (b i).g := by linarith
  have hKZ : ((b i).K : ℤ) ≤ (b i).m := by
    exact_mod_cast (show ((b i).K : ℝ) ≤ (b i).m by linarith)
  have hgZ : ((b i).g : ℤ) ≤ (b i).N := by
    exact_mod_cast (show ((b i).g : ℝ) ≤ (b i).N by linarith)
  have hrank : ((b i).rank 0).Nonempty :=
    rank_nonempty_of_bounds hi.2.le hi.1 (by simp) (by simpa using hKZ)
      (by simp) (by simpa using hgZ)
  have hWp := rank_weight_pos hrank
  exact ⟨hHp, hEllp.le, hPp, hWp, hU, hV⟩


theorem central_rank_atoms (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (hs : s.Base) (hPure : PureWidths s K) (hA : AssumptionA s K c₁)
    (R : ℝ) (_hR : 0 < R) :
    let b i := Split.pure (s.params i) (K i)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ R / (b i).H →
      c * (b i).W 0 ≤ (b i).W j ∧ (b i).W j ≤ C * (b i).W 0 := by
  dsimp only
  let b i := Split.pure (s.params i) (K i)
  let a := s.params
  obtain ⟨c, C, hc, hC, h⟩ := paper_rank_log_expansion c₁ hc₁
  let d := min (min c (1/4)) (c₁/4)
  have hd : 0 < d := lt_min (lt_min hc (by norm_num)) (by positivity)
  let d₁ := 2 * (1 + 1/c₁)
  let B := C * (d + d * R^2 + R^2) + R + d₁ * R^2 / 2
  have hKInf : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPInf : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKInf
  have hPbig := hPInf.eventually_ge_atTop (R / d)
  have hRbig := hs.2.1.eventually_ge_atTop 4
  have hαβ := hA.2.2.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨Real.exp (-B), Real.exp B, Real.exp_pos _, Real.exp_pos _, ?_⟩
  filter_upwards [(central_scale hs hPure hA).2, h s K hs hPure hA, hPbig, hRbig,
    hαβ, hPure, hA.2.1] with i hi hlog hpB hr hSmall hvalid hg
  obtain ⟨hH, hEll, hP, hW₀, _, _⟩ := hi
  have hk : 0 < (K i : ℝ) := by
    have hP2 : (b i).P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith only [hP2, sq_pos_of_pos hP]
  have hg' : 0 < ((b i).g : ℝ) := (mul_pos hc₁ hk).trans_le hg
  have hP2 : (b i).P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr' : (4 : ℝ) ≤ (a i).r := by exact_mod_cast hr
  obtain ⟨hα, hβ⟩ := width_identities (hs.1 i).1 (K i) hvalid.2 hvalid.1
  have hα₀ : 0 ≤ (b i).α := by rw [hα]; positivity
  have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
  have hβ₀ : 0 ≤ (b i).β := by rw [hβ]; positivity
  have hA' : 0 ≤ (b i).a := by unfold Split.a; positivity
  have hE' : 0 ≤ (b i).e := by unfold Split.e; positivity
  have hma : ((b i).m : ℝ) - (b i).K ≥ K i := by
    have hm : 0 < ((b i).m : ℝ) := by
      exact_mod_cast Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) _
    have hb := hα₀
    unfold Split.α at hb
    have ha : (b i).a ≤ 1/2 := by nlinarith
    have he := (div_le_iff₀ hm).mp ha
    change ((K i : ℝ)) ≤ (1/2 : ℝ) * (b i).m at he
    change ((b i).m : ℝ) - K i ≥ K i
    linarith
  have hNe : ((b i).N : ℝ) - (b i).g ≥ (b i).g := by
    have hN : 0 < ((b i).N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hvalid.2
    change (b i).α + ((a i).r * (b i).e - 1) < 1 at hSmall
    have he : (b i).e ≤ 1/2 := by nlinarith
    have hb := (div_le_iff₀ hN).mp he
    linarith
  have hcStar : 0 ≤ (b i).cStar ∧ (b i).cStar ≤ d₁ := by
    have hratio : (1 : ℝ) / (a i).r ≤ 1/2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hKG : ((b i).K : ℝ) / (b i).g ≤ 1/c₁ := by
      apply (div_le_iff₀ hg').mpr
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hc₁).mpr (by
        change ((K i : ℝ) * c₁) ≤ (b i).g
        simpa [mul_comm] using hg)
    have hden : (0 : ℝ) < 1 - 1 / (a i).r := by linarith
    unfold Split.cStar
    refine ⟨div_nonneg (by positivity) hden.le, ?_⟩
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left
      (show (1/2 : ℝ) ≤ 1 - 1 / (a i).r by linarith)
      (show 0 ≤ d₁ by dsimp [d₁]; positivity)
    dsimp [d₁] at *
    linarith only [h, hKG]
  intro j hj
  let J := |(j : ℝ)|
  have hJp : J ≤ R * (b i).P := by
    have hl := (le_div_iff₀ hH).mp hj
    have hPH : 1 / (b i).P ≤ (b i).H := le_add_of_nonneg_left hEll
    have h := mul_le_mul_of_nonneg_left hPH (abs_nonneg (j : ℝ))
    have ht : J / (b i).P ≤ R := by linarith only [h, hl, mul_one_div J ((b i).P)]
    exact (div_le_iff₀ hP).mp ht
  have hJk : J ≤ d * K i := by
    have hRp := (div_le_iff₀ hd).mp hpB
    exact hJp.trans (by rw [← hP2]; nlinarith only [mul_le_mul_of_nonneg_right hRp hP.le])
  have hJc : J ≤ c * K i := hJk.trans
    (mul_le_mul_of_nonneg_right (le_trans (min_le_left ..) (min_le_left ..)) hk.le)
  have hd₁ : d ≤ 1/4 := (min_le_left ..).trans (min_le_right ..)
  have hd₂ : d ≤ c₁/4 := min_le_right ..
  have hJm : J ≤ (K i : ℝ) := hJk.trans (mul_le_of_le_one_left hk.le (hd₁.trans (by norm_num)))
  have hJg : J ≤ ((b i).g : ℝ) := hJk.trans ((mul_le_mul_of_nonneg_right
    (hd₂.trans (by linarith)) hk.le).trans hg)
  have hjRank : ((b i).rank j).Nonempty := by
    have hl := (abs_le.mp (show |(j : ℝ)| ≤ (K i : ℝ) from hJm)).1
    have hR := (abs_le.mp (show |(j : ℝ)| ≤ (K i : ℝ) from hJm)).2
    have hgl := (abs_le.mp (show |(j : ℝ)| ≤ ((b i).g : ℝ) from hJg)).1
    have hgr := (abs_le.mp (show |(j : ℝ)| ≤ ((b i).g : ℝ) from hJg)).2
    change ((b i).m : ℝ) - (K i : ℝ) ≥ K i at hma
    exact rank_nonempty_of_bounds hvalid.2.le hvalid.1
      (by exact_mod_cast (show 0 ≤ (K i : ℝ) + j by linarith))
      (by exact_mod_cast (show (K i : ℝ) + j ≤ (b i).m from
        (add_le_add_right hR _).trans (le_sub_iff_add_le.mp hma)))
      (by exact_mod_cast (show 0 ≤ ((b i).g : ℝ) - j by linarith))
      (by exact_mod_cast (show ((b i).g : ℝ) - j ≤ (b i).N by linarith))
  have hw : 0 < (b i).W j := rank_weight_pos hjRank
  have hlogj := hlog j hJc
  have hL : |(b i).ell * (j : ℝ)| ≤ R := by
    rw [abs_mul, abs_of_nonneg hEll]
    have hH' : (b i).ell ≤ (b i).H := le_add_of_nonneg_right (by positivity)
    have h := (le_div_iff₀ hH).mp hj
    exact (mul_le_mul_of_nonneg_right hH' (abs_nonneg _)).trans (by simpa [mul_comm] using h)
  have hS : (j : ℝ)^2 / K i ≤ R^2 := by
    rw [← sq_abs]
    apply (div_le_iff₀ hk).mpr
    rw [← hP2, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hJp 2
  have hD : J / K i ≤ d := (div_le_iff₀ hk).mpr hJk
  have hR₃ : J^3 / (K i : ℝ)^2 ≤ d * R^2 := by
    rw [show J^3 / (K i : ℝ)^2 = (J / K i) * ((j : ℝ)^2 / K i) by rw [← sq_abs (j : ℝ)]; unfold J; ring]
    exact mul_le_mul hD hS (by positivity) hd.le
  have hErr : |Real.log ((b i).W j / (b i).W 0) - (b i).ell * j +
          (b i).cStar * (j : ℝ)^2 / (2 * K i)| ≤ C * (d + d * R^2 + R^2) := by
    apply hlogj.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    have h01 : (b i).α + (b i).β ≤ 1 := hSmall.le
    have hV := mul_le_mul_of_nonneg_right h01 (div_nonneg (sq_nonneg (j : ℝ)) hk.le)
    rw [one_mul] at hV
    have he : ((b i).α + (b i).β) * (j : ℝ)^2 / K i ≤ R^2 := by
      simpa only [mul_div_assoc] using hV.trans hS
    exact add_le_add (add_le_add hD hR₃) he
  have hQ : |(b i).cStar * (j : ℝ)^2 / (2 * K i)| ≤ d₁ * R^2 / 2 := by
    rw [abs_of_nonneg (show 0 ≤ (b i).cStar * (j : ℝ)^2 / (2 * K i) from
      div_nonneg (mul_nonneg hcStar.1 (sq_nonneg _)) (by positivity))]
    calc
      _ = (b i).cStar * ((j : ℝ)^2 / K i) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hcStar.2 hS (by positivity)
        (by dsimp [d₁]; positivity)) (by norm_num)
  let y := Real.log ((b i).W j / (b i).W 0)
  have hy : |y| ≤ B := by
    change |y - (b i).ell * j + (b i).cStar * (j : ℝ)^2 / (2 * K i)| ≤ _ at hErr
    obtain ⟨h1, h2⟩ := abs_le.mp hErr
    obtain ⟨h3, h4⟩ := abs_le.mp hL
    obtain ⟨h5, h6⟩ := abs_le.mp hQ
    unfold B
    exact abs_le.mpr ⟨by linarith only [h1,h3,h6], by linarith only [h2,h4,h5]⟩
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hY := Real.exp_log (div_pos hw hW₀)
  have hLow := Real.exp_le_exp.mpr hy₁
  have hHigh := Real.exp_le_exp.mpr hy₂
  change Real.exp (-B) ≤ Real.exp (Real.log ((b i).W j / (b i).W 0)) at hLow
  change Real.exp (Real.log ((b i).W j / (b i).W 0)) ≤ Real.exp B at hHigh
  rw [hY] at hLow hHigh
  exact ⟨(le_div_iff₀ hW₀).mp hLow, by simpa [mul_comm] using (div_le_iff₀ hW₀).mp hHigh⟩


private theorem finite_rank_mass_lower {a : Parameters} (K : ℕ) (hk : 1 ≤ K)
    (c : ℝ) (hc : 0 < c) :
    let b := Split.pure a K
    0 < b.H → 0 ≤ b.ell → 0 ≤ b.W 0 →
    (∀ j : ℤ, |(j : ℝ)| ≤ 1 / b.H → c * b.W 0 ≤ b.W j) →
    c * b.W 0 / b.H ≤ ((block a K).card : ℝ) / (slice a.n a.d).card := by
  dsimp only
  let b := Split.pure a K
  intro hp hl hw hWin
  have hk' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hk)
  have hk₁ : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hP : 0 < b.P := Real.sqrt_pos.mpr hk'
  have hP2 : b.P^2 = (K : ℝ) := Real.sq_sqrt hk'.le
  have hPK : b.P ≤ K := by
    have hp₁ : (1 : ℝ) ≤ b.P := (Real.le_sqrt (by norm_num) hk'.le).mpr (by simpa using hk₁)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) hP.le, hP2]
  have hH : 1 / b.P ≤ b.H := le_add_of_nonneg_left hl
  have hHP : 1 / b.H ≤ b.P := (div_le_iff₀ hp).mpr (by
    simpa only [one_div, inv_mul_cancel₀ hP.ne', mul_comm] using
      mul_le_mul_of_nonneg_right hH hP.le)
  let N := ⌊1 / b.H⌋₊
  have hN : (N : ℝ) ≤ 1 / b.H := Nat.floor_le (div_nonneg zero_le_one hp.le)
  have hNK : N ≤ K := by exact_mod_cast (hN.trans (hHP.trans hPK))
  have hCard : 1 / b.H ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  rw [block_mass_eq]
  change c * b.W 0 / b.H ≤ ∑ l ∈ range (K + 1), b.W (-(l : ℤ))
  calc
    _ ≤ (c * b.W 0) * ((N : ℝ) + 1) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hCard (mul_nonneg hc.le hw)
    _ = ∑ _l ∈ range (N + 1), c * b.W 0 := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ ∑ l ∈ range (N + 1), b.W (-(l : ℤ)) := by
      apply sum_le_sum
      intro l hl
      apply hWin
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (by exact_mod_cast (show l ≤ N from Nat.le_of_lt_succ (mem_range.mp hl)) : (l : ℝ) ≤ N).trans hN
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_subset_range.mpr (Nat.add_le_add_right hNK 1))
      (fun l _ _ => by unfold Split.W; positivity)

theorem rank_ratios : Stmt_21_1 := by
  refine ⟨fun a b j hm hK hj => rank_ratio b j hm hK hj,
    fun a b i j hm hK hij hi hj => rank_ratio_antitone b hm hK hij hi hj, ?_⟩
  intro c₁ hc₁
  obtain ⟨c, C, hc, hC, hExp⟩ := paper_rank_log_expansion c₁ hc₁
  refine ⟨c, C, hc, hC, fun s K hs hPure hA => ?_⟩
  let b i := Split.pure (s.params i) (K i)
  refine ⟨hExp s K hs hPure hA, log_odds_rate hs hPure hA, ?_, central_rank_atoms c₁ hc₁ s K hs hPure hA, ?_⟩
  · obtain ⟨c₀, _, hc₀, _, hWin⟩ := central_rank_atoms c₁ hc₁ s K hs hPure hA 1 one_pos
    have hscl := central_scale hs hPure hA
    have hHsmall := hscl.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hKbig := hA.1.eventually_ge_atTop 1
    constructor
    · refine ⟨5 * Real.exp (1/2), by positivity, ?_⟩
      filter_upwards [hHsmall, hscl.2, hKbig, hPure, hA.2.1] with i hsmall hsc hK hP hg
      obtain ⟨hH, hEll, _, hw, hU, hV⟩ := hsc
      have hkg : 0 < ((b i).g : ℝ) :=
        (mul_pos hc₁ (by exact_mod_cast (show 0 < K i from hK))).trans_le hg
      have h0 : ((b i).rank 0).Nonempty := card_pos.mp (by
        by_contra! hz
        have hem := Nat.eq_zero_of_le_zero hz
        change 0 < (b i).W 0 at hw
        unfold Split.W at hw
        rw [hem, Nat.cast_zero, zero_div] at hw
        exact (lt_irrefl _ hw).elim)
      have he := (finite_rank_mass_upper (K i) hP.2.le hP.1 hK h0 hU hkg hV hEll hH hsmall.le).1
      change |((block (s.params i) (K i)).card : ℝ) / (slice (s.params i).n (s.params i).d).card| ≤
        (5 * Real.exp (1/2)) * |(b i).W 0 / (b i).H|
      rw [abs_of_nonneg (by positivity : 0 ≤ ((block (s.params i) (K i)).card : ℝ) /
        (slice (s.params i).n (s.params i).d).card),
        abs_of_nonneg (div_nonneg hw.le hH.le), ← mul_div_assoc]
      exact he
    · refine ⟨1 / c₀, by positivity, ?_⟩
      filter_upwards [hscl.2, hKbig, hWin] with i hsc hK hwin
      obtain ⟨hH, hEll, _, hw, _, _⟩ := hsc
      have he := finite_rank_mass_lower (K i) hK c₀ hc₀ hH hEll hw.le fun j hj => (hwin j hj).1
      change |(b i).W 0 / (b i).H| ≤ 1/c₀ *
        |((block (s.params i) (K i)).card : ℝ) / (slice (s.params i).n (s.params i).d).card|
      rw [abs_of_nonneg (div_nonneg hw.le hH.le),
        abs_of_nonneg (by positivity : 0 ≤ ((block (s.params i) (K i)).card : ℝ) /
          (slice (s.params i).n (s.params i).d).card)]
      rw [one_div_mul_eq_div]
      apply (le_div_iff₀ hc₀).mpr
      simpa only [mul_div_assoc, mul_comm] using he
  · intro ε hε
    have hq : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq
    have ht' : Tendsto (fun n : ℕ => (5 * Real.exp (1/2)) * Real.exp (-(1 : ℝ))^n)
        atTop (𝓝 0) := by simpa using ht.const_mul (5 * Real.exp (1/2))
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 1).and
      (ht'.eventually (gt_mem_nhds hε))).exists
    let A := 4 * (n : ℝ)
    have hApos : 0 < A := mul_pos (by norm_num) (by exact_mod_cast (show 0 < n from hn))
    have hε' : (5 * Real.exp (1/2)) * Real.exp (-A / 4) ≤ ε := by
      rw [show -A/4 = (n : ℝ) * (-(1 : ℝ)) by dsimp [A]; ring, Real.exp_nat_mul]
      exact hn'.le
    obtain ⟨hHT, hPos⟩ := central_scale hs hPure hA
    have hHsmall := hHT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hKbig := hA.1.eventually_ge_atTop 1
    refine ⟨A, hApos, ?_⟩
    filter_upwards [hHsmall, hPos, hKbig, hPure, hA.2.1] with i hsmall hsc hK hP hg
    obtain ⟨hH, hEll, _, hw, hU, hV⟩ := hsc
    have hkg : 0 < ((b i).g : ℝ) :=
      (mul_pos hc₁ (by exact_mod_cast (show 0 < K i from hK))).trans_le hg
    have h0 : ((b i).rank 0).Nonempty := card_pos.mp (by
      by_contra! hz
      have hem := Nat.eq_zero_of_le_zero hz
      change 0 < (b i).W 0 at hw
      unfold Split.W at hw
      rw [hem, Nat.cast_zero, zero_div] at hw
      exact (lt_irrefl _ hw).elim)
    have he := (finite_rank_mass_upper (K i) hP.2.le hP.1 hK h0 hU hkg hV hEll hH
      hsmall.le).2 (A / (b i).H) (div_nonneg hApos.le hH.le)
    have hCancel : -(b i).H * (A / (b i).H) / 4 = -A/4 := by
      have hp : (b i).H ≠ 0 := hH.ne'
      have hprod : (b i).H * (A / (b i).H) = A := by
        rw [mul_comm, div_mul_cancel₀ _ hp]
      rw [neg_mul, hprod]
    rw [hCancel] at he
    rw [← neg_div] at he
    exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε' hw.le) hH.le)

end Window
