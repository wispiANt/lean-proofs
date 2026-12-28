module

public import Joined.Window.RankCentral
public import Joined.Window.WidthPath

@[expose] public section

open Filter
open scoped Topology

namespace Window

private theorem tendsto_relative_ratio_one {f g : ℕ → ℝ}
    (hg : ∀ᶠ i in atTop, 0 < g i) (h : LittleO (fun i => f i - g i) g) :
    Tendsto (fun i => f i / g i) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg, h (ε / 2) (by positivity)] with i hi hbound
  rw [Real.dist_eq, div_sub_one hi.ne', abs_div, abs_of_pos hi]
  rw [abs_of_pos hi] at hbound
  exact ((div_le_iff₀ hi).mpr hbound).trans_lt (by linarith)

private theorem tendsto_relative_sum {f g f' g' : ℕ → ℝ}
    (hf : Tendsto (fun i => f' i / f i) atTop (𝓝 1))
    (hg : Tendsto (fun i => g' i / g i) atTop (𝓝 1))
    (hpos : ∀ᶠ i in atTop, 0 < f i ∧ 0 < g i) :
    Tendsto (fun i => (f' i + g' i) / (f i + g i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hpos, hf (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with i hi hfi hgi
  have hBound (u v : ℝ) (hv : 0 < v) (h : dist (u / v) 1 < ε / 2) :
      |u - v| ≤ ε / 2 * v := by
    rw [Real.dist_eq, div_sub_one hv.ne', abs_div, abs_of_pos hv, div_lt_iff₀ hv] at h
    exact h.le
  have hSum := add_pos hi.1 hi.2
  have hB := (abs_add_le (f' i - f i) (g' i - g i)).trans
    (add_le_add (hBound _ _ hi.1 hfi) (hBound _ _ hi.2 hgi))
  rw [Real.dist_eq, div_sub_one hSum.ne', abs_div, abs_of_pos hSum]
  refine lt_of_le_of_lt ((div_le_iff₀ hSum).mpr ?_) (by linarith : ε / 2 < ε)
  convert hB using 1 <;> ring

/-- A relative change in the pure-width rank preserves the relative sizes
of the inside and outside populations and their two rates. -/
theorem width_move_ratios {s : Sequence} {K K' : ℕ → ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : s.Base) (hP : PureWidths s K) (hP' : PureWidths s K')
    (hA : AssumptionA s K c₁)
    (hMove : LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i)) :
    let b i := Split.pure (s.params i) (K i)
    let b' i := Split.pure (s.params i) (K' i)
    Tendsto (fun i => (K' i : ℝ) / K i) atTop (𝓝 1) ∧
    Tendsto (fun i => (b' i).α / (b i).α) atTop (𝓝 1) ∧
    Tendsto (fun i => (b' i).β / (b i).β) atTop (𝓝 1) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let b' i := Split.pure (a i) (K' i)
  have hSizes := hA.1.eventually_ge_atTop 1
  have hkpos : ∀ᶠ i in atTop, 0 < (K i : ℝ) :=
    hSizes.mono fun i hi => by exact_mod_cast (show 0 < K i by omega)
  have hRates := hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hGeom : ∀ᶠ i in atTop, 0 < ((b i).m : ℝ) ∧ 0 < ((b i).N : ℝ) ∧
      0 < ((b' i).m : ℝ) ∧ 0 < ((b' i).N : ℝ) ∧
      (a i).r * (K i : ℝ) ≤ (b i).m ∧
      c₁ * ((a i).r * (K i : ℝ)) ≤ 2 * (b i).N ∧
      ((b' i).m : ℝ) - (b i).m = (a i).r * ((K' i : ℝ) - K i) ∧
      ((b' i).N : ℝ) - (b i).N = -((a i).r * ((K' i : ℝ) - K i)) := by
    filter_upwards [hP, hP', hA.2.1, hRates] with i hi hi' hg hRate
    have hv := (hs.1 i).1
    have ht : (0 : ℝ) < (a i).t := by exact_mod_cast hv.2.1
    have hn : (0 : ℝ) < (b i).N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
    have hn' : (0 : ℝ) < (b' i).N := by exact_mod_cast Nat.sub_pos_of_lt hi'.2
    have hm : ((b i).m : ℝ) = (a i).t + (a i).r * K i := by simp [b, Split.pure, width]
    have hm' : ((b' i).m : ℝ) = (a i).t + (a i).r * K' i := by simp [b', Split.pure, width]
    have hN : ((b i).N : ℝ) = (a i).n - (b i).m := Nat.cast_sub hi.2.le
    have hN' : ((b' i).N : ℝ) = (a i).n - (b' i).m := Nat.cast_sub hi'.2.le
    have hα : 0 ≤ (b i).α := by
      rw [(width_identities hv (K i) hi.2 hi.1).1]
      positivity
    have hβ : (b i).β < 1 := by linarith only [hRate, hα]
    have hEq : ((a i).r : ℝ) * (b i).g = (1 + (b i).β) * (b i).N := by
      unfold Split.β Split.e
      field_simp
      ring
    have hG : c₁ * ((a i).r * (K i : ℝ)) ≤ ((a i).r : ℝ) * (b i).g := by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg ((a i).r))
    refine ⟨by rw [hm]; positivity, hn, by rw [hm']; positivity, hn', ?_, ?_, ?_, ?_⟩
    · linarith only [hm, ht]
    · apply hG.trans
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hβ]) hn.le
    · rw [hm, hm']; ring
    · rw [hN, hN', hm, hm']; ring
  have hM : Tendsto (fun i => ((b' i).m : ℝ) / (b i).m) atTop (𝓝 1) := by
    apply tendsto_relative_ratio_one (hGeom.mono fun _ h => h.1)
    intro ε hε
    filter_upwards [hGeom, hMove ε hε] with i h hd
    rw [h.2.2.2.2.2.2.1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos h.1]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (K i))] at hd
    calc
      _ ≤ ((a i).r : ℝ) * (ε * K i) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = ε * ((a i).r * K i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2.2.2.1 hε.le
  have hN : Tendsto (fun i => ((b' i).N : ℝ) / (b i).N) atTop (𝓝 1) := by
    apply tendsto_relative_ratio_one (hGeom.mono fun _ h => h.2.1)
    intro ε hε
    filter_upwards [hGeom, hMove (c₁ * ε / 2) (by positivity)] with i h hd
    rw [h.2.2.2.2.2.2.2, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos h.2.1]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (K i))] at hd
    calc
      _ ≤ ((a i).r : ℝ) * ((c₁ * ε / 2) * K i) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = (ε / 2) * (c₁ * ((a i).r * K i)) := by ring
      _ ≤ (ε / 2) * (2 * (b i).N) :=
        mul_le_mul_of_nonneg_left h.2.2.2.2.2.1 (by positivity)
      _ = _ := by ring
  refine ⟨tendsto_relative_ratio_one hkpos hMove, ?_, ?_⟩
  · apply (show Tendsto (fun i => (((b' i).m : ℝ) / (b i).m)⁻¹) atTop (𝓝 1) by
      simpa only [inv_one] using hM.inv₀ one_ne_zero).congr'
    filter_upwards [hP, hP', hGeom] with i hi hi' hG
    have hv := (hs.1 i).1
    have ht : 0 < ((a i).t : ℝ) := by exact_mod_cast hv.2.1
    rw [(width_identities hv (K i) hi.2 hi.1).1, (width_identities hv (K' i) hi'.2 hi'.1).1]
    rw [inv_div]
    change ((b i).m : ℝ) / (b' i).m = ((a i).t / ((b' i).m : ℝ)) / ((a i).t / ((b i).m : ℝ))
    field_simp [ht.ne', hG.1.ne', hG.2.2.1.ne']
  · apply (show Tendsto (fun i => (((b' i).N : ℝ) / (b i).N)⁻¹) atTop (𝓝 1) by
      simpa only [inv_one] using hN.inv₀ one_ne_zero).congr'
    filter_upwards [hP, hP', hGeom] with i hi hi' hG
    have hv := (hs.1 i).1
    have ht : 0 < ((a i).t : ℝ) := by exact_mod_cast hv.2.1
    have hu : 0 ≤ ((a i).u : ℝ) := by exact_mod_cast (hs.1 i).2.2.1
    have htu := (add_pos_of_pos_of_nonneg ht hu).ne'
    rw [(width_identities hv (K i) hi.2 hi.1).2, (width_identities hv (K' i) hi'.2 hi'.1).2]
    rw [inv_div]
    change ((b i).N : ℝ) / (b' i).N = (((a i).t + (a i).u) / ((b' i).N : ℝ)) /
      (((a i).t + (a i).u) / ((b i).N : ℝ))
    field_simp [htu, hG.2.1.ne', hG.2.2.2.1.ne']

theorem pure_width_rates_pos {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hP : PureWidths s K) :
    ∀ᶠ i in atTop, 0 < (Split.pure (s.params i) (K i)).α ∧
      0 < (Split.pure (s.params i) (K i)).β := by
  filter_upwards [hP] with i hi
  let z := Split.pure (s.params i) (K i)
  have hv := (hs.1 i).1
  have ht : (0 : ℝ) < (s.params i).t := by exact_mod_cast hv.2.1
  have hu : 0 ≤ ((s.params i).u : ℝ) := by exact_mod_cast (hs.1 i).2.2.1
  have hM : (0 : ℝ) < z.m := by
    exact_mod_cast Nat.add_pos_left hv.2.1 ((s.params i).r * K i)
  have hN : (0 : ℝ) < z.N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  obtain ⟨ha, hb⟩ := width_identities hv (K i) hi.2 hi.1
  change 0 < z.α ∧ 0 < z.β
  rw [ha, hb]
  exact ⟨div_pos ht hM, div_pos (add_pos_of_pos_of_nonneg ht hu) hN⟩

/-- Assumption (A) survives a relative change in the rank parameter. -/
theorem width_move_assumption {s : Sequence} {K K' : ℕ → ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : s.Base) (hP : PureWidths s K) (hP' : PureWidths s K')
    (hA : AssumptionA s K c₁)
    (hMove : LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i)) :
    AssumptionA s K' (c₁ / 4) := by
  let b i := Split.pure (s.params i) (K i)
  let b' i := Split.pure (s.params i) (K' i)
  obtain ⟨hK, hα, hβ⟩ := width_move_ratios hc₁ hs hP hP' hA hMove
  have hRates := (pure_width_rates_pos hs hP).and (pure_width_rates_pos hs hP')
  have hRates : ∀ᶠ i in atTop, 0 < (b i).α ∧ 0 < (b i).β ∧
      0 < (b' i).α ∧ 0 < (b' i).β :=
    hRates.mono fun _ hi => ⟨hi.1.1, hi.1.2, hi.2⟩
  have hBetween : Set.Ioo (1/2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hSize : ∀ᶠ i in atTop, (K i : ℝ) / 2 ≤ K' i ∧
      (K' i : ℝ) ≤ 2 * K i := by
    filter_upwards [hK.eventually hBetween, hA.1.eventually_ge_atTop 1] with i hi hki
    have hp : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
    have hl := (lt_div_iff₀ hp).mp hi.1
    have hu := (div_lt_iff₀ hp).mp hi.2
    constructor <;> linarith only [hl, hu]
  have hKInf : Tendsto K' atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hSize, hA.1.eventually_ge_atTop (2 * n)] with i hi hKi
    have h := (show (2 : ℝ) * n ≤ K i by exact_mod_cast hKi)
    exact_mod_cast (show (n : ℝ) ≤ K' i by linarith only [hi.1, h])
  have hg : ∀ᶠ i in atTop, c₁ / 4 * (K' i : ℝ) ≤ (b' i).g := by
    filter_upwards [hP, hP', hSize, hA.2.1, hMove (c₁ / 4) (by positivity)]
      with i hi hi' hSize hG hDiff
    have hG' : ((b' i).g : ℝ) = (b i).g - ((K' i : ℝ) - K i) := by
      change (((s.params i).d - K' i : ℕ) : ℝ) =
        (((s.params i).d - K i : ℕ) : ℝ) - ((K' i : ℝ) - K i)
      rw [Nat.cast_sub hi.1, Nat.cast_sub hi'.1]
      ring
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (K i))] at hDiff
    have hd := (le_abs_self ((K' i : ℝ) - K i)).trans hDiff
    have hh := mul_le_mul_of_nonneg_left hSize.2 (show 0 ≤ c₁ / 4 by positivity)
    have hn := mul_nonneg hc₁.le (Nat.cast_nonneg (α := ℝ) (K i))
    linarith only [hG', hG, hd, hh, hn]
  have hRateBounds : ∀ᶠ i in atTop,
      (b i).α / 2 ≤ (b' i).α ∧ (b' i).α ≤ 2 * (b i).α ∧
      (b i).β / 2 ≤ (b' i).β ∧ (b' i).β ≤ 2 * (b i).β := by
    filter_upwards [hα.eventually hBetween, hβ.eventually hBetween, hRates] with i ha hb hp
    have haL := (lt_div_iff₀ hp.1).mp ha.1
    have haU := (div_lt_iff₀ hp.1).mp ha.2
    have hbL := (lt_div_iff₀ hp.2.1).mp hb.1
    have hbU := (div_lt_iff₀ hp.2.1).mp hb.2
    exact ⟨by linarith only [haL], haU.le, by linarith only [hbL], hbU.le⟩
  have hSumRatio := tendsto_relative_sum hα hβ (hRates.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hSum : Tendsto (fun i => (b' i).α + (b' i).β) atTop (𝓝 0) := by
    have h := hSumRatio.mul hA.2.2.1
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hRates] with i hi
    exact div_mul_cancel₀ _ (add_pos hi.1 hi.2.1).ne'
  refine ⟨hKInf, hg, hSum, ?_⟩
  rcases hA.2.2.2 with hSame | ⟨⟨⟨A, hA₀, hA₁⟩, ⟨B, hB₀, hB₁⟩⟩, ⟨C, hC₀, hC₁⟩⟩
  · left
    have h := (hα.div hβ one_ne_zero).mul hSame
    simp only [div_one, one_mul] at h
    apply h.congr'
    filter_upwards [hRates] with i hp
    change ((b' i).α / (b i).α) / ((b' i).β / (b i).β) * ((b i).α / (b i).β) =
      (b' i).α / (b' i).β
    field_simp [hp.1.ne', hp.2.1.ne', hp.2.2.2.ne']
  · right
    refine ⟨⟨⟨4 * A, by positivity, ?_⟩, ⟨4 * B, by positivity, ?_⟩⟩,
      ⟨4 * C, by positivity, ?_⟩⟩
    · filter_upwards [hA₁, hRateBounds, hRates] with i h hi hp
      rw [abs_of_pos hp.1, abs_of_pos hp.2.1] at h
      rw [abs_of_pos hp.2.2.1, abs_of_pos hp.2.2.2]
      nlinarith only [hi.2.1, h, mul_le_mul_of_nonneg_left hi.2.2.1 hA₀.le]
    · filter_upwards [hB₁, hRateBounds, hRates] with i h hi hp
      rw [abs_of_pos hp.1, abs_of_pos hp.2.1] at h
      rw [abs_of_pos hp.2.2.1, abs_of_pos hp.2.2.2]
      nlinarith only [hi.2.2.2, h, mul_le_mul_of_nonneg_left hi.1 hB₀.le]
    · filter_upwards [hC₁, hRateBounds, hRates, hSize, hA.1.eventually_ge_atTop 1]
        with i h hi hp hk hKi
      have hk₀ : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
      have hk₀' : (0 : ℝ) < K' i := (half_pos hk₀).trans_le hk.1
      rw [abs_of_pos (add_pos hp.1 hp.2.1), abs_of_nonneg (by positivity : 0 ≤ 1 / (K i : ℝ))] at h
      rw [abs_of_pos (add_pos hp.2.2.1 hp.2.2.2),
        abs_of_nonneg (by positivity : 0 ≤ 1 / (K' i : ℝ))]
      have hInv : 1 / (K i : ℝ) ≤ 2 * (1 / (K' i : ℝ)) := by
        rw [mul_one_div]
        exact (div_le_div_iff₀ hk₀ hk₀').mpr (by linarith only [hk.2])
      have hUp := mul_le_mul_of_nonneg_left hInv hC₀.le
      nlinarith only [hi.2.1, hi.2.2.2, h, hUp]

/-- The central scale changes by a factor tending to one under a
relative change of width. -/
theorem width_move_scale {s : Sequence} {K K' : ℕ → ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : s.Base) (hP : PureWidths s K) (hP' : PureWidths s K')
    (hA : AssumptionA s K c₁)
    (hMove : LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i)) :
    let b i := Split.pure (s.params i) (K i)
    let b' i := Split.pure (s.params i) (K' i)
    Tendsto (fun i => (b' i).H / (b i).H) atTop (𝓝 1) := by
  let b i := Split.pure (s.params i) (K i)
  let b' i := Split.pure (s.params i) (K' i)
  have hA' := width_move_assumption hc₁ hs hP hP' hA hMove
  obtain ⟨hK, hα, hβ⟩ := width_move_ratios hc₁ hs hP hP' hA hMove
  have hPos := pure_width_rates_pos hs hP
  have hPos' := pure_width_rates_pos hs hP'
  have hSum := tendsto_relative_sum hα hβ hPos
  have hL := log_odds_rate hs hP hA
  have hL' := log_odds_rate hs hP' hA'
  have hLPos := hL.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hEllPos : ∀ᶠ i in atTop, 0 < (b i).ell := by
    filter_upwards [hLPos, hPos] with i hl hp
    have hf : 0 < (b i).ell / ((b i).α + (b i).β) := hl
    exact (div_pos_iff_of_pos_right (add_pos hp.1 hp.2)).mp hf
  have hEll : Tendsto (fun i => (b' i).ell / (b i).ell) atTop (𝓝 1) := by
    have he := (hL'.div hL one_ne_zero).mul hSum
    simp only [div_one, one_mul] at he
    apply he.congr'
    filter_upwards [hPos, hPos', hEllPos] with i hi hi' hle
    change ((b' i).ell / ((b' i).α + (b' i).β)) / ((b i).ell / ((b i).α + (b i).β)) *
      (((b' i).α + (b' i).β) / ((b i).α + (b i).β)) = (b' i).ell / (b i).ell
    have hsum : ((b i).α + (b i).β) ≠ 0 := (add_pos hi.1 hi.2).ne'
    have hsum' : ((b' i).α + (b' i).β) ≠ 0 := (add_pos hi'.1 hi'.2).ne'
    field_simp [hsum, hsum', hle.ne']
  have hSquare : Tendsto (fun i => (b' i).P / (b i).P) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hK
    rw [Real.sqrt_one] at h
    exact h.congr fun i => Real.sqrt_div (Nat.cast_nonneg _) _
  have hRecip : Tendsto (fun i => (1 / (b' i).P) / (1 / (b i).P)) atTop (𝓝 1) := by
    have h := hSquare.inv₀ one_ne_zero
    rw [inv_one] at h
    apply h.congr
    intro i
    simp [div_eq_mul_inv, mul_comm]
  exact tendsto_relative_sum hEll hRecip (hEllPos.and
    ((central_scale hs hP hA).2.mono fun i hi => one_div_pos.mpr hi.2.2.1))

end Window
