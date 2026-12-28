module

public import Joined.Window.RankExpansion

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem log_one_add_div_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 0 < x i) :
    Tendsto (fun i => Real.log (1 + x i) / x i) atTop (𝓝 1) := by
  have hHalf := hx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hSmall := hx.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [hpos, hHalf, hSmall] with i hi hHi hSi
  rw [Real.dist_eq, div_sub_one hi.ne', abs_div, abs_of_pos hi]
  have hErr := log_one_add_error (x := x i) (by rw [abs_of_pos hi]; exact hHi.le)
  rw [abs_of_pos hi] at hErr
  exact ((div_le_iff₀ hi).mpr (by linarith only [hErr] : _ ≤ _) :
    |Real.log (1 + x i) - x i| / x i ≤ 2 * x i).trans_lt (by linarith)

theorem log_odds_rate {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K) {c₁ : ℝ} (hA : AssumptionA s K c₁) :
    let b i := Split.pure (s.params i) (K i)
    Tendsto (fun i => (b i).ell / ((b i).α + (b i).β)) atTop (𝓝 1) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let den i := (1 - (b i).α) * (1 - (b i).e)
  let x i := ((b i).α + (b i).β) / den i
  have hnon : ∀ᶠ i in atTop, 0 < (b i).α ∧ 0 ≤ (b i).β := by
    filter_upwards [hPure] with i hi
    obtain ⟨hα, hβ⟩ := width_identities (hs.1 i).1 (K i) hi.2 hi.1
    have hN : (0 : ℝ) < (b i).N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
    have ht : (0 : ℝ) < (a i).t := by exact_mod_cast (show 0 < (a i).t from (hs.1 i).1.2.1)
    have hm : (0 : ℝ) < (b i).m := by
      exact_mod_cast (Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) ((a i).r * K i))
    have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
    exact ⟨hα ▸ div_pos ht hm, hβ ▸ div_nonneg (add_nonneg ht.le hu) hN.le⟩
  have hSum := hA.2.2.1
  have hα : Tendsto (fun i => (b i).α) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hSum (hnon.mono fun _ hi => hi.1.le)
      (hnon.mono fun _ hi => le_add_of_nonneg_right hi.2)
  have hβ : Tendsto (fun i => (b i).β) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hSum (hnon.mono fun _ hi => hi.2)
      (hnon.mono fun _ hi => le_add_of_nonneg_left hi.1.le)
  have hr : Tendsto (fun i => ((a i).r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.1
  have he : Tendsto (fun i => (b i).e) atTop (𝓝 0) := by
    have hB := (hβ.add (tendsto_const_nhds (x := (1 : ℝ)))).mul hr.inv_tendsto_atTop
    rw [mul_zero] at hB
    apply hB.congr
    intro i
    have hr' : (0 : ℝ) < (a i).r := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    change ((a i).r * (b i).e - 1 + 1) * ((a i).r : ℝ)⁻¹ = (b i).e
    rw [sub_add_cancel]
    field_simp
  have hDen : Tendsto den atTop (𝓝 1) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hα
    have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub he
    simpa only [den, sub_zero, mul_one] using h₁.mul h₂
  have hDp := hDen.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hXpos : ∀ᶠ i in atTop, 0 < x i := by
    filter_upwards [hnon, hDp] with i hi hdi
    exact div_pos (add_pos_of_pos_of_nonneg hi.1 hi.2) hdi
  have hX : Tendsto x atTop (𝓝 0) := by
    have h := hSum.div hDen (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [zero_div] at h
    exact h
  have ht := (log_one_add_div_limit hX hXpos).div hDen (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_self (one_ne_zero : (1 : ℝ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [hnon, hDp] with i hi hdp
  have hr' : (0 : ℝ) < (a i).r := by
    exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hαa : 1 - (b i).α = (a i).r * (b i).a := by simp [Split.α]
  have hba : (b i).α + (b i).β = (a i).r * ((b i).e - (b i).a) := by
    unfold Split.α Split.β
    ring
  have hSumPos : 0 < (b i).α + (b i).β := add_pos_of_pos_of_nonneg hi.1 hi.2
  have hArg :
      1 + x i = (b i).e * (1 - (b i).a) / ((b i).a * (1 - (b i).e)) := by
    change 1 + ((b i).α + (b i).β) / den i = _
    have hm : (b i).a * (1 - (b i).e) ≠ 0 := by
      intro hn
      have hzero : den i = 0 := by
        unfold den
        rw [hαa, mul_assoc, hn, mul_zero]
      exact hdp.ne' hzero
    unfold den
    rw [hαa, hba, mul_assoc, mul_div_mul_left _ _ hr'.ne']
    apply (eq_div_iff hm).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm]
    ring
  change Real.log (1 + x i) / x i / den i = (b i).ell / ((b i).α + (b i).β)
  rw [hArg, ← Split.ell]
  change (b i).ell / (((b i).α + (b i).β) / den i) / den i = _
  field_simp

end Window
