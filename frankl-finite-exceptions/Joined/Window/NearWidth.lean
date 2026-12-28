module

public import Joined.Window.Parameters

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem theta_width_tendsto {s : Sequence} (h : s.Base) :
    Tendsto (fun i => (s.params i).ϑ) atTop (𝓝 0) := by
  have hb i := width_parameters (h.1 i).1 (h.1 i).2.2.1
  have hs := h.2.2.add h.2.2
  rw [add_zero] at hs
  exact tendsto_const_nhds.squeeze hs (fun i => (hb i).2.1.le)
    (fun i => (hb i).2.2.2.1)

theorem near_width_rates {s : Sequence} (hs : s.Base) {K : ℕ → ℕ}
    (hPure : PureWidths s K)
    (hn : Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1)) :
    let b i := Split.pure (s.params i) (K i)
    Tendsto (fun i => (K i : ℝ) / (s.params i).W) atTop (𝓝 1) ∧
    Tendsto (fun i => (b i).α / (s.params i).ϑ) atTop (𝓝 1) ∧
    Tendsto (fun i => (b i).β / (s.params i).ϑ) atTop (𝓝 1) ∧
    (∀ᶠ i in atTop, (1 / 3 : ℝ) * (K i : ℝ) ≤ (b i).g) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  have hpos i : 0 < (a i).w := by
    have hv := (hs.1 i).1
    have ht : (0 : ℝ) < (a i).t := by exact_mod_cast (show 0 < (a i).t from hv.2.1)
    have hr : (0 : ℝ) < (a i).r := by exact_mod_cast (show 0 < (a i).r from (by decide : 0 < 3).trans_le hv.1)
    have hϑ := (width_parameters hv (hs.1 i).2.2.1).2.1
    exact mul_pos hr (div_pos (div_pos ht hr) hϑ)
  have hwidth : ∀ᶠ i in atTop, (b i).m / (a i).w < (3 / 2 : ℝ) :=
    hn.eventually (gt_mem_nhds (by norm_num))
  have hWtwo : ∀ᶠ i in atTop, (a i).w ≤ (a i).n / 2 := Eventually.of_forall fun i =>
    (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.2.2.2.2.1
  have hNge : ∀ᶠ i in atTop, (a i).w / 2 ≤ ((b i).N : ℝ) := by
    filter_upwards [hPure, hwidth, hWtwo] with i hi hmi hwi
    have hN : ((b i).N : ℝ) = (a i).n - ((b i).m : ℝ) := Nat.cast_sub hi.2.le
    have : ((b i).m : ℝ) < (3 / 2 : ℝ) * (a i).w := (div_lt_iff₀ (hpos i)).mp hmi
    linarith
  have hK₁ : Tendsto (fun i => (K i : ℝ) / (a i).W) atTop (𝓝 1) := by
    have ht := hn.sub (theta_width_tendsto hs)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [hPure] with i hi
    exact (local_width_ratios (hs.1 i).1 (hs.1 i).2.2.1 (K i) hi.2 hi.1).1.symm
  have hA₁ : Tendsto (fun i => (b i).α / (a i).ϑ) atTop (𝓝 1) := by
    have ht := hn.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [inv_one] at ht
    apply ht.congr'
    filter_upwards [hPure] with i hi
    rw [(local_width_ratios (hs.1 i).1
      (hs.1 i).2.2.1 (K i) hi.2 hi.1).2.1, inv_div]
    rfl
  have hB₁ : Tendsto (fun i => (b i).β / (a i).ϑ) atTop (𝓝 1) := by
    have ht : Tendsto (fun i => (b i).m / (a i).w - 1) atTop (𝓝 (0 : ℝ)) := by
      have ht' := hn.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [sub_self] at ht'
      exact ht'
    have hsmall : Tendsto (fun i => 2 * |((b i).m : ℝ) / (a i).w - 1|) atTop (𝓝 0) := by
      simpa using ((tendsto_zero_iff_abs_tendsto_zero _).mp ht).const_mul 2
    have hm : Tendsto (fun i => ((b i).m - (a i).w) / ((b i).N : ℝ)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      apply tendsto_const_nhds.squeeze' hsmall (Eventually.of_forall fun _ => abs_nonneg _)
      filter_upwards [hNge] with i hi
      have hNpos : (0 : ℝ) < (b i).N := (by linarith [hpos i] : 0 < (a i).w / 2).trans_le hi
      have heq : |((b i).m : ℝ) / (a i).w - 1| = |((b i).m : ℝ) - (a i).w| / (a i).w := by
        rw [div_sub_one (hpos i).ne', abs_div, abs_of_pos (hpos i)]
      rw [heq, abs_div, abs_of_pos hNpos, show (2 : ℝ) = 1 / (1 / 2) by norm_num]
      rw [show (1 / (1 / 2) : ℝ) * (|((b i).m : ℝ) - (a i).w| / (a i).w) =
        |((b i).m : ℝ) - (a i).w| / ((a i).w / 2) by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith [hpos i]) hi
    have hOne : Tendsto (fun i => 1 + ((b i).m - (a i).w) / (b i).N) atTop (𝓝 (1 : ℝ)) :=
      by simpa using tendsto_const_nhds.add hm
    apply hOne.congr'
    filter_upwards [hPure] with i hi
    exact (local_width_ratios (hs.1 i).1 (hs.1 i).2.2.1 (K i) hi.2 hi.1).2.2.symm
  refine ⟨hK₁, hA₁, hB₁, ?_⟩
  filter_upwards [hPure, hwidth, hWtwo] with i hi hmi hwi
  have hNm := (div_lt_iff₀ (hpos i)).mp hmi
  have hr : (0 : ℝ) < (a i).r := by
    exact_mod_cast (show 0 < (a i).r from (by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
  have hu' : ((a i).u : ℝ) = ((a i).r : ℝ) * (a i).d - (a i).n := by simp [Parameters.u]
  have hm : ((b i).m : ℝ) = (a i).t + ((a i).r : ℝ) * K i := by simp [b, Split.pure, width]
  have he : ((b i).g : ℝ) = (a i).d - (K i : ℝ) := Nat.cast_sub hi.1
  rw [he]
  apply le_of_mul_le_mul_left _ hr
  have ht := Nat.cast_nonneg (α := ℝ) (a i).t
  nlinarith

theorem near_width_A {s : Sequence} (hs : s.Base) {K : ℕ → ℕ} {c₁ : ℝ}
    (hPure : PureWidths s K) (hc₁ : c₁ ≤ 1 / 3)
    (hn : Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1)) :
    AssumptionA s K c₁ ∧ Tendsto (fun i =>
      (Split.pure (s.params i) (K i)).α / (Split.pure (s.params i) (K i)).β) atTop (𝓝 1) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  obtain ⟨hK, hA, hB, hg⟩ := near_width_rates hs hPure hn
  have hϑ i := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
  have hαβ : Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) := by
    have h := hA.div hB (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_self one_ne_zero] at h
    apply h.congr
    intro i
    exact div_div_div_cancel_right₀ (hϑ i).ne' _ _
  have hαβ₀ : Tendsto (fun i => (b i).α + (b i).β) atTop (𝓝 0) := by
    have h := (hA.add hB).mul (theta_width_tendsto hs)
    rw [mul_zero] at h
    apply h.congr
    intro i
    rw [add_mul, div_mul_cancel₀ _ (hϑ i).ne', div_mul_cancel₀ _ (hϑ i).ne']
  refine ⟨⟨?_, ?_, hαβ₀, Or.inl hαβ⟩, hαβ⟩
  · refine tendsto_atTop.mpr fun M => ?_
    have hLarge := (Sequence.width_tendsto hs).eventually_ge_atTop (2 * (M : ℝ) + 1)
    have hKhalf := hK.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hLarge, hKhalf] with i hWi hi
    have hWi' : 0 < (a i).W := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hp := (lt_div_iff₀ hWi').mp hi
    exact_mod_cast (show (M : ℝ) ≤ K i by linarith)
  · exact hg.mono fun i hi => (mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg _)).trans hi

end Window
