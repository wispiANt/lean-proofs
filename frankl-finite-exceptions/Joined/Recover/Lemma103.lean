module

public import Joined.Recover.Lemma103a
public import Joined.Recover.LocalNearbyCounts

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- Lemma 10.3(b), with an exponentially vanishing tail function in the
rescaled rank cutoff for each fixed nearby-width radius. -/
theorem local_counts_rank : Stmt_10_3b := by
  intro B hB
  refine ⟨nearbyCountTail B,?_,?_⟩
  · have h : Tendsto (fun z : ℝ => -z/2) atTop atBot := by
      have hh : Tendsto (fun z : ℝ => z/(-2)) atTop atBot :=
        Tendsto.atTop_div_const_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      simpa only [div_neg,neg_div] using hh
    have hh := Real.tendsto_exp_atBot.comp h
    unfold nearbyCountTail
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x := 16*Real.exp (4*B/(1/3456 : ℝ)))).mul hh
  · intro s ρ hb hd hρ z hz ε hε
    have hθ := (width_deviation_scale s hb hd).2.1
    have hW := (width_deviation_divergence s hb hd).2.2
    have hW' := hW.eventually (eventually_ge_atTop (-32*Real.log (ε/4)))
    filter_upwards [eventually_local_rank_setup s hb hd ρ hρ B hB,
      hθ.eventually_lt_const (by norm_num : (0 : ℝ) < 1/30000),hW']
      with i hi hsmall hWlarge
    intro J hJ
    dsimp only
    obtain ⟨hY,hY',hp,hsetup⟩ := hi
    have hSet := hsetup J hJ
    have hh := local_nearby_count (s.params i) J _ B z (hb.1 i).1 hp hsmall.le hSet
      hJ.1 hB hz hY hY'
    have hTail : 4*Real.exp (-(J : ℝ)/16) ≤ ε := by
      have hLog : -(J : ℝ)/16 ≤ Real.log (ε/4) := by
        linarith only [hSet.inside_large,hWlarge]
      have h := Real.exp_le_exp.mpr hLog
      rw [Real.exp_log (by positivity)] at h
      linarith only [h]
    refine hh.trans ?_
    have hPeak : 0 ≤ peakAtom (s.params i) := (peak_atom_positive _ (hb.1 i).1).le
    gcongr

end Window.Recover
