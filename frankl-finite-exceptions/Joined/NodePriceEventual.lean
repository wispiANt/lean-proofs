module

public import Joined.NodeClipGrowth
public import Joined.NodeDriftGrowth
public import Joined.NodeVarianceGrowth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

open Filter Topology in
theorem node_price_eventual {ι : Type*} (f : Filter ι) (P S : ι → ℝ)
    (q J C B θ κ H d δ c : ℝ) (hq : 1 ≤ q) (hc : 0 < c) (hC : 0 < C)
    (hk : 0 < κ) (hθ : 0 < θ) (hH : 0 ≤ H) (hδ : 0 < δ)
    (hp : Tendsto P f atTop) (hs : Tendsto (fun i => S i/P i) f (𝓝 0))
    (hmin : ∀ᶠ i in f, P i^(99/100:ℝ) ≤ S i) :
    ∀ᶠ i in f, let L := (↑⌊P i^(11/10:ℝ)⌋₊:ℝ)
      let M := 10*q*L
      let V := 16*S i^2+8*C^2*Real.log (P i)
      let t := δ*P i/(20*q)
      8 ≤ P i ∧ 1 ≤ S i ∧ C ≤ S i ∧ C ≤ P i/64 ∧ 2*C*J ≤ t ∧
      1 ≤ M ∧ L ≤ P i^2 ∧ L*(2*C) ≤ 16*S i^2 ∧
      128*(Real.log (4*M*P i^4)+2)*S i^2 ≤ L^2 ∧ 2*d ≤ Real.log (P i) ∧
      (∀ A ≤ P i^(1/8:ℝ), A*Real.exp (100*(B+1)+1) ≤ Real.exp (Real.log (P i)/4)) ∧
      64*(B+1)*S i^2 ≤ θ*P i^2 ∧ B*S i^2 ≤ P i^2 ∧
      2*V ≤ κ*t^2 ∧ 8*H*V ≤ t^2 ∧ 4*H ≤ Real.exp (Real.log (P i)/2) ∧
      ∀ W K : ℝ, 0 ≤ W → W ≤ P i^(11/10:ℝ) → c*P i^2 ≤ K →
        4*H*(W+L)*(S i*(4+4*Real.log (P i))) ≤ P i*K := by
  let a := δ/(20*q)
  have ha : 0 < a := by unfold a;positivity
  have hsp : ∀ᶠ i in f, P i^(99/100:ℝ) ≤ S i ∧ S i ≤ P i := by
    filter_upwards [hmin,hp.eventually (eventually_gt_atTop 0),hs.eventually (gt_mem_nhds zero_lt_one)]
      with i hi h₁ h₂
    exact ⟨hi,((div_lt_one h₁).mp h₂).le⟩
  have hv (x y : ℝ) (hy : 0 < y) :
      ∀ᶠ i in f, x*(16*S i^2+8*C^2*Real.log (P i)) ≤ y*(δ*P i/(20*q))^2 := by
    filter_upwards [node_variance_growth f P S (16*x) (y*a^2/2) (by positivity) hp hs,
      node_variance_growth f P S (8*x*C^2) (y*a^2/2) (by positivity) hp hs] with i h₁ h₂
    rw [show δ*P i/(20*q) = a*P i by unfold a;ring,mul_pow]
    linarith only [h₁.1,h₂.2]
  filter_upwards [hsp,node_clip_growth f P S q C hq hC hp hsp,
    node_drift_growth f P H c hH hc hp,node_variance_growth f P S (64*(B+1)) θ hθ hp hs,
    node_variance_growth f P S B 1 one_pos hp hs,hv 2 κ hk,hv (8*H) 1 one_pos,
    hp.eventually (eventually_ge_atTop 8),hp.eventually (eventually_ge_atTop (64*C)),
    hp.eventually (eventually_ge_atTop (2*C*J/a)),
    (Real.tendsto_log_atTop.comp hp).eventually (eventually_ge_atTop (2*d)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hp).eventually (eventually_ge_atTop C),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hp).eventually (eventually_ge_atTop (4*H)),
    (node_eventual_growth f P hp (1/8) (1/4) (Real.exp (100*(B+1)+1)) (by norm_num)).1]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ hi hC' hJ hlog hcs hh hA
  intro L M V t
  have hi' : 1 ≤ P i := by linarith
  have hp' : 0 < P i := by linarith
  have hsi := h₁.1
  have hs' : 1 ≤ S i := (Real.one_le_rpow hi' (by norm_num : (0:ℝ) ≤ 99/100)).trans hsi
  obtain ⟨hl,hm,hl',_,hu,hb⟩ := h₂
  refine ⟨hi,hs',le_trans hcs hsi,by linarith,?_,hm,?_,hu,hb,hlog,?_,h₄.1,?_,h₆,?_,?_,?_⟩
  · have := (div_le_iff₀ ha).mp hJ
    exact this.trans_eq (by unfold a t;ring)
  · apply hl'.trans
    simpa using Real.rpow_le_rpow_of_exponent_le hi' (by norm_num : (11/10:ℝ) ≤ 2)
  · intro A h
    rw [show Real.log (P i)/4 = Real.log (P i)*(1/4) by ring,← Real.rpow_def_of_pos hp']
    exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ((mul_comm _ _).le.trans hA)
  · simpa using h₅.1
  · simpa only [one_mul] using h₇
  · rw [show Real.log (P i)/2 = Real.log (P i)*(1/2) by ring,← Real.rpow_def_of_pos hp']
    exact hh
  · intro W K hw hw' hK
    exact h₃ W L (S i) K hw hw' (by linarith) hl' (by linarith) h₁.2 hK

end Window.Pairs
