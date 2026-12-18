module
public import Krivine.MixInverse

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries Metric Filter Topology

def base (μ r : ℝ) := Real.sin r + μ * Real.sin r ^ 3 / 6
def errorBound (μ r : ℝ) := (1-μ) * (Real.sinh r / Real.cos r)^2 * r / 3

theorem positive_base {μ r : ℝ} (hm : 0 ≤ μ) (hr : 0 < r) (hr' : r < Real.pi/2) :
    0 < base μ r := by
  have h := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.pi_pos])
  unfold base
  positivity

theorem disk_to_good {ι : Type} {s : Finset ι} {p t : ι → ℝ} {μ : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) (hm : ∑ i ∈ s, p i * t i = μ) :
    ∃ G, Good G ∧ jet G = subst (jet Complex.sin) (mixture s p t) ∧
    ∀ z, ‖z‖ < Real.pi/2 → base μ ‖z‖ ≤ ‖G z‖ ∧ ‖G z - z‖ ≤ errorBound μ ‖z‖ := by
  obtain ⟨G,h0,hd⟩ := Disk.mixture_bounds hp h1 ht hm
  have hm0 : 0 ≤ μ := hm ▸ Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (ht i hi).1)
  have hdiff : DifferentiableOn ℂ G (ball 0 (Real.pi/2)) := by
    intro z hz
    exact (hd z (by simpa [mem_ball] using hz)).1.differentiableAt.differentiableWithinAt
  refine ⟨G, ⟨h0, ?_, ?_, ?_⟩, primitive_identity ht h0 ?_, fun z hz => (hd z hz).2⟩
  · rw [(hd 0 (by simp [Real.pi_pos])).1.deriv]
    simp [slope, ← Complex.ofReal_sum, h1]
  · intro z hz
    exact hdiff.analyticAt (isOpen_ball.mem_nhds (by simpa [mem_ball] using hz))
  · intro z hz hn
    exact norm_pos_iff.mp ((positive_base hm0 (norm_pos_iff.mpr hn) hz).trans_le (hd z hz).2.1)
  · filter_upwards [ball_mem_nhds (0:ℂ) (half_pos Real.pi_pos)] with z hz
    exact (hd z (by simpa [mem_ball] using hz)).1

variable {x y : ℝ} {c : PowerSeries ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1)

theorem approximation {N : ℕ} (hN : 0 < N)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ G, Good G ∧ jet G = subst (jet Complex.sin) (Mix.forward x y N) ∧
    ∀ z, ‖z‖ < Real.pi/2 → base (x*y) ‖z‖ ≤ ‖G z‖ ∧
      ‖G z - z‖ ≤ errorBound (x*y) ‖z‖ :=
  disk_to_good (fun i _ => Mix.weight_nonneg hx hy N i) (Mix.weight_sum x y N)
    (fun _ h => Mix.node_mem h) (Mix.node_mean x y hN)

include hx hy

theorem rev_limit (hc : Inverts x y c) (n : ℕ) :
    Tendsto (fun N => coeff n (rev (Mix.forward x y N))) atTop (𝓝 ((coeff n c : ℝ):ℂ)) :=
  Mix.inverse_limit hx hy hc
    (fun N => (rev_spec _ (Mix.forward_zero x y N) (Mix.forward_one x y N)).2.2) n

theorem exact_direct (hc : Inverts x y c) {r m : ℝ} (hr : 0 < r) (hr' : r < Real.pi/2)
    (hm : 0 < m) (hb : m ≤ base (x*y) r) (n : ℕ) :
    |coeff (n+1) c| ≤ r * Real.cosh r / ((n:ℝ)+1) * (1/m)^(n+1) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  apply le_of_tendsto (rev_limit hx hy hc (n+1)).norm
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨G,hg,hjet,hbound⟩ := approximation hN hx hy
  apply direct_bound hg (Mix.forward_zero x y N) (Mix.forward_one x y N) hjet hr hr' hm
  intro z hz
  exact hb.trans (by simpa [hz] using (hbound z (hz.trans_lt hr')).1)

theorem exact_diff (hc : Inverts x y c) {r m D : ℝ} (hr : 0 < r) (hr' : r < Real.pi/2)
    (hm : 0 < m) (hb : m ≤ base (x*y) r) (hmr : m ≤ r) (hd : errorBound (x*y) r ≤ D)
    (n : ℕ) :
    ‖((coeff (n+1) c : ℝ) : ℂ) - coeff (n+1) (jet Complex.sin)‖ ≤
      r * Real.cosh r * D * (1/m)^(n+2) := by
  apply le_of_tendsto ((rev_limit hx hy hc (n+1)).sub_const _).norm
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨G,hg,hjet,hbound⟩ := approximation hN hx hy
  apply diff_bound hg (Mix.forward_zero x y N) (Mix.forward_one x y N) hjet hr hr' hm _ hmr
  · intro z hz
    exact le_trans (by simpa [hz] using (hbound z (hz.trans_lt hr')).2) hd
  · intro z hz
    exact hb.trans (by simpa [hz] using (hbound z (hz.trans_lt hr')).1)

end Krivine
