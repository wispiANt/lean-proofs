module

public import Harmonic.Affine
public import Harmonic.Shear
public import Harmonic.Stationary
public import Harmonic.Estimate

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

abbrev K := closedBall (0 : ℂ) 1

structure Extended (h g : ℂ → ℂ) : Prop where
  hh : AnalyticOnNhd ℂ h K
  hg : AnalyticOnNhd ℂ g K
  hd : ∀ z ∈ K, deriv h z ≠ 0
  hw : ∀ z ∈ K, ‖dil h g z‖ < 1

variable {h g : ℂ → ℂ} {L M : ℝ}

theorem Extended.good (e : Extended h g) : Good h g :=
  ⟨e.hh.mono ball_subset_closedBall, e.hg.mono ball_subset_closedBall,
    fun z hz => e.hd z (ball_subset_closedBall hz), fun z hz => e.hw z (ball_subset_closedBall hz)⟩

theorem Extended.wa (e : Extended h g) : AnalyticOnNhd ℂ (dil h g) K :=
  fun x hx => (e.hg x hx).deriv.div (e.hh x hx).deriv (e.hd x hx)

theorem Extended.speed_cont (e : Extended h g) : ContinuousOn (speed h g) K := by
  have a := e.wa
  exact ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).mul a.deriv.continuousOn.norm).div
    (continuousOn_const.sub (a.continuousOn.norm.pow 2)) (fun x hx =>
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (e.hw x hx)).ne')

theorem ord_eq {z : ℂ} (a : AnalyticAt ℂ h z) (b : AnalyticAt ℂ g z)
    (d : deriv h z ≠ 0) (w : ‖dil h g z‖ < 1) :
    ord h g z = orderField (logDeriv (deriv h)) (dil h g) z := by
  unfold ord orderField
  rw [harmonicPreSchwarzian_add_conj_eq (h := h) (g := g) (by rfl) a b d w,
    mul_conj (dil h g z), normSq_eq_norm_sq, ofReal_pow]
  rfl

theorem Extended.ord_cont (e : Extended h g) : ContinuousOn (ord h g) K := by
  refine ContinuousOn.congr (f := orderField (logDeriv (deriv h)) (dil h g)) ?_
    (fun z hz => ord_eq (e.hh z hz) (e.hg z hz) (e.hd z hz) (e.hw z hz))
  have hw := e.wa.continuousOn
  have hw' := e.wa.deriv.continuousOn
  have hB : ContinuousOn (logDeriv (deriv h)) K :=
    e.hh.deriv.deriv.continuousOn.div e.hh.deriv.continuousOn e.hd
  have hd (z : ℂ) (hz : z ∈ K) : 1 - dil h g z * conj (dil h g z) ≠ 0 := by
    rw [mul_comm (dil h g z)]
    exact cDen (mem_ball_zero_iff.mpr (e.hw z hz)) (mem_ball_zero_iff.mpr (e.hw z hz))
  unfold orderField
  have hc : ContinuousOn (fun z => conj (dil h g z)) K := continuous_conj.comp_continuousOn hw
  have H := hB.sub ((hc.mul hw').div (continuousOn_const.sub (hw.mul hc)) hd)
  exact (((continuousOn_const.sub (continuousOn_id.mul continuous_conj.continuousOn)).mul H).div_const
    _).sub continuous_conj.continuousOn

theorem Good.simple (m : Good h g) (s : ∀ z ∈ D, speed h g z ≤ M) (hm : 0 ≤ M) :
    ∀ z ∈ D, (1-‖z‖^2)*‖deriv (dil h g) z‖ ≤ M := by
  intro z hz
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (m.hw z hz)
  exact ((div_le_iff₀ hpos).mp (s z hz)).trans
    (by nlinarith [mul_nonneg hm (sq_nonneg ‖dil h g z‖)])

theorem Good.speed_nn (m : Good h g) {z : ℂ} (hz : z ∈ D) : 0 ≤ speed h g z := by
  have h1 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (m.hw z hz)
  have h2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  unfold speed
  positivity

theorem Extended.maximum (e : Extended h g) (b : bounded h g L) (hl : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ (∃ z ∈ K, speed h g z = M) ∧ (∀ z ∈ D, speed h g z ≤ M) ∧ 1323/12800*M^4 ≤ L := by
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,ball_subset_closedBall origin⟩ e.speed_cont
  have s : ∀ x ∈ D, speed h g x ≤ speed h g z := fun x hx => hm (ball_subset_closedBall hx)
  have hn := (e.good.speed_nn origin).trans (s 0 origin)
  refine ⟨_,hn,⟨z,hz,rfl⟩,s,?_⟩
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hh | hh
  · simpa [speed, hh] using hl
  obtain ⟨H,G,m,b',h0,hM,_,he,_⟩ := center e.good b (mem_ball_zero_iff.mpr hh)
  have hp : ‖deriv (dil H G) 0‖ = speed h g z := by simpa [speed, h0] using hM
  refine normalized_quartic m.hh m.hg m.hd m.hw h0 hp hn ?_ hl
    ((harmonicSchwarzianNorm_ball_le_iff hl).mpr b')
  intro x hx
  obtain ⟨y,hy,hs,_⟩ := he x hx
  exact hs.trans_le (s y hy)

theorem at_zero (m : Good h g) (h0 : dil h g 0 = 0) (b : bounded h g L) :
    ‖TauCeti.schwarzian h 0‖ ≤ L ∧ ord h g 0 = logDeriv (deriv h) 0 / 2 := by
  have a := m.hh 0 origin
  have c := m.hg 0 origin
  have d := m.hd 0 origin
  have w := m.hw 0 origin
  refine ⟨?_,?_⟩
  · have H := b 0 origin
    rw [harmonicSchwarzian_add_conj_eq (h := h) (g := g) (by rfl) a c d w] at H
    unfold dil at h0
    simp [h0] at H
    exact H
  rw [ord_eq a c d w]
  simp [orderField,h0]

theorem Extended.order (e : Extended h g) (b : bounded h g L) (hl : 0 ≤ L)
    (s : ∀ z ∈ D, speed h g z ≤ M) (x : ℂ) (hx : x ∈ D) :
    ‖ord h g x‖^2 ≤ 1+(L+M^2)/2 := by
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,ball_subset_closedBall origin⟩ e.ord_cont.norm
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (hm (ball_subset_closedBall hx)) 2) ?_
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hh | hh
  · simp only [ord, mul_conj z, normSq_eq_norm_sq, hh, one_pow, ofReal_one, sub_self,
      zero_mul, zero_div, zero_sub, norm_neg, norm_conj]
    nlinarith
  have hZ := mem_ball_zero_iff.mpr hh
  obtain ⟨H,G,m,b',h0,hM,ho,he,_⟩ := center e.good b hZ
  have ha : IsLocalMax (fun t => ‖orderField (logDeriv (deriv H)) (dil H G) t‖) 0 := by
    filter_upwards [isOpen_ball.mem_nhds origin] with t ht
    obtain ⟨y,hy,_,hy'⟩ := he t ht
    rw [← ord_eq (m.hh t ht) (m.hg t ht) (m.hd t ht) (m.hw t ht),
      ← ord_eq (m.hh 0 origin) (m.hg 0 origin) (m.hd 0 origin) (m.hw 0 origin), hy', ho]
    exact hm (ball_subset_closedBall hy)
  have hh0 := at_zero m h0 b'
  have hp : ‖deriv (dil H G) 0‖ ≤ M := by simpa [speed, h0] using hM.trans_le (s z hZ)
  change ‖ord h g z‖^2 ≤ _
  rw [← ho, hh0.2]
  linarith [order_at_max m h0 ha, hh0.1, pow_le_pow_left₀ (norm_nonneg _) hp 2]

theorem Extended.boundary (e : Extended h g) (b : bounded h g (1/1000))
    (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) (hz : z ∈ D) :
    (1-‖z‖^2)^2 * ‖shearS h g u z‖ ≤ 2 := by
  obtain ⟨M,hm,_,s,q⟩ := e.maximum b (by norm_num)
  obtain ⟨H,G,m,b',h0,_,ho,he,hsh⟩ := center e.good b hz
  obtain ⟨v,hv,hs⟩ := hsh u hu
  have s' : ∀ x ∈ D, speed H G x ≤ M := by
    intro x hx
    obtain ⟨y,hy,hxy,_⟩ := he x hx
    exact hxy.trans_le (s y hy)
  have hA := e.order b (by norm_num) s z hz
  have hh0 := at_zero m h0 b'
  rw [← ho, hh0.2] at hA
  rw [← hs]
  exact (normalized_shear m h0 (m.simple s' hm) hh0.1 hA hv le_rfl q).le.trans (by norm_num)

end Harmonic
