module

public import Harmonic.Change
public import Harmonic.Estimate
public import Harmonic.Example

@[expose] public section

open Metric Complex Filter Topology
noncomputable section
namespace Harmonic

/-- The sharp radius in the limiting profile. -/
def critical : ℝ := Real.sqrt (1/3)

theorem critical_sq : critical^2 = 1/3 := Real.sq_sqrt (by norm_num)

theorem critical_pos : 0 < critical := by unfold critical; positivity

theorem critical_lt : critical < 1 := by nlinarith [critical_sq]

theorem critical_estimate {h g : ℂ → ℂ} {M L k : ℝ}
    (m : Good h g) (hw : dil h g 0 = 0) (hd : ‖deriv (dil h g) 0‖ = M)
    (hm : 0 < M) (hl : 0 ≤ L)
    (hs : harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ ENNReal.ofReal L)
    (hk : 0 < k) (hout : ∀ z : ℂ, ‖z‖ = critical → k*M ≤ ‖dil h g z‖) :
    2/3 * k^2 ≤ L / M^4 := by
  have hn : ‖(critical : ℂ)‖ = critical := by simp [abs_of_pos critical_pos]
  have hp := (hout _ hn).trans_lt (m.hw _ (by
    rw [mem_ball, dist_zero_right, hn]; exact critical_lt))
  have H := frontier_estimate m.hh m.hg m.hd m.hw hw hl hs critical_pos critical_lt
    (mul_pos hk hm) hp hout
  rw [hd, critical_sq] at H
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ H
  have ha : 0 < 1-(k*M)^2 := by nlinarith [mul_pos hk hm]
  have hb : (1-(k*M)^2)^2 ≤ 1 := by nlinarith [sq_nonneg (k*M)]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ k^2 * M^4 by positivity)]

/-- Only uniform approximation on a single circle is needed in the
normal-family step. No convergence of Schwarzian derivatives is assumed. -/
theorem sharp_of_circle_limit {h g : ℕ → ℂ → ℂ} {M L : ℕ → ℝ}
    (m : ∀ n, Good (h n) (g n)) (hw : ∀ n, dil (h n) (g n) 0 = 0)
    (hd : ∀ n, ‖deriv (dil (h n) (g n)) 0‖ = M n)
    (hm : ∀ n, 0 < M n) (hl : ∀ n, 0 ≤ L n)
    (hs : ∀ n, harmonicSchwarzianNorm (mapping (h n) (g n)) (ball 0 1) ≤ ENNReal.ofReal (L n))
    (hc : TendstoUniformlyOn (fun n z => dil (h n) (g n) z / (deriv (dil (h n) (g n)) 0)) id
      atTop (sphere 0 critical))
    {a : ℝ} (ha : a < 2/9) :
    ∀ᶠ n in atTop, a < L n / M n ^ 4 := by
  have ht : Tendsto (fun k : ℝ => 2/3 * k^2) (𝓝[<] critical) (𝓝 (2/9)) := by
    have hct : Continuous (fun k : ℝ => 2/3 * k^2) := by fun_prop
    have H := (hct.continuousAt (x := critical)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio critical))
    norm_num [critical_sq] at H ⊢
    exact H
  obtain ⟨k,hak,hk,hkr⟩ := ((ht.eventually (lt_mem_nhds ha)).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds critical_pos)).and
    self_mem_nhdsWithin)).exists
  change k < critical at hkr
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc _ (sub_pos.mpr hkr)] with n hn
  refine lt_of_lt_of_le hak (critical_estimate (m n) (hw n) (hd n) (hm n) (hl n) (hs n) hk ?_)
  intro z hz
  have hb := hn z (by rw [mem_sphere, dist_zero_right, hz])
  rw [dist_eq_norm, id] at hb
  have hle := norm_sub_norm_le z (dil (h n) (g n) z / (deriv (dil (h n) (g n)) 0))
  rw [hz, norm_div, hd n] at hle
  exact (le_div_iff₀ (hm n)).mp (by linarith)

/-- Geometric input for the upper bound. A fixed fractional loss c allows
shrinking before taking a maximum. Only sequences with L ≤ s⁴ matter. -/
def CircleCompactness : Prop :=
  ∀ (L s : ℕ → ℝ), Tendsto L atTop (𝓝[>] 0) →
    (∀ n, 0 < L n) → (∀ n, s n ∈ speeds (L n)) →
    (∀ n, 0 < s n) → (∀ n, L n ≤ s n ^ 4) →
    ∀ c : ℝ, 0 < c → c < 1 →
    ∃ (φ : ℕ → ℕ) (h g : ℕ → ℂ → ℂ) (M : ℕ → ℝ),
      StrictMono φ ∧ (∀ n, Good (h n) (g n)) ∧
      (∀ n, dil (h n) (g n) 0 = 0) ∧
      (∀ n, ‖deriv (dil (h n) (g n)) 0‖ = M n) ∧
      (∀ n, c * s (φ n) ≤ M n) ∧
      (∀ n, harmonicSchwarzianNorm (mapping (h n) (g n)) (ball 0 1) ≤
        ENNReal.ofReal (L (φ n))) ∧
      TendstoUniformlyOn (fun n z => dil (h n) (g n) z / (deriv (dil (h n) (g n)) 0)) id
        atTop (sphere 0 critical)

theorem eventual_speeds (H : CircleCompactness) {b : ℝ} (hb : 9/2 < b) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ s ∈ speeds L, s^4 ≤ b*L := by
  have hb' : 1 < b := by linarith
  have hc : Continuous (fun c : ℝ => 2/9*c^4*b) := by fun_prop
  have ht := (hc.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  obtain ⟨c,hc1,hc2,hc3⟩ := ((ht.eventually (lt_mem_nhds (show 1 < 2/9*1^4*b by linarith))).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))).and
    self_mem_nhdsWithin)).exists
  change 0 < c at hc2
  change 1 < 2/9*c^4*b at hc1
  by_contra h
  obtain ⟨L,htL,hL⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually self_mem_nhdsWithin)
  have hp (n : ℕ) : 0 < L n := (hL n).2
  have hex (n : ℕ) : ∃ s ∈ speeds (L n), b*L n < s^4 := by
    simpa only [not_forall, not_le, exists_prop] using (hL n).1
  choose s hs hs' using hex
  have hl (n : ℕ) : L n ≤ s n ^ 4 := by nlinarith [hp n, hs' n]
  have hpos (n : ℕ) : 0 < s n := by
    rcases hs n with ⟨f,g,m,_,z,hz,he⟩
    have hx : ‖z‖ < 1 := by simpa using hz
    have ha : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    have hw : 0 < 1-‖dil f g z‖^2 := by nlinarith [m.hw z hz, norm_nonneg (dil f g z)]
    have hn : 0 ≤ s n := by rw [← he]; unfold speed; positivity
    exact hn.lt_of_ne (by intro e; have := hl n; rw [← e] at this; nlinarith [hp n])
  obtain ⟨φ,f,g,M,_,m,hw,hd,hm,hn,hu⟩ := H L s htL hp hs hpos hl c hc2 hc3
  have hM (n : ℕ) := (mul_pos hc2 (hpos (φ n))).trans_le (hm n)
  have hb0 : 0 < b := by linarith
  have ha : 1/(c^4*b) < 2/9 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨n,hN⟩ := (sharp_of_circle_limit m hw hd hM
    (fun n => (hp (φ n)).le) hn hu ha).exists
  have h1 := (div_lt_div_iff₀ (by positivity : 0 < c^4*b) (pow_pos (hM n) 4)).mp hN
  have h2 := pow_le_pow_left₀ (mul_pos hc2 (hpos (φ n))).le (hm n) 4
  linarith [mul_lt_mul_of_pos_left (hs' (φ n)) (pow_pos hc2 4)]

theorem fourth_limit (H : CircleCompactness) :
    Tendsto (fun L => R L ^ 4 / L) (𝓝[>] 0) (𝓝 (9/2)) := by
  refine tendsto_order.mpr ⟨fun _ ha => sharp_lower ha, ?_⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  filter_upwards [eventual_speeds H ha, self_mem_nhdsWithin] with L hL hp
  change 0 < L at hp
  have ha0 : 0 < a := by linarith
  have hr := parameter_le_R hp.le
  have hn : 0 ≤ R L := (Real.sqrt_nonneg _).trans hr
  have hs : (speeds L).Nonempty := by
    have ht : 0 ≤ parameter L := Real.sqrt_nonneg _
    have h := quadratic_norm ht (parameter_lt L)
    rw [cost hp.le] at h
    exact ⟨_, id, quadratic _, quadratic_map ht (parameter_lt L), h, 0, by simp, rfl⟩
  let t := (a*L)^((↑(4:ℕ) : ℝ)⁻¹)
  have he : t^4 = a*L := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have ht : R L ≤ t := csSup_le hs fun x hx =>
    le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by unfold t; positivity)
      ((hL x hx).trans_eq he.symm)
  exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr ((pow_le_pow_left₀ hn ht 4).trans_eq he)) hab

theorem asymptotic_of_circleCompactness (H : CircleCompactness) :
    Tendsto (fun L : ℝ => R L / (9*L/2)^(1/4 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  have ht := ((fourth_limit H).div_const (9/2)).rpow_const
    (p := (1/4 : ℝ)) (Or.inr (by norm_num))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hp
  change 0 < L at hp
  have hr : 0 ≤ R L := (Real.sqrt_nonneg _).trans (parameter_le_R hp.le)
  rw [show R L ^ 4 / L / (9/2) = R L ^ 4 / (9*L/2) by ring,
    Real.div_rpow (by positivity) (by positivity)]
  congr 1
  simpa using Real.pow_rpow_inv_natCast hr (by decide : (4 : ℕ) ≠ 0)

end Harmonic
