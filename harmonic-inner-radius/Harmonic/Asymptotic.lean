module

public import Harmonic.Convergence

@[expose] public section
open Complex Metric Filter Set Topology
noncomputable section
namespace Harmonic

variable {h g : ℕ → ℂ → ℂ} {L M : ℕ → ℝ}

theorem normal_small (m : ∀ n, Normal (h n) (g n) (L n) (M n))
    (ht : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun n => M n^2) atTop (𝓝 0) := by
  have H : Tendsto (fun n => Real.sqrt (12800/1323 * L n)) atTop (𝓝 0) :=
    by simpa using (ht.const_mul (12800/1323)).sqrt
  refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) H
  apply Real.le_sqrt_of_sq_le
  linarith [(m n).q]

theorem normal_error (m : ∀ n, Normal (h n) (g n) (L n) (M n))
    (ht : Tendsto L atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hL : ∀ n, c^4*L n ≤ M n^4) :
    Tendsto (fun n => L n/M n^2) atTop (𝓝 0) := by
  have H : Tendsto (fun n => M n^2/c^4) atTop (𝓝 0) :=
    by simpa using (normal_small m ht).div_const (c^4)
  refine squeeze_zero (fun n => div_nonneg (le_trans (by positivity) (m n).q) (sq_nonneg _))
    (fun n => ?_) H
  rw [div_le_div_iff₀ (pow_pos (m n).pos 2) (by positivity)]
  linarith [hL n]

theorem normal_family (m : ∀ n, Normal (h n) (g n) (L n) (M n))
    (ht : Tendsto L atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hL : ∀ n, c^4*L n ≤ M n^4) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun n => rescale (dil (h (φ n)) (g (φ n)))) id
        atTop (sphere 0 critical) := by
  obtain ⟨σ,U,hσ,hu,cu⟩ := TauCeti.montel (F := fun n => rescale (dil (h n) (g n)))
    (Ω := Ω) isOpen_ball (fun n => ((m n).ua.mono subD).differentiableOn)
    (by rw [TauCeti.isLocallyBoundedOn_def]; exact fun _ hs _ => ⟨2,fun n _ hz => (m n).ub (hs hz)⟩)
  obtain ⟨τ,V,hτ,hv,cv⟩ := TauCeti.montel (F := fun n => B (h (σ n)))
    (Ω := Ω) isOpen_ball (fun n => ((m (σ n)).ba.mono subD).differentiableOn)
    (by rw [TauCeti.isLocallyBoundedOn_def]; exact fun _ hs _ => ⟨20,fun n _ hz => (m (σ n)).bb (hs hz)⟩)
  let φ := σ ∘ τ
  have hφ : StrictMono φ := hσ.comp hτ
  have hsmall : Tendsto (fun n => (M n:ℂ)^2) atTop (𝓝 0) := by
    simpa using (normal_small m ht).ofReal
  have e := identity_limit (fun n => m (φ n)) (hsmall.comp hφ.tendsto_atTop)
    ((normal_error m ht hc hL).comp hφ.tendsto_atTop)
    (hu.analyticOnNhd isOpen_ball) (hv.analyticOnNhd isOpen_ball) (subseq cu hτ) cv
  have hi : sphere (0:ℂ) critical ⊆ Ω := by
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    rw [mem_ball_zero_iff,hz]
    nlinarith [critical_sq]
  exact ⟨φ,hφ,(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere _ _)).mp (((subseq cu hτ).congr_right e).mono hi)⟩

theorem circle_compactness : CircleCompactness := by
  intro L s ht hp hs hpos hL c hc hc'
  choose h g M m hm using
    fun n => normalize (hs n) (hpos n) (hp n).le (hL n) hc hc'
  have hb (n : ℕ) : c^4*L n ≤ M n^4 := by
    have H := pow_le_pow_left₀ (mul_pos hc (hpos n)).le (hm n) 4
    rw [mul_pow] at H
    exact (mul_le_mul_of_nonneg_left (hL n) (pow_nonneg hc.le 4)).trans H
  obtain ⟨φ,hφ,hu⟩ := normal_family m (tendsto_nhdsWithin_iff.mp ht).1 hc hb
  exact ⟨φ,h ∘ φ,g ∘ φ,M ∘ φ,hφ,fun n => (m (φ n)).good,
    fun n => (m (φ n)).w0,fun n => (m (φ n)).d,fun n => hm (φ n),
    fun n => (harmonicSchwarzianNorm_ball_le_iff (hp (φ n)).le).mpr (m (φ n)).b,hu⟩

end Harmonic
