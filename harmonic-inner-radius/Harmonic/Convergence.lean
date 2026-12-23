module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Harmonic.Expansion

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

variable {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem joint (hc : TendstoLocallyUniformlyOn F f atTop Ω)
    (hf : ContinuousOn f Ω) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
  ((hf.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp tendsto_snd).congr_uniformity
    (isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hc z hz)

theorem of_joint (hf : ContinuousOn f Ω)
    (h : ∀ z ∈ Ω, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f atTop Ω := by
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa [Function.comp_def] using
    (((hf.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp tendsto_snd).dist (h z hz))

theorem subseq (hc : TendstoLocallyUniformlyOn F f atTop Ω)
    {φ : ℕ → ℕ} (hp : StrictMono φ) :
    TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop Ω := by
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  exact (isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hc z hz).comp
    (hp.tendsto_atTop.prodMap tendsto_id)

theorem correction_limit {α : Type} {l : Filter α} {t u p q v : α → ℂ} {U P Q V : ℂ}
    (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 U)) (hp : Tendsto p l (𝓝 P))
    (hq : Tendsto q l (𝓝 Q)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun x => correction (t x) (u x) (p x) (q x) (v x)) l
      (𝓝 (conj U*(V*P-Q))) := by
  have hc : Tendsto (fun x => conj (u x)) l (𝓝 (conj U)) := continuous_conj.continuousAt.tendsto.comp hu
  have hd := tendsto_const_nhds (x := (1:ℂ)) (f := l) |>.sub ((ht.mul hu).mul hc)
  have he : (1:ℂ)-0*U*conj U ≠ 0 := by simp
  have H := ((hc.div hd he).mul ((hv.mul hp).sub hq)).sub
    ((ht.const_mul (3/2)).mul (((hp.mul hc).div hd he).pow 2))
  simpa only [correction, zero_mul, mul_zero, sub_zero, div_one, Pi.div_def] using H

variable {h g : ℕ → ℂ → ℂ} {L M : ℕ → ℝ} {U V : ℂ → ℂ}

theorem scaled_limit (m : ∀ n, Normal (h n) (g n) (L n) (M n))
    (ht : Tendsto (fun n => (M n:ℂ)^2) atTop (𝓝 0))
    (he : Tendsto (fun n => L n / M n^2) atTop (𝓝 0))
    (hu : AnalyticOnNhd ℂ U Ω) (hv : AnalyticOnNhd ℂ V Ω)
    (cu : TendstoLocallyUniformlyOn (fun n => rescale (dil (h n) (g n))) U atTop Ω)
    (cv : TendstoLocallyUniformlyOn (fun n => B (h n)) V atTop Ω) :
    TendstoLocallyUniformlyOn (fun n => scaled (h n) (M n))
      (fun z => conj (U z)*(V z*deriv U z - deriv (deriv U) z)) atTop Ω := by
  have cu' := cu.deriv (Eventually.of_forall fun n =>
    ((m n).ua.mono subD).differentiableOn) isOpen_ball
  have cu'' := cu'.deriv (Eventually.of_forall fun n =>
    ((m n).ua.deriv.mono subD).differentiableOn) isOpen_ball
  apply of_joint ((continuous_conj.comp_continuousOn hu.continuousOn).mul
    ((hv.continuousOn.mul hu.deriv.continuousOn).sub hu.deriv.deriv.continuousOn))
  intro z hz
  have H := correction_limit (ht.comp tendsto_fst) (joint cu hu.continuousOn hz)
    (joint cu' hu.deriv.continuousOn hz) (joint cu'' hu.deriv.deriv.continuousOn hz)
    (joint cv hv.continuousOn hz)
  have hx : ∀ᶠ p : ℕ × ℂ in (atTop ×ˢ 𝓝 z), p.2 ∈ Ω :=
    tendsto_snd.eventually (isOpen_ball.eventually_mem hz)
  have E : Tendsto (fun p : ℕ × ℂ =>
      harmonicSchwarzian (mapping (h p.1) (g p.1)) p.2 / (M p.1:ℂ)^2)
      (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he' : Tendsto (fun n => 4*(L n/M n^2)) atTop (𝓝 0) := by
      simpa using he.const_mul 4
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hx.mono fun p hp => (m p.1).error hp) (he'.comp tendsto_fst)
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  rw [← sub_zero (conj (U z)*_)]
  exact (H.sub E).congr' (hx.mono fun p hp => ((m p.1).expansion (subD hp)).symm)

theorem identity_limit (m : ∀ n, Normal (h n) (g n) (L n) (M n))
    (ht : Tendsto (fun n => (M n:ℂ)^2) atTop (𝓝 0))
    (he : Tendsto (fun n => L n / M n^2) atTop (𝓝 0))
    (hu : AnalyticOnNhd ℂ U Ω) (hv : AnalyticOnNhd ℂ V Ω)
    (cu : TendstoLocallyUniformlyOn (fun n => rescale (dil (h n) (g n))) U atTop Ω)
    (cv : TendstoLocallyUniformlyOn (fun n => B (h n)) V atTop Ω) :
    EqOn U id Ω := by
  have H := scaled_limit m ht he hu hv cu cv
  have hd := H.differentiableOn (Eventually.of_forall fun n =>
    ((m n).scaled_analytic.mono subD).differentiableOn) isOpen_ball
  have cu' := cu.deriv (Eventually.of_forall fun n =>
    ((m n).ua.mono subD).differentiableOn) isOpen_ball
  have cu'' := cu'.deriv (Eventually.of_forall fun n =>
    ((m n).ua.deriv.mono subD).differentiableOn) isOpen_ball
  have cv' := cv.deriv (Eventually.of_forall fun n =>
    ((m n).ba.mono subD).differentiableOn) isOpen_ball
  refine rigid hu hv ?_ ?_ ?_ ?_ hd
  · exact tendsto_nhds_unique (cu.tendsto_at oz)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (m n).jet.1.symm))
  · exact tendsto_nhds_unique (cu'.tendsto_at oz)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (m n).jet.2.1.symm))
  · exact tendsto_nhds_unique (cu''.tendsto_at oz)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (m n).jet.2.2.symm))
  intro z hz
  have ht' := (H.tendsto_at hz).mul ht
  rw [mul_zero] at ht'
  have H' := ((cv'.tendsto_at hz).sub (((cv.tendsto_at hz).pow 2).div_const 2)).neg
  have heq := tendsto_nhds_unique H' (ht'.congr' (Eventually.of_forall fun n =>
    div_mul_cancel₀ _ (pow_ne_zero 2 (ofReal_ne_zero.mpr (m n).pos.ne'))))
  exact sub_eq_zero.mp (neg_eq_zero.mp heq)

end Harmonic
