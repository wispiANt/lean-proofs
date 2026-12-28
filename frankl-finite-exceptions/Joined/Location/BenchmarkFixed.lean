module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Location.BenchmarkFinite
public import Joined.Location.BenchmarkPrimitiveError

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

noncomputable def benchmarkIdealStddev (a : Parameters) (K : ℕ) : ℝ :=
  let x := (width a K : ℝ) / a.n
  Real.sqrt ((a.d : ℝ) * x * (1-a.p) * (1-x))

noncomputable def benchmarkNumerator (a : Parameters) (K : ℕ) : ℝ :=
  let x := (width a K : ℝ) / a.n
  a.locationA*(1-x) + a.locationB*x

/-- The ideal standard deviation is comparable to √K on the location
window, with a lower bound valid in both regimes. -/
theorem benchmark_ideal_variance {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let σ := benchmarkIdealStddev a (K i)
      K i / (8 : ℝ) ≤ σ^2 ∧ σ^2 ≤ K i + 3*a.lam := by
  have hP := (location_sampling_rate_tendsto hs).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [location_prefix_mean hs hCase hLoc,hLoc.1,hP] with i hloc hw hp
  let a := s.params i
  let m := width a (K i)
  let x := (m : ℝ) / a.n
  have hn₀ : 0 < a.n := (Nat.zero_le _).trans_lt hw.2
  have hn : (0 : ℝ) < a.n := by exact_mod_cast hn₀
  have hx : 0 ≤ x := by dsimp [x]; positivity
  change (m : ℝ) ≤ 3 * a.n / 4 ∧ (K i : ℝ) ≤ a.p*m ∧
    a.p*m-K i ≤ a.lam+a.lam+a.lam at hloc
  have hx' : x ≤ 3/4 := (div_le_iff₀ hn).2 (by linarith only [hloc.1])
  have hμ : a.p * m = (a.d : ℝ) * x := by dsimp [x, Parameters.p]; ring
  have hμ₀ : 0 ≤ (a.d : ℝ) * x := by positivity
  have hp₀ : 0 ≤ a.p := by unfold Parameters.p; positivity
  have hvar : (benchmarkIdealStddev a (K i))^2 = (a.d : ℝ)*x*(1-a.p)*(1-x) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hμ₀ (by linarith only [hp])) (by linarith only [hx']))
  change (K i : ℝ) / 8 ≤ (benchmarkIdealStddev a (K i))^2 ∧
    (benchmarkIdealStddev a (K i))^2 ≤ K i + 3*a.lam
  rw [hvar, ← hμ]
  constructor
  · calc
      _ ≤ a.p * m / 8 := div_le_div_of_nonneg_right hloc.2.1 (by norm_num)
      _ = (a.p * m * (1/2))*(1/4) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hp])
          (by rw [hμ]; exact hμ₀)) (by linarith only [hx']) (by norm_num)
          (by rw [hμ]; exact mul_nonneg hμ₀ (by linarith only [hp]))
  · calc
      a.p * m * (1-a.p)*(1-x) ≤ a.p * m := by
        rw [mul_assoc]
        apply mul_le_of_le_one_right (by rw [hμ]; positivity)
        exact (mul_le_mul_of_nonneg_right (show 1-a.p ≤ 1 by linarith)
          (by linarith only [hx'])).trans (by linarith only [hx])
      _ ≤ _ := by linarith only [hloc.2.2]

theorem benchmark_ideal_stddev_tendsto {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i => benchmarkIdealStddev (s.params i) (K i)) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have hK := ((tendsto_natCast_atTop_atTop.comp
    (location_rank_tendsto hs hCase hLoc)) : Tendsto (fun i => ((K i : ℕ) : ℝ)) atTop atTop)
  filter_upwards [benchmark_ideal_variance hs hCase hLoc, hK.eventually_ge_atTop (8 * |R|^2)] with i hi hKi
  have hσ : 0 ≤ benchmarkIdealStddev (s.params i) (K i) := Real.sqrt_nonneg _
  apply (le_abs_self R).trans
  apply (sq_le_sq₀ (abs_nonneg _) hσ).1
  change 8 * |R|^2 ≤ (K i : ℝ) at hKi
  linarith only [hi.1, hKi]

private theorem benchmark_ideal_objective_ratio {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i => benchmarkNumerator (s.params i) (K i) /
      (benchmarkIdealStddev (s.params i) (K i) * (s.params i).locationZ)) atTop (𝓝 1) := by
  have h := location_benchmark_objective hs hCase hLoc
  have hp := location_sampling_rate_tendsto hs
  have hC := ((tendsto_const_nhds.sub hp (f := fun _ : ℕ => (1 : ℝ))).sqrt.inv₀
    (by norm_num : Real.sqrt (1-0) ≠ 0))
  have H := h.mul hC
  simp only [sub_zero, Real.sqrt_one, inv_one, mul_one] at H
  apply H.congr'
  filter_upwards [hLoc.1,hp.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi hπ
  let a := s.params i
  let x := (width a (K i) : ℝ) / a.n
  have hN : (0 : ℝ) < a.n := by exact_mod_cast ((Nat.zero_le _).trans_lt hi.2)
  have hx : 0 ≤ 1-x := sub_nonneg.mpr ((div_lt_one hN).mpr (by exact_mod_cast hi.2)).le
  change (benchmarkNumerator a (K i) / Real.sqrt ((a.d : ℝ)*x*(1-x)) / a.locationZ) *
    (Real.sqrt (1-a.p))⁻¹ = benchmarkNumerator a (K i) / (benchmarkIdealStddev a (K i)*a.locationZ)
  have he : benchmarkIdealStddev a (K i) =
      Real.sqrt ((a.d : ℝ)*x*(1-x)) * Real.sqrt (1-a.p) := by
    rw [← Real.sqrt_mul (by dsimp [x]; positivity)]
    unfold benchmarkIdealStddev
    dsimp [x]
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv, mul_inv]
  ring


/-- A quantitative bound for Lemma 19.2 when the cutoff deficit is bounded.
The choice of logarithmic band is made explicitly and the discarded lower
ranks are paid only through the Gaussian integral. -/
theorem benchmark_bounded_deficit_finite (a : Parameters) (K : ℕ) (B : ℝ)
    (ha : a.Valid) (hK : K ≤ a.d) (hm : width a K < a.n)
    (hDef₀ : 0 ≤ benchmarkCountDeficit a K) (hDef : benchmarkCountDeficit a K ≤ B)
    (D : Family a.n) (hA : Admissible a D) (hD : DominatesBlocks a D) :
    let σ := benchmarkIdealStddev a K
    let b := (1/2-benchmarkCountDeficit a K)/σ
    let R := 2*Real.log σ
    B+1 ≤ σ → 24 ≤ Real.log σ → 100*R^3 ≤ σ →
    σ * Real.log σ ≤ (K : ℝ)+1 →
    -(benchmarkNumerator a K) - ((B+2)*b^2 + a.p/3 + 3/σ + 40*R^7/σ) ≤
      σ * (Real.sqrt (2*Real.pi) * (expectation (slice a.n a.d) (familyTest D)-1/2)) := by
  intro σ b R hσB hlog hsmall hband
  let m := width a K
  let x := (m : ℝ)/a.n
  let κ := (1-2*a.p)*(1-2*x)/(6*σ)
  let N := ⌊σ * Real.log σ⌋₊
  let l := b - (N : ℝ)/σ
  have hB : 0 ≤ B := hDef₀.trans hDef
  have hσ₁ : 1 ≤ σ := by linarith only [hB,hσB]
  have hσ : 0 < σ := zero_lt_one.trans_le hσ₁
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hlog]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := by
    nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr ((sq_le_sq₀ zero_le_one hR₀).2 hR))]
  have hRσ : R ≤ σ := by linarith only [hR₃, hsmall, hR₀]
  have hbBound : |b| ≤ (B+1)/σ := by
    dsimp [b]
    rw [abs_div,abs_of_pos hσ]
    apply div_le_div_of_nonneg_right _ hσ.le
    exact abs_le.mpr ⟨by linarith only [hDef], by linarith only [hDef₀,hB]⟩
  have hb₁ : |b| ≤ 1 := hbBound.trans ((div_le_one hσ).mpr hσB)
  have hNup : (N : ℝ) ≤ σ * Real.log σ := Nat.floor_le (mul_nonneg hσ.le (by linarith only [hlog]))
  have hNlo : σ * Real.log σ < (N : ℝ)+1 := Nat.lt_floor_add_one _
  have hNK : N ≤ K+1 := by exact_mod_cast hNup.trans hband
  have hNratio : (N : ℝ)/σ ≤ Real.log σ := (div_le_iff₀ hσ).2 (by linarith only [hNup])
  have hNratio' : Real.log σ - 1/σ < (N : ℝ)/σ := by
    rw [sub_lt_iff_lt_add, ← add_div]
    exact (lt_div_iff₀ hσ).2 (by linarith only [hNlo])
  have hl₁ : -R ≤ l := by dsimp [l, R]; linarith only [(abs_le.mp hb₁).1,hNratio,hlog]
  have hl₂ : l ≤ -(Real.log σ)/2 := by
    have hinv : 1/σ ≤ 1 := (div_le_one hσ).2 hσ₁
    dsimp [l]
    linarith only [(abs_le.mp hb₁).2, hNratio', hinv, hlog]
  have hl : |l| ≤ R := abs_le.mpr ⟨hl₁, by dsimp [R]; linarith only [hl₂,hlog]⟩
  have hd₀ : 0 < a.d := by
    by_contra! hd
    have he : a.d = 0 := by omega
    have hz : σ = 0 := by dsimp [σ,benchmarkIdealStddev]; rw [he]; simp
    exact hσ.ne' hz
  have hd : a.d < a.n := by have := ha.2.1; have := ha.2.2; omega
  have ht : 0 < a.t := ha.2.1
  have hm₀ : 0 < m := ht.trans_le (Nat.le_add_right ..)
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (hm₀.trans hm)
  have hx : x ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast hm₀) hn,
    (div_lt_one hn).2 (by exact_mod_cast hm)⟩
  have hp : a.p ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast hd₀) hn,
    (div_lt_one hn).2 (by exact_mod_cast hd)⟩
  have hV : σ^2 = (a.d : ℝ)*x*(1-a.p)*(1-x) := Real.sq_sqrt (by
    have hp' := sub_pos.mpr hp.2
    have hx' := sub_pos.mpr hx.2
    positivity)
  have hdef : benchmarkCountDeficit a K = (a.d : ℝ)*x-K := by
    dsimp [benchmarkCountDeficit, Parameters.p, x, m]; ring
  have hbEq : b = ((K : ℝ)+1/2-(a.d : ℝ)*x)/σ := by
    dsimp [b]
    rw [hdef]
    ring
  have hF := benchmark_location_finite a K N σ R ha hK hm hNK hσ hR hsmall D hA hD
  change σ^2 = (a.d : ℝ)*x*(1-a.p)*(1-x) →
    |((K : ℝ)+1/2-(a.d : ℝ)*x)/σ| ≤ R →
    |((K : ℝ)+1/2-(a.d : ℝ)*x)/σ - (N : ℝ)/σ| ≤ R → _ at hF
  rw [← hbEq] at hF
  have hFin := hF hV (hb₁.trans hR) hl
  change _root_.Location.benchmarkPrimitive κ b - _root_.Location.benchmarkPrimitive κ l -
    (N : ℝ)*(40*R^6/σ^3) ≤ _ at hFin
  have hκ : σ*|κ| ≤ 1 := by
    have hp' : |1-2*a.p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hx' : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hκAbs : |κ| = (|1-2*a.p| * |1-2*x|) / (6*σ) := by
      change |((1-2*a.p)*(1-2*x))/(6*σ)| = _
      rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 6*σ)]
    have hh : |1-2*a.p| * |1-2*x| ≤ 1 := by
      simpa using mul_le_mul hp' hx' (abs_nonneg _) zero_le_one
    rw [hκAbs, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 6*σ)]
    linarith only [mul_le_mul_of_nonneg_left hh hσ.le,hσ]
  have hTail := _root_.Location.benchmark_log_band_tail σ κ l hσ₁ hlog (neg_le_neg hRσ |>.trans hl₁) hl₂ hκ
  have hTail' := (mul_le_mul_of_nonneg_left (le_abs_self (_root_.Location.benchmarkPrimitive κ l)) hσ.le).trans hTail
  have hsumBound : σ * ((N : ℝ) * (40*R^6/σ^3)) ≤ 40*R^7/σ := by
    have hNR : (N : ℝ) ≤ σ*R := hNup.trans (mul_le_mul_of_nonneg_left
      (show Real.log σ ≤ R by dsimp [R]; linarith only [hlog]) hσ.le)
    calc
      _ ≤ σ*((σ*R)*(40*R^6/σ^3)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hNR (by positivity)) hσ.le
      _ = _ := by field_simp
  have hMid := (abs_le.mp (_root_.Location.benchmark_primitive_midpoint_error σ a.p x b hσ
    ⟨hp.1.le,hp.2.le⟩ ⟨hx.1.le,hx.2.le⟩)).1
  change -(σ*(|b|^3/2)+b^2/4+a.p/3) ≤
    σ*(_root_.Location.benchmarkPrimitive κ b - Real.sqrt (2*Real.pi)/2) -
      (σ*b+(1-2*x)/6) at hMid
  have hbMul : σ*|b| ≤ B+1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hσ).1 hbBound
  have hbErr : σ*(|b|^3/2)+b^2/4 ≤ (B+2)*b^2 := by
    have he : σ*(|b|^3/2) = (σ*|b|)*(b^2/2) := by
      rw [← sq_abs b]
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hbMul
      (show 0 ≤ b^2/2 by positivity), mul_nonneg hB (sq_nonneg b),sq_nonneg b]
  have hnum : σ*b+(1-2*x)/6 = -benchmarkNumerator a K := by
    have he : σ*b = 1/2-benchmarkCountDeficit a K := by
      dsimp [b]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hσ.ne'
    rw [he,benchmark_count_deficit_identity ha]
    dsimp [benchmarkNumerator,Parameters.locationA,Parameters.locationB,x,m]
    ring
  rw [hnum] at hMid
  have hF' := mul_le_mul_of_nonneg_left hFin hσ.le
  linarith only [hF',hMid,hTail',hsumBound,hbErr]


/-- Lemma 19.2 for the case of a finite limiting λ. The skew and midpoint
corrections both enter the count deficit at this scale. -/
theorem benchmark_case_finite (s : Sequence) (hs : s.Base) (L : ℝ)
    (hCase : CaseS s L) (hL : Real.log 2 ≤ L) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      -(1+e) * (s.params i).locationZ ≤ Real.sqrt (2*Real.pi) *
        (expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i)) - 1/2) := by
  let a := s.params
  let σ i := benchmarkIdealStddev (a i) (K i)
  let Δ i := benchmarkCountDeficit (a i) (K i)
  let b i := (1/2 - Δ i) / σ i
  let R i := 2*Real.log (σ i)
  let B := 3*(L+1)
  let err i := (B+2)*(b i)^2+(a i).p/3+3/σ i+40*(R i)^7/σ i
  have Hcase : LocationCase s := Or.inl ⟨L,hCase,hL⟩
  have hσ := benchmark_ideal_stddev_tendsto hs Hcase hLoc
  have hlog := Real.tendsto_log_atTop.comp hσ
  have hlog8 : Tendsto (fun i => Real.log (σ i)^7/σ i) atTop (𝓝 0) := by
    have h₀ := isLittleO_log_rpow_rpow_atTop (s := 1) (7 : ℝ) zero_lt_one
    have h := h₀.tendsto_div_nhds_zero.comp hσ
    simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one] using h
  have hR7 : Tendsto (fun i => (R i)^7/σ i) atTop (𝓝 0) := by
    have h := hlog8.const_mul (2^7)
    simpa only [R,mul_pow,mul_div_assoc,mul_zero] using h
  have hDef : ∀ᶠ i in atTop, 0 ≤ Δ i ∧ Δ i ≤ B := by
    filter_upwards [location_prefix_mean hs Hcase hLoc,
      hCase.2.eventually (gt_mem_nhds (show L < L+1 by linarith))] with i hi hL'
    let m := width (a i) (K i)
    change (m : ℝ) ≤ 3 * (a i).n / 4 ∧ (K i : ℝ) ≤ (a i).p*m ∧
      (a i).p*m-K i ≤ (a i).lam+(a i).lam+(a i).lam at hi
    change 0 ≤ (a i).p * m - K i ∧ (a i).p * m - K i ≤ 3*(L+1)
    constructor
    · linarith only [hi.2.1]
    · linarith only [hi.2.2,hL']
  have hInv : Tendsto (fun i => 1 / (σ i)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using hσ.inv_tendsto_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    have hBd := hInv.const_mul (B+1)
    rw [mul_zero] at hBd
    refine (tendsto_zero_iff_abs_tendsto_zero b).2 ?_
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hBd
    filter_upwards [hDef,hσ.eventually_gt_atTop 0] with i hΔ hs'
    change |b i| ≤ (B+1) * (1/σ i)
    rw [show b i = (1/2-Δ i)/σ i from rfl, abs_div, abs_of_pos hs', ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ hs'.le
    exact abs_le.mpr ⟨by linarith only [hΔ.2], by linarith only [hΔ.1,hΔ.2]⟩
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := (((hb.pow 2).const_mul (B+2)).add ((location_sampling_rate_tendsto hs).div_const 3)).add
      (hInv.const_mul 3) |>.add (hR7.const_mul 40)
    simpa only [err, Pi.add_def, ← mul_div_assoc, mul_one, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, zero_div, add_zero] using h
  have hRsmall : ∀ᶠ i in atTop, 100*(R i)^3 ≤ σ i := by
    have ht := hR7.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))
    filter_upwards [hlog.eventually_ge_atTop 1,hσ.eventually_gt_atTop 0,ht] with i hl hs' h
    change 1 ≤ Real.log (σ i) at hl
    have hR' : 1 ≤ R i := by dsimp [R]; linarith only [hl]
    have hpow : (R i)^3 ≤ (R i)^7 := pow_le_pow_right₀ hR' (by decide)
    change (R i)^7/σ i < 1/100 at h
    have hh := (div_lt_iff₀ hs').1 h
    linarith only [hh,hpow]
  have hband : ∀ᶠ i in atTop, σ i * Real.log (σ i) ≤ (K i : ℝ)+1 := by
    filter_upwards [hlog.eventually_ge_atTop 1,hσ.eventually_ge_atTop (64*B+1),
      hR7.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      benchmark_ideal_variance hs Hcase hLoc, hCase.2.eventually (gt_mem_nhds (show L<L+1 by linarith))]
      with i hlogi hs' hrat hvar hlam
    have hB : 0 ≤ B := by dsimp [B]; linarith [hCase.1]
    have hs1 : 1 ≤ σ i := by linarith only [hs',hB]
    have hs0 : 0 < σ i := zero_lt_one.trans_le hs1
    change 1 ≤ Real.log (σ i) at hlogi
    have hR1 : 1 ≤ R i := by dsimp [R]; linarith only [hlogi]
    have hlog_le : Real.log (σ i) ≤ (R i)^7 :=
      (show Real.log (σ i) ≤ R i by dsimp [R]; linarith only [hlogi]).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hR1 (by decide : (1:ℕ)≤7))
    have hlog_le' : Real.log (σ i) ≤ σ i / 4 := by
      have hh := (div_lt_iff₀ hs0).mp hrat
      linarith only [hh,hlog_le]
    have hBσ : 4*B ≤ (σ i)^2 := by
      nlinarith only [hs',hB, mul_le_mul_of_nonneg_right hs1 hs0.le]
    have hUpper : (σ i)^2 ≤ (K i : ℝ)+B := by
      have hvar' := hvar.2
      change (σ i)^2 ≤ (K i : ℝ)+3*(a i).lam at hvar'
      dsimp [B]
      linarith only [hvar',hlam]
    nlinarith only [mul_le_mul_of_nonneg_left hlog_le' hs0.le,hUpper,hBσ]
  have hlower : ∀ᶠ i in atTop, -(benchmarkNumerator (a i) (K i)) - err i ≤
      σ i * (Real.sqrt (2*Real.pi) *
        (expectation (slice (a i).n (a i).d) (familyTest (s.family i)) - 1/2)) := by
    filter_upwards [hLoc.1,hDef,hRsmall,hband,hlog.eventually_ge_atTop 24,
      hσ.eventually_ge_atTop (B+1)] with i hp hΔ hR hbandi hlogi hσi
    exact benchmark_bounded_deficit_finite (a i) (K i) B (hs.1 i).1 hp.1 hp.2
      hΔ.1 hΔ.2 (s.family i) (hs.1 i).2.2.2.2.2.1 (hs.1 i).2.2.2.2.2.2
      hσi hlogi hR hbandi
  let c := (Real.log 2 - 2/3)/8
  have hlog2 : (2/3 : ℝ) < Real.log 2 := by
    simpa only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num]
      using Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
  have hc : 0 < c := by dsimp [c]; linarith only [hlog2]
  have hA : ∀ᶠ i in atTop, 4*c ≤ (a i).locationA := by
    have he : 4*c+2/3 < L := by dsimp [c]; linarith only [hlog2,hL]
    filter_upwards [hCase.2.eventually (lt_mem_nhds he)] with i hi
    change 4*c ≤ (a i).lam - 2/3
    linarith only [hi]
  have hnum : ∀ᶠ i in atTop, c ≤ benchmarkNumerator (a i) (K i) := by
    filter_upwards [hA,location_prefix_mean hs Hcase hLoc,hLoc.1,
      location_parameters_positive hs Hcase] with i hi hw hp hAB
    let x := (width (a i) (K i) : ℝ)/(a i).n
    have hn : (0 : ℝ) < (a i).n := by exact_mod_cast (show 0 < (a i).n from (Nat.zero_le _).trans_lt hp.2)
    have hw₁ : (width (a i) (K i) : ℝ) ≤ 3 * (a i).n / 4 := hw.1
    have hx : x ≤ 3/4 := (div_le_iff₀ hn).2 (by linarith only [hw₁])
    have hx₀ : 0 ≤ x := by dsimp [x]; positivity
    have hB' := hAB.1.trans_le hAB.2
    change c ≤ (a i).locationA*(1-x)+(a i).locationB*x
    nlinarith only [mul_nonneg hc.le (show 0 ≤ 3-4*x by linarith only [hx]),
      mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1-x by linarith only [hx]),
      mul_nonneg hB'.le hx₀]
  intro e he
  let δ := min 1 (e/2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hRatio := (benchmark_ideal_objective_ratio hs Hcase hLoc).eventually
    (gt_mem_nhds (show (1:ℝ)<1+δ by linarith only [hδ]))
  filter_upwards [hlower,hnum,hA,location_parameters_positive hs Hcase,hLoc.1,
    (location_rank_tendsto hs Hcase hLoc).eventually_ge_atTop 1,
    hσ.eventually_gt_atTop 0, hRatio,herr.eventually (gt_mem_nhds (show 0 < δ*c/2 by positivity))]
      with i hi hni hAi hAB hp hk hσi hri hei
  have hd : (0 : ℝ) < (a i).d := by exact_mod_cast ((show 0 < K i from hk).trans_le hp.1)
  have hz : 0 < (a i).locationZ := by
    unfold Parameters.locationZ
    have hB' := hAB.1.trans_le hAB.2
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (mul_pos hAB.1 hB') hd))
  have hden : 0 < σ i * (a i).locationZ := mul_pos hσi hz
  have hR := (div_lt_iff₀ hden).mp hri
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ e/2 := min_le_right _ _
  have hscale : c/2 ≤ σ i * (a i).locationZ := by
    nlinarith only [hR,hni,mul_le_mul_of_nonneg_right hδ₁ hden.le]
  apply (le_of_mul_le_mul_left ?_ hσi)
  nlinarith only [hi,hR,hei,mul_le_mul_of_nonneg_left hscale hδ.le,
    mul_le_mul_of_nonneg_right hδ₂ hden.le]

theorem location_benchmark (s : Sequence) (hs : s.Base) (hCase : LocationCase s)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      -(1+e) * (s.params i).locationZ ≤ Real.sqrt (2*Real.pi) *
        (expectation (slice (s.params i).n (s.params i).d)
          (familyTest (s.family i)) - 1/2) := by
  rcases hCase with ⟨L,hS,hL⟩ | hΔ
  · exact benchmark_case_finite s hs L hS hL K hLoc
  · exact benchmark_case_delta s hs hΔ K hLoc

end Window.Location
