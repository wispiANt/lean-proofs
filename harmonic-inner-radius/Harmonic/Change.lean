module

public import Harmonic.Family
public import PaperLib.Analysis.HarmonicMapping.Schwarzian
public import TauCeti.Analysis.Complex.Conformal.Moebius

@[expose] public section

open Complex Metric Filter Set Topology TauCeti
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

abbrev D := ball (0 : ℂ) 1

structure Good (h g : ℂ → ℂ) : Prop where
  hh : AnalyticOnNhd ℂ h D
  hg : AnalyticOnNhd ℂ g D
  hd : ∀ z ∈ D, deriv h z ≠ 0
  hw : ∀ z ∈ D, ‖dil h g z‖ < 1

variable {h g : ℂ → ℂ} {a z : ℂ}

theorem Good.wa (m : Good h g) : AnalyticOnNhd ℂ (dil h g) D :=
  fun x hx => (m.hg x hx).deriv.div (m.hh x hx).deriv (m.hd x hx)

theorem Good.jac (m : Good h g) (hz : z ∈ D) : complexJacobian (mapping h g) z ≠ 0 := by
  unfold mapping
  rw [complexJacobian_add_conj (m.hh z hz).differentiableAt (m.hg z hz).differentiableAt]
  have e := m.hw z hz
  rw [dil, norm_div, div_lt_one (norm_pos_iff.mpr (m.hd z hz))] at e
  exact ne_of_gt (by nlinarith [norm_nonneg (deriv g z)])

theorem Good.shear (m : Good h g) {u : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ D) :
    deriv (fun x => h x + u*g x) z ≠ 0 := by
  rw [deriv_fun_add (m.hh z hz).differentiableAt ((m.hg z hz).differentiableAt.const_mul _),
    deriv_const_mul _ (m.hg z hz).differentiableAt]
  intro e
  have H := m.hw z hz
  rw [dil, norm_div, div_lt_one (norm_pos_iff.mpr (m.hd z hz)),
    eq_neg_of_add_eq_zero_left e, norm_neg, norm_mul, hu, one_mul] at H
  exact lt_irrefl _ H

def changeD (a z : ℂ) := (z-a)/(1-conj a*z)

theorem cDen (ha : a ∈ D) (hz : z ∈ D) : 1-conj a*z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_mem_ball hz ha

theorem cMap (ha : a ∈ D) : MapsTo (changeD a) D D :=
  mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)

theorem cAnalytic (ha : a ∈ D) : AnalyticOnNhd ℂ (changeD a) D :=
  (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp ha)).analyticOnNhd isOpen_ball

theorem cDeriv (ha : a ∈ D) (hz : z ∈ D) :
    deriv (changeD a) z = (1-conj a*a)/(1-conj a*z)^2 :=
  (hasDerivAt_unitDiscMoebiusFormula a z (cDen ha hz)).deriv

theorem cNonzero (ha : a ∈ D) (hz : z ∈ D) : deriv (changeD a) z ≠ 0 := by
  rw [cDeriv ha hz]
  exact div_ne_zero (cDen ha ha) (pow_ne_zero _ (cDen ha hz))

theorem cIsom (ha : a ∈ D) (hz : z ∈ D) :
    (1-‖z‖^2)*‖deriv (changeD a) z‖ = 1-‖changeD a z‖^2 := by
  rw [cDeriv ha hz, norm_div, norm_pow,
    norm_one_sub_conj_mul_self_of_norm_le_one (mem_ball_zero_iff.mp ha).le,
    changeD, norm_div, div_pow]
  have hn := norm_ne_zero_iff.mpr (cDen ha hz)
  field_simp
  linarith [norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a]

theorem cSchwarz (ha : a ∈ D) (hz : z ∈ D) : schwarzian (changeD a) z = 0 := by
  have H := schwarzian_moebius (a := 1) (b := -a) (c := -conj a) (d := 1)
    (f := fun x => x) (x := z) (by convert cDen ha ha using 2 <;> ring) analyticAt_id
    (by convert cDen ha hz using 2; ring)
  have hI := schwarzian_affine 1 0 z
  simp only [one_mul, add_zero] at hI
  rw [← hI, ← H]
  congr 1
  ext1 x
  unfold changeD
  ring

theorem cLog (ha : a ∈ D) (hz : z ∈ D) :
    logDeriv (deriv (changeD a)) z = 2*conj a/(1-conj a*z) := by
  have e : deriv (changeD a) =ᶠ[𝓝 z] fun x => (1-conj a*a)/(1-conj a*x)^2 :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun _ hx => cDeriv ha hx)
  have hd := (hasDerivAt_const z (1-conj a*a)).div
    ((((hasDerivAt_id' z).const_mul (conj a)).const_sub 1).pow 2)
    (pow_ne_zero 2 (cDen ha hz))
  rw [logDeriv_apply, e.deriv_eq, e.eq_of_nhds]
  simp only [Pi.pow_apply, Pi.div_def] at hd
  rw [hd.deriv]
  have h1 := cDen ha ha
  have h2 := cDen ha hz
  field_simp
  ring

def ord (h g : ℂ → ℂ) (z : ℂ) :=
  (1-z*conj z)*harmonicPreSchwarzian (mapping h g) z/2 - conj z

def bounded (h g : ℂ → ℂ) (L : ℝ) :=
  ∀ z ∈ D, (1-‖z‖^2)^2 * ‖harmonicSchwarzian (mapping h g) z‖ ≤ L

variable {φ : ℂ → ℂ}

structure Pre (φ : ℂ → ℂ) : Prop where
  an : AnalyticOnNhd ℂ φ D
  maps : MapsTo φ D D
  nd : ∀ z ∈ D, deriv φ z ≠ 0
  zero : ∀ z ∈ D, schwarzian φ z = 0
  wt : ∀ z ∈ D, (1-‖z‖^2)*‖deriv φ z‖ ≤ 1-‖φ z‖^2

theorem cPre (ha : a ∈ D) : Pre (changeD a) :=
  ⟨cAnalytic ha, cMap ha, fun _ => cNonzero ha, fun _ => cSchwarz ha, fun _ hz => (cIsom ha hz).le⟩

theorem Pre.dilate (p : Pre φ) (m : Good h g) (hz : z ∈ D) :
    dil (h ∘ φ) (g ∘ φ) z = dil h g (φ z) := by
  unfold dil
  rw [deriv_comp z (m.hg _ (p.maps hz)).differentiableAt (p.an _ hz).differentiableAt,
      deriv_comp z (m.hh _ (p.maps hz)).differentiableAt (p.an _ hz).differentiableAt]
  exact mul_div_mul_right _ _ (p.nd z hz)

theorem Pre.good (p : Pre φ) (m : Good h g) : Good (h ∘ φ) (g ∘ φ) := by
  refine ⟨m.hh.comp p.an p.maps, m.hg.comp p.an p.maps, ?_, ?_⟩
  · intro z hz
    rw [deriv_comp z (m.hh _ (p.maps hz)).differentiableAt (p.an _ hz).differentiableAt]
    exact mul_ne_zero (m.hd _ (p.maps hz)) (p.nd _ hz)
  · intro z hz
    rw [p.dilate m hz]
    exact m.hw _ (p.maps hz)

theorem Pre.bound (p : Pre φ) (m : Good h g) {L : ℝ} (b : bounded h g L) :
    bounded (h ∘ φ) (g ∘ φ) L := by
  intro z hz
  change _ * ‖harmonicSchwarzian (mapping h g ∘ φ) z‖ ≤ L
  rw [harmonicSchwarzian_comp_analyticAt (f := mapping h g)
    (harmonicOnNhd_add_conj_of_analyticOnNhd m.hh m.hg _ (p.maps hz))
    (m.jac (p.maps hz)) (p.an z hz) (p.nd z hz), p.zero z hz, add_zero, norm_mul, norm_pow]
  have hn := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have H := pow_le_pow_left₀ (mul_nonneg hn.le (norm_nonneg _)) (p.wt z hz) 2
  linarith [mul_le_mul_of_nonneg_right H (norm_nonneg (harmonicSchwarzian (mapping h g) (φ z))),
    b _ (p.maps hz)]

theorem cSpeed (m : Good h g) (ha : a ∈ D) (hz : z ∈ D) :
    speed (h ∘ changeD a) (g ∘ changeD a) z = speed h g (changeD a z) := by
  have e : dil (h ∘ changeD a) (g ∘ changeD a) =ᶠ[𝓝 z] dil h g ∘ changeD a :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun _ hx => (cPre ha).dilate m hx)
  unfold speed
  rw [e.deriv_eq, e.eq_of_nhds, deriv_comp z (m.wa _ (cMap ha hz)).differentiableAt
    (cAnalytic ha _ hz).differentiableAt, norm_mul, Function.comp_apply, ← cIsom ha hz]
  ring

theorem cOrder (m : Good h g) (ha : a ∈ D) (hz : z ∈ D) :
    ‖ord (h ∘ changeD a) (g ∘ changeD a) z‖ = ‖ord h g (changeD a z)‖ := by
  have e : ord (h ∘ changeD a) (g ∘ changeD a) z =
      (conj (1-conj a*z)/(1-conj a*z))*ord h g (changeD a z) := by
    unfold ord
    change (1-z*conj z)*harmonicPreSchwarzian (mapping h g ∘ changeD a) z/2 - conj z = _
    rw [harmonicPreSchwarzian_comp_analyticAt (f := mapping h g)
      (harmonicOnNhd_add_conj_of_analyticOnNhd m.hh m.hg _ (cMap ha hz))
      (m.jac (cMap ha hz)) (cAnalytic ha z hz) (cNonzero ha hz), cLog ha hz, cDeriv ha hz]
    have hn := cDen ha hz
    generalize harmonicPreSchwarzian (mapping h g) (changeD a z) = P
    have hd : conj (1-conj a*z) ≠ 0 := (map_ne_zero _).mpr hn
    simp only [changeD, map_div₀, map_sub, map_mul, map_one, conj_conj] at hd ⊢
    field_simp [hn, hd]
    rw [mul_comm] at hn hd
    field_simp
    ring
  rw [e, norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr (cDen ha hz)), one_mul]

end Harmonic
