module

public import Harmonic.Change

@[expose] public section
open Complex Metric Filter Set Topology TauCeti
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

variable {h g : ℂ → ℂ} {a z : ℂ}
def left (a : ℂ) (h g : ℂ → ℂ) (x : ℂ) := h x - conj a * g x
def right (a : ℂ) (h g : ℂ → ℂ) (x : ℂ) := g x - a * h x

theorem aff_map (a : ℂ) (h g : ℂ → ℂ) :
    mapping (left a h g) (right a h g) =
      fun x => mapping h g x + (-conj a)*conj (mapping h g x) := by
  ext1 x
  simp [mapping, left, right]
  ring

theorem aff_bound (ha : a ∈ D) {L : ℝ} (b : bounded h g L) :
    bounded (left a h g) (right a h g) L := by
  intro z hz
  rw [aff_map, harmonicSchwarzian_add_const_mul_conj
    (by simpa using (mem_ball_zero_iff.mp ha).ne : ‖-conj a‖ ≠ 1)]
  exact b z hz

theorem aff_ord (ha : a ∈ D) (h g : ℂ → ℂ) (z : ℂ) :
    ord (left a h g) (right a h g) z = ord h g z := by
  unfold ord
  rw [aff_map, harmonicPreSchwarzian_add_const_mul_conj
    (by simpa using (mem_ball_zero_iff.mp ha).ne : ‖-conj a‖ ≠ 1)]

theorem aff_left (m : Good h g) (a : ℂ) (hz : z ∈ D) :
    deriv (left a h g) z = (1-conj a*dil h g z)*deriv h z := by
  unfold left dil
  rw [deriv_fun_sub (m.hh _ hz).differentiableAt ((m.hg _ hz).differentiableAt.const_mul _),
    deriv_const_mul _ (m.hg _ hz).differentiableAt]
  have := m.hd z hz
  field_simp

theorem aff_dil (m : Good h g) (a : ℂ) (hz : z ∈ D) :
    dil (left a h g) (right a h g) z = changeD a (dil h g z) := by
  have he : deriv (right a h g) z = (dil h g z-a)*deriv h z := by
    unfold right dil
    rw [deriv_fun_sub (m.hg _ hz).differentiableAt ((m.hh _ hz).differentiableAt.const_mul _),
      deriv_const_mul _ (m.hh _ hz).differentiableAt]
    have := m.hd z hz
    field_simp
  rw [dil, he, aff_left m a hz, mul_div_mul_right _ _ (m.hd z hz)]
  rfl

theorem aff_good (m : Good h g) (ha : a ∈ D) : Good (left a h g) (right a h g) := by
  refine ⟨m.hh.sub (analyticOnNhd_const.mul m.hg), m.hg.sub (analyticOnNhd_const.mul m.hh),
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [aff_left m a hz]
    exact mul_ne_zero (cDen ha (mem_ball_zero_iff.mpr (m.hw z hz))) (m.hd z hz)
  rw [aff_dil m a hz]
  exact mem_ball_zero_iff.mp (cMap ha (mem_ball_zero_iff.mpr (m.hw z hz)))

theorem aff_speed (m : Good h g) (ha : a ∈ D) (hz : z ∈ D) :
    speed (left a h g) (right a h g) z = speed h g z := by
  have e : dil (left a h g) (right a h g) =ᶠ[𝓝 z] changeD a ∘ dil h g :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun _ hx => aff_dil m a hx)
  have hw : dil h g z ∈ D := mem_ball_zero_iff.mpr (m.hw z hz)
  unfold speed
  rw [e.deriv_eq, e.eq_of_nhds, deriv_comp z (cAnalytic ha _ hw).differentiableAt
    (m.wa _ hz).differentiableAt, norm_mul, Function.comp_apply, ← cIsom ha hw]
  rw [mul_comm ‖deriv (changeD a) _‖, ← mul_assoc,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (cNonzero ha hw))]

def shearS (h g : ℂ → ℂ) (u z : ℂ) := schwarzian (fun x => h x + u*g x) z

theorem aff_shear (h g : ℂ → ℂ) (ha : a ∈ D) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z, shearS (left a h g) (right a h g) v z = shearS h g u z := by
  have ha' := mem_ball_zero_iff.mp ha
  have hn : 1+u*a ≠ 0 := by
    intro e
    have h := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_one, norm_neg, norm_mul, hu, one_mul] at h
    exact ha'.ne h.symm
  let v := (u+conj a)/(1+u*a)
  have hv : ‖v‖ = 1 := by
    have he : u+conj a = u*conj (1+u*a) := by
      have hu' : u*conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; norm_num
      rw [map_add, map_one, map_mul, mul_add, mul_one, ← mul_assoc, hu', one_mul]
    unfold v
    rw [norm_div, he, norm_mul, hu, norm_conj, one_mul, div_self (norm_ne_zero_iff.mpr hn)]
  have hd : 1-v*a ≠ 0 := by
    intro e
    have H := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one, norm_mul, hv, one_mul] at H
    exact ha'.ne H.symm
  have ev : v*(1+u*a) = u+conj a := div_mul_cancel₀ _ hn
  refine ⟨v,hv,fun z => ?_⟩
  have eq : (fun x => left a h g x + v*right a h g x) =
      fun x => (1-v*a)*(h x + u*g x) + 0 := by
    ext1 x
    unfold left right
    linear_combination g x * ev
  rw [shearS, eq, schwarzian_const_mul_add hd]
  rfl

theorem origin : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem center (m : Good h g) {L : ℝ} (b : bounded h g L) (hz : z ∈ D) :
    ∃ H G : ℂ → ℂ, Good H G ∧ bounded H G L ∧ dil H G 0 = 0 ∧
      speed H G 0 = speed h g z ∧ ‖ord H G 0‖ = ‖ord h g z‖ ∧
      (∀ x ∈ D, ∃ y ∈ D, speed H G x = speed h g y ∧ ‖ord H G x‖ = ‖ord h g y‖) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∃ v : ℂ, ‖v‖ = 1 ∧
        ‖shearS H G v 0‖ = (1-‖z‖^2)^2 * ‖shearS h g u z‖) := by
  have hz' : -z ∈ D := by simpa [D] using hz
  let φ := changeD (-z)
  have hφ : φ 0 = z := by simp [φ, changeD]
  have hp := cPre hz'
  have mc := hp.good m
  let a := dil (h ∘ φ) (g ∘ φ) 0
  have ha : a ∈ D := mem_ball_zero_iff.mpr (mc.hw 0 origin)
  refine ⟨_,_,aff_good mc ha, aff_bound ha (hp.bound m b), ?_, ?_, ?_, ?_, ?_⟩
  · rw [aff_dil mc _ origin]
    change changeD a a = 0
    simp [changeD]
  · rw [aff_speed mc ha origin, cSpeed m hz' origin]
    exact congrArg (speed h g) hφ
  · rw [aff_ord ha, cOrder m hz' origin]
    exact congrArg (fun t => ‖ord h g t‖) hφ
  · intro x hx
    refine ⟨φ x,hp.maps hx,?_,?_⟩
    · rw [aff_speed mc ha hx, cSpeed m hz' hx]
    rw [aff_ord ha, cOrder m hz' hx]
  intro u hu
  obtain ⟨v,hv,he⟩ := aff_shear (h ∘ φ) (g ∘ φ) ha hu
  refine ⟨v,hv,?_⟩
  rw [he]
  have hd : ‖deriv φ 0‖ = 1-‖z‖^2 := by
    have H := cIsom hz' origin
    change (1-‖(0:ℂ)‖^2)*‖deriv φ 0‖ = 1-‖φ 0‖^2 at H
    simpa [hφ] using H
  have hZ := hp.maps origin
  change ‖schwarzian ((fun x => h x + u*g x) ∘ φ) 0‖ = _
  rw [schwarzian_comp (f := fun x => h x + u*g x) (g := φ) ((m.hh _ hZ).add (analyticAt_const.mul (m.hg _ hZ)))
    (hp.an _ origin) (m.shear hu hZ), hp.zero _ origin, add_zero, norm_mul, norm_pow,
    hd, hφ, mul_comm]
  rfl

end Harmonic
