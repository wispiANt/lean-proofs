module
public import Critical.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter Topology
namespace Critical.Gap
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1

variable {a b u w x v : ℝ}

theorem tail_cont (ha : 0 < a) (hb : 0 < b) : Continuous (betaTail a b) := by
  have H := intervalIntegral.continuous_primitive
    (fun _ _ => (pdf_integrable ha.le hb.le).intervalIntegrable) 1
  unfold betaTail
  apply Continuous.add continuous_const
  exact H.neg.congr (fun y => (intervalIntegral.integral_symm _ _).symm)

theorem tail_deriv (ha : 0 < a) (hb : 0 < b) (hx : x ∈ I) :
    HasDerivAt (betaTail a b) (-betaPDFReal a b x) x := by
  have c : ContinuousAt (betaPDFReal a b) x := by
    have A := hx.1
    have B := sub_pos.mpr hx.2
    have f : ContinuousAt (fun y : ℝ => 1/beta a b * y^(a-1)*(1-y)^(b-1)) x := by
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (.inl A.ne'))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (.inl B.ne'))
    apply f.congr
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp [betaPDFReal,hy.1,hy.2]
  exact (intervalIntegral.integral_hasDerivAt_left
    ((pdf_integrable ha.le hb.le).intervalIntegrable (b := 1))
    (stronglyMeasurable_betaPDFReal a b).stronglyMeasurableAtFilter c).const_add (if b = 0 then 1 else 0)

theorem factor_pos (hu : 0 ≤ u) (hw : 0 ≤ w) : 0 < factor u w :=
  div_pos (Gamma_pos_of_pos (by linarith))
    (mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith)))

def C (u w v : ℝ) := (1 / beta (u+v) (w+1-v)) / factor u w

/-- The difference between the pooled and intermediate tails, before dividing
by the shifted power kernel. -/
def Z (u w v x : ℝ) :=
  (betaTail (u+1) (w+1) x - betaTail (u+v) (w+1-v) x) / factor u w

def K (u w v x : ℝ) := Z u w v x / kernel (u+v) (w+1-v) x

theorem Z_cont (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) : Continuous (Z u w v) :=
  ((tail_cont (by linarith : 0 < u+1) (by linarith : 0 < w+1)).sub
    (tail_cont (show 0 < u+v by linarith [hv.1])
      (show 0 < w+1-v by linarith [hv.2]))).div_const _

theorem Z_zero (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) : Z u w v 0 = 0 := by
  have a : 0 < w+1 := by linarith
  have b : 0 < w+1-v := by linarith [hv.2]
  simp [Z,betaTail,a.ne',b.ne',pdf_total (by linarith : 0 < u+1) a,
    pdf_total (by linarith [hv.1] : 0 < u+v) b]

theorem Z_one (_hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) : Z u w v 1 = 0 := by
  simp [Z,betaTail,show w+1 ≠ 0 by linarith,show w+1-v ≠ 0 by linarith [hv.2]]

theorem kernel_cancel (hx : x ∈ I) (u w v : ℝ) :
    kernel (u+v) (w+1-v) x * kernel (1-v) v x = kernel u w x * (x*(1-x)) := by
  unfold kernel
  rw [mul_mul_mul_comm,← rpow_add hx.1,← rpow_add (sub_pos.mpr hx.2),
    show u+v+(1-v) = u+1 by ring, sub_add_cancel,
    rpow_add_one hx.1.ne', rpow_add_one (sub_pos.mpr hx.2).ne']
  ring

theorem Z_deriv (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) (hx : x ∈ I) :
    HasDerivAt (Z u w v)
      (kernel (u+v) (w+1-v) x / (x*(1-x)) * (C u w v - (u+w+1)*kernel (1-v) v x)) x := by
  have A := hx.1
  have D := sub_pos.mpr hx.2
  have P := factor_pos hu hw
  have d := ((tail_deriv (by linarith : 0 < u+1) (by linarith : 0 < w+1) hx).sub
    (tail_deriv (by linarith [hv.1] : 0 < u+v) (by linarith [hv.2] : 0 < w+1-v) hx)).div_const
      (factor u w)
  convert d using 1 <;> try rfl
  rw [pdf_parent hu hw hx, betaPDFReal,ite_eq_left (show 0 < x ∧ x < 1 from hx),
    rpow_sub_one A.ne',rpow_sub_one D.ne']
  have g := kernel_cancel hx u w v
  unfold C kernel atom at *
  field_simp
  linear_combination -(u+w+1)*factor u w*g

theorem K_anti (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) : StrictAntiOn (K u w v) I := by
  intro x hx y hy h
  let k := K u w v x
  let W := kernel (u+v) (w+1-v)
  let f := fun z => Z u w v z - k * W z
  let g := fun z => C u w v - (u+w+1)*kernel (1-v) v z - k*(u+v-(u+w+1)*z)
  let d := fun z => W z / (z*(1-z)) * g z
  have A : 0 < u+v := by linarith [hv.1]
  have D : 0 < w+1-v := by linarith [hv.2]
  have cw : Continuous W := (continuous_id'.rpow_const (fun _ => .inr A.le)).mul
    ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr D.le))
  have cf : Continuous f := (Z_cont hu hw hv).sub (continuous_const.mul cw)
  have H (z) (hz : z ∈ I) : HasDerivAt f (d z) z := by
    convert (Z_deriv hu hw hv hz).sub ((kernel_deriv hz (u+v) (w+1-v)).const_mul k) using 1
    unfold d W g
    ring
  have p (z) (hz : z ∈ I) : 0 < W z / (z*(1-z)) :=
    div_pos (kernel_pos hz _ _) (mul_pos hz.1 (sub_pos.mpr hz.2))
  have s (a) (ha : a ∈ I) (b) (hb : b ∈ I) (c) (hc : c ∈ I)
      (l : a < b) (r : b < c) (ea : d a ≤ 0) (ec : d c ≤ 0) : d b < 0 := by
    apply mul_neg_of_pos_of_neg (p b hb)
    have L := nonpos_of_mul_nonpos_right ea (p a ha)
    have R := nonpos_of_mul_nonpos_right ec (p c hc)
    apply neg_of_mul_neg_right _ (sub_pos.mpr (l.trans r)).le
    have G := mul_lt_mul_of_pos_left (kernel_chord hv ha hb hc l r)
      (show 0 < u+w+1 by linarith)
    unfold g at *
    linarith only [G,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr l).le R,
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr r).le L]
  have e₀ : f 0 = 0 := by simp [f,W,kernel,Z_zero hu hw hv,zero_rpow A.ne']
  have e₁ : f 1 = 0 := by simp [f,W,kernel,Z_one hu hw hv,zero_rpow D.ne']
  have e : f x = 0 := by
    unfold f k K W
    rw [div_mul_cancel₀ _ (kernel_pos hx _ _).ne',sub_self]
  exact (div_lt_iff₀ (kernel_pos hy _ _)).mpr
    (sub_neg.mp (no_rise cf.continuousOn H e₀ e₁ s hx hy h e.le))

end Critical.Gap
