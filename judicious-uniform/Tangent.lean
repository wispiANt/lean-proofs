module

public import Ramp

@[expose] public section

open Set Real Filter Topology TwoColours
noncomputable section
namespace AllColours.Bounded
open Large

def rate0 (r : ℕ) (a b v : ℝ) := coeff r a b v / (1-v)
def lambda (r : ℕ) (a b d : ℝ) := r/d - rate0 r a b d
def tangent (r : ℕ) (a b d p : ℝ) :=
  tau0 r a b d * exp (lambda r a b d * (p-d))
def tau (r : ℕ) (a b d p : ℝ) :=
  if p < d then tangent r a b d p else tau0 r a b p
def weight (r : ℕ) (a b d p : ℝ) :=
  if p < d then p^r / tangent r a b d p else base r a b p
def speed (r : ℕ) (a b d p : ℝ) :=
  if p < d then r/p - lambda r a b d else rate0 r a b p

namespace Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w)
include P

lemma rank_pos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by have := P.rank; omega)
lemma ap : a ∈ Ioo (0:ℝ) 1 := ⟨P.ha,by linarith [P.sum,P.hb]⟩
lemma di : d ∈ Ioo (0:ℝ) 1 := ⟨P.dp,P.da.trans P.ap.2⟩

lemma rate_pos (hp : p ∈ Ioo (0:ℝ) 1) : 0 < rate0 r a b p := by
  have ht := div_pos P.ha P.hb
  have hq := sub_pos.mpr hp.2
  have hh : 0 < tilt0 r a b p :=
    div_pos (pow_pos (div_pos P.hb hq) _) (P.toSplit.den_pos r hp.2)
  exact div_pos (div_pos (mul_pos P.rank_pos hh) ht) hq

lemma rate_mono : MonotoneOn (rate0 r a b) (Ioo 0 1) := by
  intro x hx y hy hxy
  have h := P.toSplit.Y_anti r (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) hxy
  have h1 : tilt0 r a b x ≤ tilt0 r a b y := by
    rw [(P.toSplit.canonical_eq r hx).2.2,(P.toSplit.canonical_eq r hy).2.2]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by linarith [P.lo])) _
  exact div_le_div₀ (P.toSplit.coeff_bounds r hy).1
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (div_pos P.ha P.hb).le) (sub_pos.mpr hy.2) (sub_le_sub_left hxy _)

lemma at_a : rate0 r a b a = r/a := by
  have ha := P.ha
  have hb := P.hb
  have ht := div_pos ha hb
  simp only [rate0,coeff,tilt0,show 1-a = b by linarith [P.sum],div_self hb.ne',
    one_pow,add_comm 1 (a/b),add_sub_cancel_right,div_self ht.ne',div_one,mul_one]
  field_simp

lemma lam_pos : 0 < lambda r a b d := by
  have h := P.rate_mono P.di P.ap P.da.le
  rw [P.at_a] at h
  exact sub_pos.mpr (h.trans_lt (div_lt_div_of_pos_left P.rank_pos P.dp P.da))

lemma tpos (p : ℝ) : 0 < tangent r a b d p :=
  mul_pos (budget0 P.ha P.hb P.sum P.lo P.di r).1 (exp_pos _)

lemma tau_spec (hp : p ∈ Ioo (0:ℝ) 1) : tau r a b d p ∈ Ioc (0:ℝ) 1 := by
  unfold tau
  split
  next h =>
    have ht := budget0 P.ha P.hb P.sum P.lo P.di r
    exact ⟨P.tpos _, (mul_le_of_le_one_right ht.1.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos P.lam_pos.le
        (sub_nonpos.mpr h.le)))).trans ht.2⟩
  exact budget0 P.ha P.hb P.sum P.lo hp r

lemma base_eq (hp : p ∈ Ioo (0:ℝ) 1) : base r a b p = p^r/tau0 r a b p := by
  have ha := P.ha
  have hd := P.toSplit.den_pos r hp.2
  have := hp.1
  change a^r * den r a b p = p^r/((p/a)^r / den r a b p)
  rw [div_pow]
  field_simp

lemma weq (hp : p ∈ Ioo (0:ℝ) 1) : weight r a b d p = p^r/tau r a b d p := by
  unfold weight tau
  split
  · rfl
  · exact P.base_eq hp

lemma wc : ContinuousOn (weight r a b d) (Ico 0 1) := by
  apply ContinuousOn.piecewise (t := Iio d)
    (f := fun p => p^r / tangent r a b d p) (g := base r a b)
  · intro x hx
    have he := hx.2
    rw [frontier_Iio,mem_singleton_iff] at he
    rw [he,P.base_eq P.di]
    simp [tangent]
  · have ht : Continuous (tangent r a b d) := by unfold tangent; fun_prop
    exact (continuousOn_id.pow r).div ht.continuousOn (fun _ _ => (P.tpos _).ne')
  · exact fun x hx => ((P.toSplit.den_der r hx.1.2).const_mul (a^r)).continuousAt.continuousWithinAt

omit P in
lemma tangent_der (p : ℝ) : HasDerivAt (tangent r a b d)
    (tangent r a b d p * lambda r a b d) p := by
  refine ((((hasDerivAt_id' p).sub_const d).const_mul (lambda r a b d)).exp.const_mul
    (tau0 r a b d)).congr_deriv ?_
  unfold tangent
  ring

lemma wd (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (weight r a b d) (weight r a b d p * speed r a b d p) (Ioi p) p := by
  by_cases h : p < d
  · have ht := P.tpos p
    have hv := hp.1
    have he : p^(r-1)*p = p^r := by rw [← pow_succ,Nat.sub_add_cancel (by have := P.rank; omega)]
    refine ((((hasDerivAt_id' p).pow r).div (tangent_der p) ht.ne').hasDerivWithinAt.congr_of_eventuallyEq
      ?_ (show weight r a b d p = p^r / tangent r a b d p from ite_eq_left h)).congr_deriv ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with v hv
      exact ite_eq_left hv
    simp only [weight,speed,ite_eq_left h,Pi.pow_apply]
    field_simp
    linear_combination (r:ℝ)*he
  · refine (((P.toSplit.den_der r hp.2).const_mul (a^r)).hasDerivWithinAt.congr_of_eventuallyEq
      ?_ (ite_eq_right h)).congr_deriv ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans (le_of_lt hv)))
    simp only [weight,speed,ite_eq_right h,Large.base,rate0]
    ring

end Data
end AllColours.Bounded
