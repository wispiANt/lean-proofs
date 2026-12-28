module

public import BoundedTilt

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory
noncomputable section
namespace AllColours.Bounded

def raw (r : ℕ) (a b d p : ℝ) := a/b-(a/b-1)*(a^r/weight r a b d p)
def rawD (r : ℕ) (a b d p : ℝ) :=
  (a/b-1)*(a^r/weight r a b d p)*speed r a b d p
def potD (r : ℕ) (a b d p : ℝ) :=
  rawD r a b d p / (2^r*b^r) * (2^r*(1-p)^r) +
    multiplier r b (raw r a b d) p * (2^r*((r:ℝ)*(1-p)^(r-1)*(-1)))

namespace Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w)

def z := P.cut_exists.choose
lemma zp : 0 < P.z := P.cut_exists.choose_spec.1.1
lemma zd : P.z < d := P.cut_exists.choose_spec.1.2
lemma zi : P.z ∈ Ioo (0:ℝ) 1 := ⟨P.zp,P.zd.trans P.di.2⟩

def H (v : ℝ) := if v < P.z then 0 else raw r a b d v
def dY (v : ℝ) := if v < P.z then 0 else potD r a b d v

lemma raw_z : raw r a b d P.z = 0 := by
  rw [raw,sub_eq_zero,← mul_div_assoc,eq_div_iff (P.wpos P.zi).ne']
  exact P.cut_exists.choose_spec.2

lemma H_eq (hp : p ∈ Ioo (0:ℝ) 1) :
    P.H p = max 0 (a/b-(a/b-1)*y P.clock a p) := by
  rw [P.y_eq hp,H]
  have hw := P.wpos hp
  have ht := div_pos P.ha P.hb
  have he : a/b * weight r a b d P.z = (a/b-1)*a^r := P.cut_exists.choose_spec.2
  split
  next h =>
    symm
    apply max_eq_left
    rw [sub_nonpos,← mul_div_assoc,le_div_iff₀ hw,← he]
    exact mul_le_mul_of_nonneg_left (P.wm (Ioo_subset_Ico_self hp) (Ioo_subset_Ico_self P.zi) h).le ht.le
  next h =>
    symm
    apply max_eq_right
    rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hw,← he]
    exact mul_le_mul_of_nonneg_left
      (P.wm.monotoneOn (Ioo_subset_Ico_self P.zi) (Ioo_subset_Ico_self hp) (le_of_not_gt h)) ht.le

lemma hcanonical (hp : p ∈ Ioo (0:ℝ) 1) (hd : d ≤ p) :
    P.H p = Large.tilt0 r a b p := by
  have he : y P.clock a p = Large.Y r a b p := by
    rw [y,Large.Y,(P.toSplit.canonical_eq r hp).2.1]
    exact congrArg (fun x => x*(a/p)^r) (show tau r a b d p = Large.tau0 r a b p from
      ite_eq_right (not_lt.mpr hd))
  have hh := P.toSplit.canonical_eq r hp
  rw [P.H_eq hp,he]
  change max 0 (a/b-(a/b-1)*potential r b (Large.tilt0 r a b) p) = _
  rw [← hh.2.2,max_eq_right hh.1]

lemma tilt (hp : p ∈ Ioo (0:ℝ) 1) : potential r b P.H p ≤ y P.clock a p := by
  have hh := P.toSplit.canonical_eq r hp
  have hy := P.y_ge hp
  have he : P.H p ≤ Large.tilt0 r a b p := by
    rw [P.H_eq hp]
    apply max_le hh.1
    rw [hh.2.2]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hy (by linarith [P.lo])) _
  apply le_trans _ hy
  have := P.hb
  have := sub_pos.mpr hp.2
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity)) (by positivity)

include P in
lemma raw_der (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (raw r a b d) (rawD r a b d p) (Ioi p) p := by
  have hw := P.wpos hp
  refine ((((hasDerivWithinAt_const p (Ioi p) (a^r)).div (P.wd hp) hw.ne').const_mul
    (a/b-1)).const_sub (a/b)).congr_deriv ?_
  unfold rawD
  field_simp
  ring

lemma H_der (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt P.H (if p < P.z then 0 else rawD r a b d p) (Ioi p) p := by
  split
  next h =>
    refine (hasDerivWithinAt_const p (Ioi p) (0:ℝ)).congr_of_eventuallyEq ?_ (ite_eq_left h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with v hv
    exact ite_eq_left hv
  next h =>
    refine (P.raw_der hp).congr_of_eventuallyEq ?_ (ite_eq_right h)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans (le_of_lt hv)))

lemma Y_der (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (potential r b P.H) (P.dY p) (Ioi p) p := by
  have hd := (((hasDerivAt_id' p).const_sub 1).pow r).const_mul ((2:ℝ)^r)
  refine (((P.H_der hp).div_const ((2:ℝ)^r*b^r)).mul hd.hasDerivWithinAt).congr_deriv ?_
  simp only [dY,potD,multiplier,H,Pi.pow_apply]
  split <;> simp

end Data
end AllColours.Bounded
