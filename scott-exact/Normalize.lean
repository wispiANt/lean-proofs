module

public import Slopes

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace TwoColours
variable {r : ℕ} (C : Clock r)

def ratio (v : ℝ) := (4*v*(1-v))^r / C.τ v
def mu (m : ℝ → ℝ) (v : ℝ) := m v * C.β v / v
def scaleB (m : ℝ → ℝ) (a : ℕ) (v : ℝ) :=
  ratio C v * v / (C.h v^a * (1-v) * m v)
def ell (R : ℝ → ℝ) (z : Prices) (a k : ℕ) (p : ℝ) :=
  ratio C p * R p / C.h p^a * eta C p^k * (z k p/(1-p))^(r-1-k)
def kernel (R : ℝ → ℝ) (z : Prices) (dh dy : ℝ → ℝ) (j : ℕ) (p v : ℝ) :=
  let y := eta C v
  let k := r-1-j
  let d := dh v * (1-y)^(k-1) * ((1-p)/(1-v))^(j+1) * eta C p^j
  d * (1 + if z j p^k < (1-C.h v)^k then R p else 0) +
    r * primitive (r-1) j y - (1-v)*dy v*y^j*(1-y)^(k-1)

lemma weight_eq (hr : 1 ≤ r) (j : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    weight C j p = 2^r * (1-p)^(j+1) * eta C p^j := by
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hq := sub_pos.mpr hp.2
  have he : (1-p/C.h p)^j*C.h p^j = ((1-p)*eta C p)^j := by
    rw [← mul_pow]
    congr 1
    unfold eta
    field_simp
  rw [weight,factor,show r-(r-1) = 1 by omega,pow_one,pow_succ]
  rw [mul_pow] at he
  linear_combination (2:ℝ)^r * (1-p) * he

lemma late_eq (a k : ℕ) (hk : k ≤ r-1) (hr : 1 ≤ r)
    (R : ℝ → ℝ) (z : Prices) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    C.lateRate (division (endCost C R z) a k) a p = ell C R z a k p / a := by
  have hq := sub_pos.mpr hp.2
  have he : (1-p)^r = (1-p)^(k+1) * (1-p)^(r-1-k) := by
    rw [← pow_add,show k+1+(r-1-k) = r by omega]
  unfold Clock.lateRate division endCost ell ratio
  rw [weight_eq C hr k hp,div_pow,show (4:ℝ) = 2*2 by norm_num,
    mul_pow,mul_pow,mul_pow,he]
  have hq' := pow_ne_zero (r-1-k) hq.ne'
  field_simp

lemma scale_eq {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) {m : ℝ → ℝ} (hm : 0 < m v)
    (a : ℕ) (ha : a ≤ r-1) (hr : 1 ≤ r) :
    scaleB C m a v * mu C m v = 2^r * C.h v^(r-1-a) * (2^r*(1-v)^(r-1)) := by
  have hh := C.hpos (Ioo_subset_Icc_self hv)
  have ht := (C.budget _ hv).1
  have hv' := hv.1
  have hq := sub_pos.mpr hv.2
  have he : C.h v^(r-1) = C.h v^a * C.h v^(r-1-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hq' : (1-v)^r = (1-v)^(r-1) * (1-v) := by
    rw [← pow_succ,Nat.sub_add_cancel hr]
  unfold scaleB mu ratio Clock.β
  rw [C.scale _ hv,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_pow,he,hq']
  field_simp


lemma slope_eq (R : ℝ → ℝ) (z : Prices) (dh dy : ℝ → ℝ) {j : ℕ} (hj : j < r-1)
    {p v : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    slope C R z j p v (dh v) (dy v) = 2^r*(1-v)^(r-1) * kernel C R z dh dy j p v := by
  have hr : 1 ≤ r := by omega
  have hq := sub_pos.mpr hv.2
  have he : 1-C.h v = (1-v)*(1-eta C v) := by unfold eta; field_simp; ring
  have hq' : (1-v)^r = (1-v)^(r-1) * (1-v) := by
    rw [← pow_succ,Nat.sub_add_cancel hr]
  have hk : (1-v)^(r-1) = (1-v)^(j+1)*(1-v)^(r-1-j-1) := by
    rw [← pow_add,show j+1+(r-1-j-1) = r-1 by omega]
  unfold slope W kernel
  dsimp only
  rw [weight_eq C hr j hp,hq',hk,div_pow,he,mul_pow]
  field_simp
  ring

def averageCost (R : ℝ → ℝ) (z : Prices) (dh dy m : ℝ → ℝ) (a j : ℕ) (l p : ℝ) :=
  (∫ v in Icc l p, scaleB C m a v * kernel C R z dh dy j p v * mu C m v) /
    (C.β l-C.β p)

variable {C} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ}

lemma Shape.average_eq (h : Shape C R z) (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) {a : ℕ} (ha : a ≤ j+1)
    {l p : ℝ} (hl : 0 < l) (hp : p ∈ Ioo (0:ℝ) 1) :
    C.earlyRate a l p ((h.reg j hj).measure hp l) = averageCost C R z dh dy m a j l p := by
  rw [h.rate s j hj a hl hp,averageCost]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hv.1,hv.2.trans_lt hp.2⟩
  rw [slope_eq C R z dh dy hj hp hv',mul_right_comm (scaleB _ _ _ _) _ _,
    scale_eq C hv' (s.pos v hv') a (by omega) (by omega)]
  simp only [mul_assoc]

end TwoColours
