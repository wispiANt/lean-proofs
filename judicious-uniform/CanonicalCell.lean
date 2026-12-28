module

public import JoinCells
public import FactorialBudget

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data

variable {r : ℕ} {a b d w v : ℝ} (P : Data r a b d w)

lemma A_one (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) : P.A v = 1 := by
  have he : y P.clock a v = potential r b (Large.tilt0 r a b) v := by
    rw [y,(P.toSplit.canonical_eq r hv).2.1]
    change tau r a b d v * _ = _
    rw [tau,ite_eq_right (not_lt.mpr hd)]
  apply (div_eq_iff (P.yp hv).ne').mpr
  change P.H v / _ * _ = _
  rw [P.hcanonical hv hd,he,one_mul]
  rfl

include P in
lemma speed_eq (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) :
    speed r a b d v = r / D r (a/b) (coord r a b v) / (1-v) := by
  have ht := div_pos P.ha P.hb
  rw [speed,ite_eq_right (not_lt.mpr hd),rate0,Large.coeff,P.tilt_eq hv,
    ← mul_div_assoc,mul_div_right_comm, mul_div_cancel_right₀ _ ht.ne']

lemma signed_canonical (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) :
    P.signed v = r / D r (a/b) (coord r a b v) := by
  have ht : 0 ≤ a/b-1 := by linarith [P.lo]
  have hb := P.hb
  have hv1 := sub_pos.mpr hv.2
  rw [P.signed_eq hv (P.zd.le.trans hd),P.A_one hv hd,P.speed_eq hv hd,D,(P.coord_eq v).1]
  generalize he : (a/b-1)*((1-v)/b)^r = X
  have hx : 0 ≤ X := he ▸ mul_nonneg ht (pow_nonneg (div_pos hv1 hb).le _)
  field_simp
  ring

lemma pref_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    P.pref v = (1+a/b)/(Q r (coord r a b v)*P.mstar v*(P.clock.h v/v)) := by
  have hv0 := hv.1
  have hb := P.hb
  rw [pref,mstar,(P.coord_eq v).1,show 1+a/b = 1/b by field_simp; linarith [P.sum]]
  field_simp

lemma mstar_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    P.mstar v = v*speed r a b d v - (↑(r-1:ℕ):ℝ)*(v*slope a w v/P.clock.h v) +
      (↑(r-1:ℕ):ℝ)*(v*slope a w v/P.clock.h v)*weight r a b d v := by
  have := hv.1
  simp only [mstar,logSlope,growth,drag,clock]
  ring

include P in
lemma right_speed (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) :
    let s := coord r a b v
    let q := Q r s
    v * speed r a b d v = r + (r*(a/b-1)*(1-q^r*q)+2*s)/(q*D r (a/b) s) := by
  intro s q
  have hq : 0 < q := (div_pos (sub_pos.mpr hv.2) P.hb).trans_eq (P.coord_eq v).1.symm
  have ht : 0 ≤ a/b-1 := by linarith [P.lo]
  have he : v/b = a/b+s/r := (P.coord_eq v).2.symm
  have hb := P.hb
  have hr := P.rank_pos
  have hq' : 1-v = q*b := by rw [show q = _ from (P.coord_eq v).1,div_mul_cancel₀ _ hb.ne']
  have hx : q = 1-s/r := rfl
  have hy : speed r a b d v = r / (1+(a/b-1)*q^r)/(q*b) := by
    rw [P.speed_eq hv (P.da.le.trans ha),hq']; rfl
  change _ = _ + _ / (q*(1+(a/b-1)*q^r))
  rw [hy,show v = (a/b+s/r)*b from (div_eq_iff hb.ne').mp he]
  generalize a/b = t at ht ⊢
  have hd : 0 < 1+(t-1)*q^r := by positivity
  have hqv : (r:ℝ)*q = r-s := by rw [hx]; field_simp
  field_simp
  linear_combination -hqv

end AllColours.Bounded.Data
