module

public import FlatEnclose

@[expose] public section

open Set Real TwoColours
noncomputable section
namespace AllColours.Bounded
def steep (r : ℕ) (a b d : ℝ) := b/r*lambda r a b d
def M (r : ℕ) (a b d v : ℝ) := 1/(v/b)-steep r a b d

namespace Data
variable {r : ℕ} {a b d w v c x : ℝ} (P : Data r a b d w)
include P

lemma steep_eq :
    steep r a b d = 1/(d/b)-1/(Q r (coord r a b d)*D r (a/b) (coord r a b d)) := by
  have hb := P.hb
  have hr := P.rank_pos
  have hd := P.dp
  have hq := sub_pos.mpr P.di.2
  have he := P.speed_eq P.di le_rfl
  rw [speed,ite_eq_right (lt_irrefl d)] at he
  unfold steep lambda
  rw [he,(P.coord_eq d).1]
  field_simp

lemma steep_nn : 0 ≤ steep r a b d := (mul_pos (div_pos P.hb P.rank_pos) P.lam_pos).le

omit P in
lemma sdiff (hb : 0 < b) (hr : 0 < (r:ℝ)) (hd : coord r a b d = -c)
    (hv : coord r a b v = -x) :
    v-d = -(b/r*(x-c)) := by
  rw [← neg_eq_iff_eq_neg.mpr hd,← neg_eq_iff_eq_neg.mpr hv,coord,coord]
  field_simp
  ring

lemma tangent_tau (hd : coord r a b d = -c) (hv : coord r a b v = -x) (hl : v ≤ d) :
    P.clock.τ v = Large.tau0 r a b d * exp (-(steep r a b d*(x-c))) := by
  change tau r a b d v = _
  rcases hl.eq_or_lt with e|h
  · subst v
    have : x = c := by linarith
    simp [tau,this]
  rw [tau,ite_eq_left h,tangent,sdiff P.hb P.rank_pos hd hv,steep]
  ring_nf

lemma tangent_speed (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) :
    (1-v)*speed r a b d v = r*Q r (coord r a b v)*M r a b d v := by
  have he : speed r a b d v = r/v-lambda r a b d := by
    rcases hl.eq_or_lt with e|h
    · subst v; simp [speed,lambda]
    exact ite_eq_left h
  have hr := P.rank_pos
  have hb := P.hb
  have hv0 := hv.1
  rw [he,(P.coord_eq v).1,M,steep]
  field_simp

lemma tangent_pref (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) :
    P.pref v = 1/(P.clock.h v*(r*Q r (coord r a b v)*M r a b d v)) := by
  rw [← P.tangent_speed hv hl,pref,logSlope,growth,drag,(P.left (hl.trans P.da.le)).2,
    mul_zero,zero_div,sub_zero,zero_mul,add_zero,mul_assoc]

lemma tangent_signed (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) (hz : P.z ≤ v)
    (hc : coord r a b v = -x) :
    P.signed v = r*(P.A v - (a/b-1)*scaled r x*Q r (coord r a b v)*M r a b d v) := by
  rw [P.signed_eq hv hz,mul_assoc _ (1-v),P.tangent_speed hv hl,← (P.coord_eq v).1,
    show Q r (coord r a b v)^r = scaled r x by simp [Q,hc,scaled,neg_div]]
  ring

lemma tangent_y (hc : coord r a b v = -x) :
    y P.clock a v = P.clock.τ v / scaled r (-x*(b/a)) := by
  have ha := P.ha
  have hb := P.hb
  have hr := P.rank_pos
  have he : 1 + -x*(b/a)/r = v/a := by rw [← hc,coord]; field_simp; ring
  rw [y,scaled,he,show v/a = (a/v)⁻¹ by rw [inv_div],inv_pow,div_inv_eq_mul]

lemma A_eq (hv : v ∈ Ioo (0:ℝ) 1) (hc : coord r a b v = -x) :
    P.A v = max 0 (1-(a/b-1)*(y P.clock a v-1))*scaled r x / y P.clock a v := by
  have hb := P.hb
  have he : scaled r x = ((1-v)/b)^r := by
    rw [← (P.coord_eq v).1,hc]; simp [Q,scaled,neg_div]
  have hh := P.H_eq hv
  rw [show a/b-(a/b-1)*y P.clock a v = 1-(a/b-1)*(y P.clock a v-1) by ring] at hh
  change P.H v / (2^r*b^r) * (2^r*(1-v)^r) / y P.clock a v = _
  rw [he,hh,div_pow]
  field_simp

end Data
end AllColours.Bounded
