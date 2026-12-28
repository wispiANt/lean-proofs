module

public import BoundedSupport
public import ZeroAverage

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w v p : ℝ} (P : Data r a b d w)

def coord (r : ℕ) (a b v : ℝ) := (r:ℝ)*((v-a)/b)

include P in
lemma coord_eq (v : ℝ) :
    Q r (coord r a b v) = (1-v)/b ∧ a/b + coord r a b v/r = v/b := by
  have hb := P.hb
  have hr := P.rank_pos
  unfold Q coord
  constructor <;> field_simp <;> linarith [P.sum]

include P in
lemma tilt_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    Large.tilt0 r a b v = (a/b)/D r (a/b) (coord r a b v) := by
  have hq := sub_pos.mpr hv.2
  have hb := P.hb
  have ht := div_pos P.ha hb
  have ha : 0 < a/b-1 := by linarith [P.lo]
  unfold Large.tilt0 D
  dsimp only
  rw [(P.coord_eq v).1,show (1-v)/b = (b/(1-v))⁻¹ by rw [inv_div],inv_pow]
  generalize hx : (b/(1-v))^r = x
  have xp : 0 < x := hx ▸ pow_pos (div_pos hb hq) _
  have hp : 0 < x+a/b-1 := by linarith
  field_simp
  ring

include P in
lemma tail_den (hv : v ∈ Ioo (0:ℝ) 1) (he : a+w ≤ v) :
    den r (a/b) (coord r a b v) ≤ Q r (coord r a b v) *
      (v * logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v) := by
  have hd : d ≤ v := by linarith [P.wp,P.da]
  have hb := P.hb
  have ht := div_pos P.ha hb
  have hq := sub_pos.mpr hv.2
  have hv0 := hv.1
  have hn : (↑(r-1:ℕ):ℝ) = r-1 := by rw [Nat.cast_sub (by have := P.rank; omega),Nat.cast_one]
  rw [den,(P.coord_eq v).1,(P.coord_eq v).2,logSlope,growth,speed,ite_eq_right (not_lt.mpr hd),
    rate0,Large.coeff,P.tilt_eq hv,drag,(P.right he).1,(P.right he).2,hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg (by rw [← hn]; positivity)
      zero_le_one) hv0.le) (P.wpos hv).le)) hv0.le) (div_pos hq hb).le)
  have ha := P.ha
  exact le_of_eq (by field_simp)

theorem tail {L : ℕ} {C : ℝ} (strip : Strip L C) (hr : L ≤ r) (R : ℝ → ℝ)
    (hv : v ∈ Ioo (0:ℝ) 1) (he : a+w ≤ v) (hs : 5/2 ≤ coord r a b v)
    (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p) : P.early R 1 0 p v ≤ C := by
  have hb := P.hb
  have hq := sub_pos.mpr hv.2
  have ht := div_pos P.ha hb
  have hu : coord r a b p < r := by
    have H := (P.coord_eq p).1
    unfold Q at H
    exact (div_lt_one P.rank_pos).mp (by linarith [div_pos (sub_pos.mpr hp.2) hb])
  have hm : coord r a b v ≤ coord r a b p :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right h _) hb.le) P.rank_pos.le
  apply le_trans _ (tail_point strip hr P.rank hs hm hu P.lo P.hi (P.tail_den hv he))
  rw [P.early_zero_tail R hv he hp h,pref,show P.clock.h v = v from (P.right he).1,
    P.tilt_eq hv,P.tilt_eq hp,X₀,V₀,(P.coord_eq p).1,(P.coord_eq v).1,
    show 1+a/b = 1/b by field_simp; linarith [P.sum]]
  exact le_of_eq (by field_simp)

theorem middle_strip : Strip 34 (1/5) := by
  intro r hr s t hs hsr ht ht'
  exact tailEstimate (by omega) (by norm_num) (Nat.cast_le.mpr hr)
    (by norm_num) (by norm_num) (by norm_num) hs hsr ht ht'

end AllColours.Bounded.Data
