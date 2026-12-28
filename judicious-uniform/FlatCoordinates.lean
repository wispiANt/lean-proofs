module

public import MiddleProgram
public import PriceStrip
public import ClockRange

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w v x e : ℝ} (P : Data r a b d w)

lemma flat_eta (hw : w = b*e/r) (hv : v ∈ Ioo (0:ℝ) 1)
    (hc : coord r a b v = -x) (ha : v ≤ a) :
    eta P.clock v = (e/2+x)/(r+x) := by
  have hb := P.hb
  have hr := P.rank_pos
  have hv1 := sub_pos.mpr hv.2
  have he : r+x = r*(1-v)/b := by
    rw [← neg_eq_iff_eq_neg.mpr hc,coord]
    field_simp
    linear_combination P.sum
  rw [eta,show P.clock.h v = a+w/2 from (P.left ha).1,he,← neg_eq_iff_eq_neg.mpr hc,coord,hw]
  field_simp
  ring

lemma flat_pref (hv : v ∈ Ioo (0:ℝ) 1) (hd : d ≤ v) (ha : v ≤ a) :
    P.pref v = D r (a/b) (coord r a b v) / (r*P.clock.h v) := by
  have hq := sub_pos.mpr hv.2
  have hr := P.rank_pos
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  have ht : 0 ≤ a/b-1 := by linarith [P.lo]
  have hu : 0 < Q r (coord r a b v) := (div_pos hq P.hb).trans_eq (P.coord_eq v).1.symm
  have hD : 0 < D r (a/b) (coord r a b v) := by unfold D; positivity
  rw [pref,logSlope,growth,drag,(P.left ha).2,P.speed_eq hv hd,mul_zero,zero_div,sub_zero,
    zero_mul,add_zero]
  field_simp

lemma left_price_near {R : ℝ → ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (ha : v ≤ a)
    (i : ℕ) :
    P.late R 1 i v = P.A v * R v * (eta P.clock v/P.clock.h v) *
      Binomial.prob (r-1-1) i (eta P.clock v) := by
  rw [P.late_mass R hv (.inr ha),pow_one]

lemma d_flat (hc : coord r a b v = -x) :
    D r (a/b) (coord r a b v) = 1+(a/b-1)*scaled r x := by
  simp only [D,Q,hc,neg_div,sub_neg_eq_add,scaled]

end AllColours.Bounded.Data
