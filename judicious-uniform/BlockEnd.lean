module

public import BlockProgram

@[expose] public section

/-! Analytic end of a rank-block clock. Beyond E the height is v and
the price vanishes. Only the index-zero row needs interval estimates. -/
open Set Real
noncomputable section
namespace TwoColours.Knots

def endDen (r : ℕ) (v : ℝ) := 1-v+r*(2*v-1)

variable {r L H : ℕ} {F E A c lam a b v : ℝ}

lemma endDen_pos (r : ℕ) (hv : 1/2 ≤ v) (ht : v < 1) :
    0 < endDen r v :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

lemma endDen_mono (hr : 1 ≤ L) (hu : L ≤ H) (ha : 1/2 ≤ a) (hab : a ≤ b) :
    endDen L a ≤ endDen H b := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hr
  have hh : (L:ℝ) ≤ H := by exact_mod_cast hu
  unfold endDen
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*b-1 by linarith)]

variable (k : Knots r F E A c lam)
include k

lemma end_h (he : E ≤ v) : k.clock.h v = v := by
  change k.strip.h v = v
  rw [Strip.h,ite_eq_right (not_lt.mpr (k.strip.mid.le.trans he)),
    ite_eq_right (not_lt.mpr (show k.strip.E ≤ v from he))]

lemma end_stop {R : ℝ → ℝ} (h : ∀ p ∈ Ioo (0:ℝ) 1, E ≤ p → R p = 0)
    (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (he : E ≤ v) :
    k.clock.h v = v ∧ R v = 0 := ⟨k.end_h he,h _ hv he⟩

lemma end_eta (he : E ≤ v) : eta k.clock v = 0 := by simp [eta,k.end_h he]

lemma end_dh (he : E ≤ v) : k.strip.dh v = 1 := by
  rw [Strip.dh,ite_eq_right (not_lt.mpr (k.strip.mid.le.trans he)),
    ite_eq_right (not_lt.mpr (show k.strip.E ≤ v from he))]

lemma end_m (he : E ≤ v) (ht : v < 1) :
    k.strip.m v = endDen r v / (1-v) := by
  rw [Strip.m,ite_eq_right (not_lt.mpr (k.strip.mid.le.trans he)),
    ite_eq_right (not_lt.mpr (show k.strip.E ≤ v from he))]
  change 1 + phiP r c lam v = _
  rw [phiP,ite_eq_right (by linarith [k.e.1,k.join.1]),endDen,add_div,
    div_self (sub_pos.mpr ht).ne']

lemma end_tau (he : E ≤ v) (ht : v < 1) : k.clock.τ v = (4*v*(1-v))^r := by
  have hv : 0 < v := by linarith [k.e.1]
  have hq := sub_pos.mpr ht
  change exp (-phi r c lam v) = _
  rw [phi,ite_eq_right (by linarith [k.e.1,k.join.1]),neg_mul,neg_neg,
    exp_natCast_mul,exp_log (by positivity)]

lemma end_beta (he : E ≤ v) (ht : v < 1) :
    k.clock.β v = (4*v*(1-v))^r/v := by
  have hv : 0 < v := by linarith [k.e.1]
  have hr : 1 ≤ r := by have := k.rank; omega
  change 1 / (v^r / (k.clock.τ v*k.clock.h v^(r-1))) = _
  rw [k.end_h he,k.end_tau he ht,one_div,inv_div]
  rw [show v^r = v^(r-1)*v by rw [← pow_succ,Nat.sub_add_cancel hr]]
  field_simp

lemma end_scale (he : E ≤ v) (ht : v < 1) :
    scaleB k.clock k.strip.m 1 v = 1/endDen r v := by
  have hv : 0 < v := by linarith [k.e.1]
  have hq := sub_pos.mpr ht
  rw [scaleB,ratio,k.end_h he,k.end_tau he ht,k.end_m he ht,
    div_self (by positivity),pow_one]
  field_simp

lemma end_M (he : E ≤ v) (ht : v < 1) :
    singleM k.clock k.strip.m 0 v = 1/endDen r v := by
  simp [singleM,k.end_eta he,k.end_scale he ht,Binomial.tail,Binomial.prob]

lemma end_M_le (he : E ≤ v) (ht : v < 1) :
    singleM k.clock k.strip.m 0 v ≤ 1/endDen r E := by
  have hr : 1 ≤ r := by have := k.rank; omega
  rw [k.end_M he ht]
  exact one_div_le_one_div_of_le (endDen_pos r k.e.1.le k.hi)
    (endDen_mono hr le_rfl k.e.1.le he)

lemma end_scale_le (he : E ≤ v) (ht : v < 1) :
    scaleB k.clock k.strip.m 1 v ≤ 1/endDen r E := by
  rw [k.end_scale he ht,← k.end_M he ht]
  exact k.end_M_le he ht

/-- After the final zero-index cell, compare only with the lower rank
and the left endpoint of the unused interval. -/
lemma end_right (hl : 1 ≤ L) (hL : L ≤ r) (hb : E ≤ b) {u : ℝ}
    (hu : 1/endDen L b ≤ u) (v : ℝ) (hv : v ∈ Ioo b (1:ℝ)) :
    singleM k.clock k.strip.m 0 v ≤ u := by
  have hb' := k.e.1.le.trans hb
  rw [k.end_M (hb.trans hv.1.le) hv.2]
  exact (one_div_le_one_div_of_le (endDen_pos L hb' (hv.1.trans hv.2))
    (endDen_mono hl hL hb' hv.1.le)).trans hu

lemma end_T (he : E ≤ v) (ht : v < 1) :
    singleT k.clock k.strip.dh k.strip.m 0 v = 1/endDen r v/(1-v) := by
  simp [singleT,k.end_eta he,k.end_scale he ht,k.end_dh he]

lemma end_mu (he : E ≤ v) (ht : v < 1) :
    mu k.clock k.strip.m v = endDen r v / (1-v) * ((4*v*(1-v))^r/v) / v := by
  rw [mu,k.end_m he ht,k.end_beta he ht]

/-- Uniform lower and upper density bounds and the two one-sided
index-zero estimates on a closed interval of the final region. -/
theorem end_bounds (hl : 1 ≤ L) (hL : L ≤ r) (hH : r ≤ H)
    (ha : E ≤ a) (hb : b < 1) (hv : v ∈ Icc a b) :
    mu k.clock k.strip.m v ∈ Icc
      (endDen L a / (1-a) * ((4*b*(1-b))^H/b) / b)
      (endDen H b / (1-b) * ((4*a*(1-a))^L/a) / a) ∧
    singleM k.clock k.strip.m 0 v ≤ 1/endDen L a ∧
    1/endDen H b/(1-a) ≤ singleT k.clock k.strip.dh k.strip.m 0 v := by
  have he := ha.trans hv.1
  have ht := hv.2.trans_lt hb
  have ha' := k.e.1.le.trans ha
  have hv' := ha'.trans hv.1
  have hb' := hv'.trans hv.2
  have ha0 : 0 < a := by linarith
  have hv0 := ha0.trans_le hv.1
  have hb0 := hv0.trans_le hv.2
  have hqa := sub_pos.mpr (hv.1.trans_lt ht)
  have hqv := sub_pos.mpr ht
  have hqb := sub_pos.mpr hb
  have hdl := endDen_pos L ha' (hv.1.trans_lt ht)
  have hd := endDen_pos r hv' ht
  have hdh := endDen_pos H hb' hb
  have hmin := endDen_mono hl hL ha' hv.1
  have hmax := endDen_mono (hl.trans hL) hH hv' hv.2
  have anti {s t : ℝ} (hs : 1/2 ≤ s) (hst : s ≤ t) :
      4*t*(1-t) ≤ 4*s*(1-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ s+t-1 by linarith)]
  have hlo : (4*b*(1-b))^H ≤ (4*v*(1-v))^r := by
    exact (pow_le_pow_left₀ (by positivity) (anti hv' hv.2) _).trans
      (pow_le_pow_of_le_one (by positivity) (by nlinarith [sq_nonneg (1-2*v)]) hH)
  have hhi : (4*v*(1-v))^r ≤ (4*a*(1-a))^L := by
    exact (pow_le_pow_left₀ (by positivity) (anti ha' hv.1) _).trans
      (pow_le_pow_of_le_one (by positivity) (by nlinarith [sq_nonneg (1-2*a)]) hL)
  rw [k.end_mu he ht,k.end_M he ht,k.end_T he ht]
  refine ⟨⟨?_,?_⟩,one_div_le_one_div_of_le hdl hmin,?_⟩
  · exact div_le_div₀ (by positivity)
      (mul_le_mul (div_le_div₀ hd.le hmin hqv (sub_le_sub_left hv.1 _))
        (div_le_div₀ (by positivity) hlo hv0 hv.2) (by positivity) (by positivity))
      hv0 hv.2
  · exact div_le_div₀ (by positivity)
      (mul_le_mul (div_le_div₀ hdh.le hmax hqb (sub_le_sub_left hv.2 _))
        (div_le_div₀ (by positivity) hhi ha0 hv.1) (by positivity) (by positivity))
      ha0 hv.1
  · exact div_le_div₀ (by positivity) (one_div_le_one_div_of_le hd hmax)
      hqv (sub_le_sub_left hv.1 _)

theorem end_row (hl : 1 ≤ L) (hL : L ≤ r) (hH : r ≤ H) {w : Zero.Row}
    (ha : E ≤ w.a) (hab : w.a ≤ w.b) (hb : w.b < 1)
    (hd : w.d ≤ endDen L w.a/(1-w.a)*((4*w.b*(1-w.b))^H/w.b)/w.b)
    (hD : endDen H w.b/(1-w.b)*((4*w.a*(1-w.a))^L/w.a)/w.a ≤ w.D)
    (hM : 1/endDen L w.a ≤ w.M) (hn : 0 ≤ w.T)
    (hT : w.T ≤ 1/endDen H w.b/(1-w.a)) :
    Zero.Covers k.clock k.strip.dh k.strip.m w := by
  refine ⟨by linarith [k.e.1],hab,hb,hn,?_⟩
  intro v hv
  obtain ⟨hm,h1,h2⟩ := k.end_bounds hl hL hH ha hb (Ioo_subset_Icc_self hv)
  exact ⟨⟨hd.trans hm.1,hm.2.trans hD⟩,h1.trans hM,hT.trans h2⟩

end TwoColours.Knots
