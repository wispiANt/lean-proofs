module

public import CellLimits

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory
noncomputable section
namespace AllColours.Bounded.Data
open Large
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w)
include P

lemma wpos (hp : p ∈ Ioo (0:ℝ) 1) : 0 < weight r a b d p := by
  rw [P.weq hp]
  exact div_pos (pow_pos hp.1 _) (P.tau_spec hp).1

lemma wzero : weight r a b d 0 = 0 := by
  have := P.rank
  simp [weight,P.dp,zero_pow (by omega : r ≠ 0)]

lemma wm : StrictMonoOn (weight r a b d) (Ico 0 1) := by
  intro x hx y hy h
  have eq (v : ℝ) : weight r a b d v = B r a b d w v * ramp a w v ^ (r-1) :=
    (div_mul_cancel₀ _ (pow_ne_zero _ (P.rp v).ne')).symm
  rw [eq x,eq y]
  exact (mul_lt_mul_of_pos_right (P.bm hx hy h) (pow_pos (P.rp x) _)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.rp x).le (P.hm h.le) _)
      (P.bp ⟨hx.1.trans_lt h,hy.2⟩).le)

lemma weight_le (hp : p ∈ Ioo (0:ℝ) 1) : weight r a b d p ≤ Large.base r a b p := by
  by_cases h : p < d
  · let f := fun v => weight r a b d v / Large.base r a b v
    have sub : Icc p d ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨hp.1.trans_le hv.1,hv.2.trans_lt P.di.2⟩
    have hc : ContinuousOn f (Icc p d) := (P.wc.mono (sub.trans Ioo_subset_Ico_self)).div
      (fun _ hv => ((P.toSplit.den_der r (sub hv).2).const_mul (a^r)).continuousAt.continuousWithinAt)
      (fun _ hv => (P.toSplit.base_pos r (sub hv).2).ne')
    have der (v : ℝ) (hv : v ∈ Ioo p d) :
        HasDerivWithinAt f (f v * (speed r a b d v - rate0 r a b v)) (Ioi v) v := by
      have hd := P.toSplit.den_pos r (sub (Ioo_subset_Icc_self hv)).2
      have := P.ha
      have := sub_pos.mpr (sub (Ioo_subset_Icc_self hv)).2
      refine ((P.wd (sub (Ioo_subset_Icc_self hv))).div
        ((P.toSplit.den_der r (sub (Ioo_subset_Icc_self hv)).2).const_mul (a^r)).hasDerivWithinAt
        (by positivity)).congr_deriv ?_
      unfold f Large.base rate0
      field_simp
    have nn (v : ℝ) (hv : v ∈ Ioo p d) : 0 ≤ f v * (speed r a b d v - rate0 r a b v) := by
      have hv' := sub (Ioo_subset_Icc_self hv)
      apply mul_nonneg (div_pos (P.wpos hv') (P.toSplit.base_pos r hv'.2)).le
      rw [speed,ite_eq_left hv.2,lambda]
      linarith [P.rate_mono hv' P.di hv.2.le,div_le_div_of_nonneg_left P.rank_pos.le hv'.1 hv.2.le]
    have hi := intervalIntegral.integrableOn_deriv_right_of_nonneg hc der nn
    have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hi
    have hn : 0 ≤ ∫ v in p..d, f v * (speed r a b d v - rate0 r a b v) := by
      rw [intervalIntegral.integral_of_le h.le,← restrict_Ioo_eq_restrict_Ioc]
      exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => nn v hv)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h.le hc der he] at hn
    have eq : f d = 1 := by simp [f,weight,(P.toSplit.base_pos r P.di.2).ne']
    rw [eq] at hn
    exact (div_le_one (P.toSplit.base_pos r hp.2)).mp (sub_nonneg.mp hn)
  exact (show weight r a b d p = Large.base r a b p from ite_eq_right h).le

lemma y_eq (hp : p ∈ Ioo (0:ℝ) 1) : y P.clock a p = a^r / weight r a b d p := by
  rw [P.weq hp,y,div_pow]
  change tau r a b d p * _ = _
  rw [div_div_eq_mul_div]
  ring

lemma y_ge (hp : p ∈ Ioo (0:ℝ) 1) : Y r a b p ≤ y P.clock a p := by
  rw [P.y_eq hp,P.toSplit.Y_eq _ hp.2]
  have ha := P.ha
  have hd := P.toSplit.den_pos r hp.2
  apply le_trans _ (div_le_div_of_nonneg_left (pow_pos ha r).le (P.wpos hp) (P.weight_le hp))
  unfold Large.base
  field_simp
  exact le_rfl

lemma cut_exists : ∃ z ∈ Ioo (0:ℝ) d, a/b * weight r a b d z = (a/b-1)*a^r := by
  have ht := div_pos P.ha P.hb
  have hs : Icc (0:ℝ) d ⊆ Ico 0 1 := fun _ hv => ⟨hv.1,hv.2.trans_lt P.di.2⟩
  have hlo : a/b * weight r a b d 0 < (a/b-1)*a^r := by
    rw [P.wzero,mul_zero]
    exact mul_pos (by linarith [P.lo]) (pow_pos P.ha _)
  have hhi : (a/b-1)*a^r < a/b * weight r a b d d := by
    rw [weight,ite_eq_right (lt_irrefl d),Large.base,mul_left_comm,Large.den,
      mul_div_cancel₀ _ ht.ne']
    nlinarith [mul_pos (pow_pos P.ha r) (pow_pos (div_pos P.hb (sub_pos.mpr P.di.2)) r)]
  exact intermediate_value_Ioo P.dp.le (continuousOn_const.mul (P.wc.mono hs)) ⟨hlo,hhi⟩

end AllColours.Bounded.Data
