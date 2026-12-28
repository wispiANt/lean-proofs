module

public import ManyKernel

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r k i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

def terminal (p v : ℝ) := if v ≤ a then 0 else
  Large.tilt0 r a b p / Large.tilt0 r a b v * ((1-p)/(1-v))^2 *
    eta P.clock p * (1+R p)

lemma en (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ eta P.clock p :=
  div_nonneg (sub_nonneg.mpr (P.clock.above p hp)) (sub_pos.mpr hp.2).le

lemma an (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ P.A v := by
  have hh : 0 ≤ P.H v := by rw [P.H_eq hv]; exact le_max_left _ _
  have hy := P.yp hv
  have hb := P.hb
  have hq := sub_pos.mpr hv.2
  change 0 ≤ P.H v / (2^r*b^r) * (2^r*(1-v)^r) / y P.clock a v
  positivity

lemma pn (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ P.pref v :=
  div_nonneg zero_le_one (mul_nonneg
    (mul_nonneg (P.clock.hpos (Ioo_subset_Icc_self hv)).le (sub_pos.mpr hv.2).le) (P.log_pos hv).le)

lemma terminal_bound (hk : 2 ≤ k) (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p) (hr : 0 ≤ R p) (hz : eta P.clock v < 1) (i : ℕ) :
    0 ≤ P.terminal R p v ∧ P.extra R (k+i-1) p v ≤
      slope a w v * (1-eta P.clock v)^(r-1-k-i) *
        (P.terminal R p v * eta P.clock v^(k-2+i)) := by
  by_cases ha : v ≤ a
  · simp [terminal,ha,P.no_extra R ha]
  have hav := le_of_not_ge ha
  have hv' := zero_lt_one.trans_le (P.toSplit.tilt_ge r hv hav)
  have hp' := zero_lt_one.trans_le (P.toSplit.tilt_ge r hp (hav.trans h))
  have ep := P.en hp
  have ev := P.en hv
  have q := sub_pos.mpr hv.2
  have qp := div_pos (sub_pos.mpr hp.2) q
  have q1 := (div_le_one q).mpr (sub_le_sub_left h 1)
  rw [terminal,ite_eq_right ha]
  refine ⟨by positivity,?_⟩
  rw [extra,P.future_right hv hav hp h,show r-1-(k+i-1)-1 = r-1-k-i by omega,mul_assoc
    (slope a w v * _)]
  have := (P.sn v).1
  have := sub_pos.mpr hz
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.sn v).1 (pow_nonneg (sub_pos.mpr hz).le _))
  have hf : P.fee R (k+i-1) p v ≤ 1+R p := by unfold fee; split <;> linarith
  have hfn : 0 ≤ P.fee R (k+i-1) p v := by unfold fee; split <;> linarith
  have he : eta P.clock p^(k+i-1) ≤ eta P.clock p * eta P.clock v^(k-2+i) := by
    rw [show k+i-1 = k-2+i+1 by omega,pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep
      (P.ea (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) h) _) ep
  apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one qp.le q1 (by omega : 2 ≤ k+i-1+1)) (div_pos hp' hv').le)
      he (by positivity) (by positivity)) hf hfn (by positivity))
  exact le_of_eq (by ring)

end AllColours.Bounded.Data
