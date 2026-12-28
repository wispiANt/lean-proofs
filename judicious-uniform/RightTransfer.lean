module

public import RightTail

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours

private lemma exp_small : exp (2.501:ℝ) ≤ 12.3 := by
  have h1 : exp 1 ≤ 2.719 := by linarith [exp_one_lt_d9]
  have h2 : exp 0.002 ≤ 1.003 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h3 : (exp (2.501:ℝ))^2 ≤ (12.3:ℝ)^2 := by
    rw [← Real.exp_natCast_mul,show ((↑(2:ℕ):ℝ)*2.501) = (↑(5:ℕ):ℝ)*1+0.002 by norm_num,
      exp_add,exp_natCast_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le h1 5) h2 (exp_pos _).le
      (by positivity)).trans (by norm_num)
  nlinarith

variable {r : ℕ} (hr : 29929 ≤ r) {v : ℝ}
include hr

lemma tail_distance : 2*r*(tailE r-1/2) ≤ (4.5:ℝ) := by
  have h : (29929:ℝ) ≤ r := by exact_mod_cast hr
  unfold tailE
  field_simp
  linarith

/-- Combine the quadratic decay with the transferred survival power
before bounding the exponential. Only z ≤ 1/2 is required. -/
lemma right_power (hv : v ∈ Icc (1/2) (tailE r)) {z : ℝ} (hz : z ∈ Icc 0 (1/2)) :
    (2*r*(tailE r-v))^2 * (z/(1-v))^(r-1-1) ≤ 4*12.3 := by
  let d := 2*r*(tailE r-v)
  let w := 2*r*(v-1/2)
  have hq : 0 < 1-v := by linarith [hv.2,(tailE_close hr).2]
  have hd : 0 ≤ d := by unfold d; have := sub_nonneg.mpr hv.2; positivity
  have hw : 0 ≤ w := by unfold w; have := sub_nonneg.mpr hv.1; positivity
  have hdw : d+w ≤ 4.5 := by unfold d w; linarith only [tail_distance hr]
  have h1 : (z/(1-v)-1) ≤ 1.0002 * (2*(v-1/2)) := by
    rw [sub_le_iff_le_add,div_le_iff₀ hq]
    have he : 1 ≤ 1.0002*(2*(1-v)) := by linarith [hv.2,(tailE_close hr).2]
    nlinarith only [hz.2,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hv.1)]
  have h2 : (↑(r-1-1:ℕ):ℝ)*(z/(1-v)-1) ≤ 1.0002*w := by
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (r-1-1))).trans ?_
    have he : (↑(r-1-1:ℕ):ℝ) ≤ r := by exact_mod_cast (show r-1-1 ≤ r by omega)
    unfold w
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hv.1)]
  have hp : d^2 ≤ 4*exp (d-2) := by
    have he : d ≤ 2 * exp (d/2-1) := by linarith [add_one_le_exp (d/2-1)]
    refine (pow_le_pow_left₀ hd he 2).trans_eq ?_
    rw [mul_pow,← exp_natCast_mul]
    norm_num
    ring_nf
  have h3 : z/(1-v) ≤ exp (z/(1-v)-1) := by linarith [add_one_le_exp (z/(1-v)-1)]
  have h4 := pow_le_pow_left₀ (div_nonneg hz.1 hq.le) h3 (r-1-1)
  rw [← exp_natCast_mul] at h4
  refine (mul_le_mul hp h4 (pow_nonneg (div_nonneg hz.1 hq.le) _) (by positivity)).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith only [h2,hdw,hd])).trans exp_small)
    (by norm_num)

lemma right_price {C : Clock r} (hv : v ∈ Icc (1/2) (tailE r)) :
    Entropy.clockRate C v ≤ 1.0004 * (↑(r-1:ℕ):ℝ) := by
  have hu : v ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [hv.1],by linarith [hv.2,(tailE_close hr).2]⟩
  obtain ⟨hpos,ht⟩ := C.budget v hu
  have hs : 0 ≤ Entropy.scale (r-1) v :=
    mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one)
  have he := (Entropy.root_spec (mul_nonneg hs (sub_nonneg.mpr ht))).1
  unfold Entropy.clockRate
  split
  · unfold Entropy.rate
    refine (div_le_self (mul_nonneg hpos.le hs) he).trans
      ((mul_le_of_le_one_left hs ht).trans ?_)
    rw [mul_comm (1.0004:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact max_le (by norm_num) ((div_le_iff₀ (sub_pos.mpr hu.2)).mpr
      (by linarith [hv.2,(tailE_close hr).2]))
  · positivity

theorem right_transfer {C : Clock r} {z : Prices} (hv : v ∈ Icc (1/2) (tailE r))
    (hz : z 1 v ∈ Icc 0 (1/2))
    (hx : (↑(r-1:ℕ):ℝ)*eta C v ≤ 1.002 * (2*r*(tailE r-v))^2/r)
    (hA : ratio C v ≤ 1) :
    singleLate C (Entropy.clockRate C) z 0 v ≤ 100/r := by
  have hu : v ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [hv.1],by linarith [hv.2,(tailE_close hr).2]⟩
  have hh := hv.1.trans (C.above v hu)
  have hh0 : 0 < C.h v := by linarith
  have hpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn := eta_nn C hu
  have hq := sub_pos.mpr hu.2
  have hz0 := hz.1
  have hr0 := Entropy.clockRate_nn C v hu
  have hp : ratio C v * Entropy.clockRate C v / C.h v ≤ 2*(1.0004*(↑(r-1:ℕ):ℝ)) := by
    rw [div_le_iff₀ hh0]
    refine ((mul_le_of_le_one_left hr0 hA).trans (right_price hr hv)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (r-1))]
  rw [singleLate,Nat.choose_zero_right,Nat.cast_one,one_mul,ell,pow_one,pow_one]
  have h1 := right_power hr hv hz
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hn)
    (pow_nonneg (div_nonneg hz0 hq.le) (r-1-1))).trans ?_
  let a := (z 1 v/(1-v))^(r-1-1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb := mul_le_mul_of_nonneg_right hx ha
  rw [le_div_iff₀ hpos]
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos] at hb
  unfold a at hb
  linarith only [h1,hb]

end TwoColours
