module

public import RightStrip

@[expose] public section

open Real Set
noncomputable section
namespace TwoColours

def tailE (r : ℕ) := ((r:ℝ)+9)/(2*r+9)

variable {r : ℕ} (hr : 29929 ≤ r) {v c : ℝ}
include hr

lemma tailE_close : tailE r ∈ Ioc (1/2:ℝ) 0.50008 := by
  have h : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < 2*(r:ℝ)+9 := by positivity
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

lemma tailE_mem : tailE r ∈ Ioc (1/2:ℝ) (7/10) :=
  ⟨(tailE_close hr).1,(tailE_close hr).2.trans (by norm_num)⟩

lemma tailE_slope : upperSlope r (tailE r) = 9 := by
  have h : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 < 1-tailE r := by linarith [(tailE_close hr).2]
  rw [upperSlope,div_eq_iff h1.ne',tailE]
  field_simp
  ring

lemma tailZ_bound : topZ r (tailE r) ≤ 81/(4*r) := by
  let E := tailE r
  have he : 0 < E := by unfold E; linarith [(tailE_close hr).1]
  have he' : 0 < 1-E := by unfold E; linarith [(tailE_close hr).2]
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [topZ,tailE_slope hr]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < 4*E*(1-E) by positivity)) hr'.le)
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 2*E by positivity))
      (show (0:ℝ) ≤ 9 by norm_num))).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*r*(2*E-1)-9)]

def gap (r : ℕ) (v : ℝ) :=
  topZ r (tailE r) - upperSlope r (tailE r) * log (2*v) - r*log (4*v*(1-v))

lemma tail_gap_deriv (hv : v ∈ Icc (1/2) (tailE r)) :
    HasDerivAt (gap r) (-(r:ℝ)*(tailE r-v)/((1-tailE r)*(1-v)*v)) v := by
  have h0 : 0 < v := by linarith [hv.1]
  have h1 : 0 < 1-v := by linarith [hv.2,(tailE_close hr).2]
  have h2 : 0 < 1-tailE r := by linarith [(tailE_close hr).2]
  have hi := hasDerivAt_id' v
  have hL := (hi.const_mul 2).log (show 2*v ≠ 0 by positivity)
  have hR := ((hi.const_mul 4).mul (hi.const_sub 1)).log (by simp only [Pi.mul_apply]; positivity)
  refine (((hL.const_mul (upperSlope r (tailE r))).const_sub (topZ r (tailE r))).sub
    (hR.const_mul (r:ℝ))).congr_deriv ?_
  simp only [upperSlope,Pi.mul_apply]
  field_simp
  ring

/-- Integrate a bound on the first derivative of the gap. Its factored
form at E makes the second derivative estimate unnecessary. -/
lemma tail_gap_upper (hv : v ∈ Icc (1/2) (tailE r)) :
    gap r v ≤ 4.004*r*(tailE r-v)^2 := by
  let E := tailE r
  let G := fun t : ℝ => 4.004*r*(E-t)^2 - gap r t
  have hd (t) (ht : t ∈ Icc v E) : HasDerivAt G
      (-(8.008:ℝ)*r*(E-t) - (-(r:ℝ)*(E-t)/((1-E)*(1-t)*t))) t := by
    refine (((((hasDerivAt_id' t).const_sub E).pow 2).const_mul ((4.004:ℝ)*r)).sub
      (tail_gap_deriv hr ⟨hv.1.trans ht.1,ht.2⟩)).congr_deriv ?_
    ring
  have hc : ContinuousOn G (Icc v E) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hE : G E = 0 := by
    unfold G gap topZ E
    ring
  rw [← sub_nonneg]
  change 0 ≤ G v
  rw [← hE]
  apply fall hv.2 hc (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have ht0 := hv.1.trans ht.1.le
  have ht1 : 0.49992 ≤ 1-t := by linarith [ht.2,show E ≤ 0.50008 from (tailE_close hr).2]
  have he1 : 0.49992 ≤ 1-E := by linarith [show E ≤ 0.50008 from (tailE_close hr).2]
  have hq : 0.49992*0.49992*(1/2) ≤ (1-E)*(1-t)*t := by
    gcongr
  have hq' : 0 < (1-E)*(1-t)*t := lt_of_lt_of_le (by norm_num) hq
  rw [sub_nonpos,le_div_iff₀ hq']
  have hb : 1 ≤ 8.008*((1-E)*(1-t)*t) := by linarith only [hq]
  linarith only [mul_le_mul_of_nonneg_left hb
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr ht.2.le))]

lemma tail_gap_sq (hv : v ∈ Icc (1/2) (tailE r)) :
    (2*r*(tailE r-v))^2 ≤ (4.5:ℝ)^2 := by
  apply pow_le_pow_left₀ (by have := sub_nonneg.mpr hv.2; positivity)
  refine le_trans (b := 2*r*(tailE r-1/2)) (by gcongr; exact hv.1) ?_
  unfold tailE
  field_simp
  linarith

lemma tailX_bound (hc : 0 < c) (lam : ℝ) (hv : v ∈ Icc (1/2) (tailE r)) :
    let x := (↑(r-1:ℕ):ℝ) * ((ClockData.strip (r-1)
      (fun t => topZ r (tailE r)-upperSlope r (tailE r)*log (2*t))
      (phi r c lam) v-v)/(1-v))
    x ≤ 1.002 * (2*r*(tailE r-v))^2/r ∧ x ≤ 21/r := by
  intro x
  let n := (↑(r-1:ℕ):ℝ)
  let F := gap r v
  let W := (2*r*(tailE r-v))^2
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hn : 29928 ≤ n := by unfold n; exact_mod_cast (show 29928 ≤ r-1 by omega)
  have hn0 : 0 < n := by linarith
  have hq : 0 < 1-v := by linarith [hv.2,(tailE_close hr).2]
  have hv0 : 0 < v := by linarith [hv.1]
  have he : phi r c lam v = -(r:ℝ)*log (4*v*(1-v)) :=
    ite_eq_right (show ¬ v < (1-c)/2 by linarith [hv.1])
  have hf : 0 ≤ F := by
    have hu := (strip_right r hc lam (tailE_mem hr) hv).1
    rwa [he,neg_mul,← sub_eq_add_neg] at hu
  have hf' : F ≤ 1.001*W/r := by
    refine (tail_gap_upper hr hv).trans_eq ?_
    unfold W
    field_simp
    ring
  have hw : W ≤ (4.5:ℝ)^2 := tail_gap_sq hr hv
  have hf'' : F ≤ 1 := hf'.trans ((div_le_iff₀ hr0).mpr (by linarith))
  have ht : F/n ≤ 0.0001 := (div_le_iff₀ hn0).mpr (by linarith)
  have ht' := div_nonneg hf hn0.le
  have hm : exp (F/n)-1 ≤ 1.0002*(F/n) := by
    have ht1 : F/n < 1 := by linarith
    rw [sub_le_iff_le_add]
    refine (exp_bound_div_one_sub_of_interval ht' ht1).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr ht1)]
    nlinarith only [mul_le_mul_of_nonneg_right ht ht',ht']
  have hv1 : v/(1-v) ≤ 1.0004 := (div_le_iff₀ hq).mpr (by linarith [hv.2,(tailE_close hr).2])
  have hx : x = n*(v/(1-v))*(exp (F/n)-1) := by
    unfold x ClockData.strip
    dsimp only
    rw [he,neg_mul,← sub_eq_add_neg]
    unfold n F gap
    ring
  have hA : x ≤ 1.002 * W/r := by
    rw [hx]
    calc
      _ ≤ n*(v/(1-v))*(1.0002*(F/n)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = v/(1-v)*(1.0002*F) := by field_simp
      _ ≤ 1.0004 * (1.0002 * (1.001 * W/r)) :=
        mul_le_mul hv1 (mul_le_mul_of_nonneg_left hf' (by norm_num)) (by positivity) (by norm_num)
      _ ≤ _ := by
        field_simp
        linarith only [show 0 ≤ W from sq_nonneg _]
  exact ⟨hA,hA.trans (div_le_div_of_nonneg_right (by linarith) hr0.le)⟩

end TwoColours
