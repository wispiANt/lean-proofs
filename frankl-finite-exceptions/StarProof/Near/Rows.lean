module

public import StarProof.LargeK.Bridge
public import StarProof.LargeK.Scalar

@[expose] public section

open Finset
namespace Near
open StarProofLargeK UniformCross
open Real

theorem scal_row {t r k d a : ℕ} {b x E θ : ℝ} (ht : 2 ≤ t) (hr : 100 * t ≤ r) (hd : 1 ≤ d) (htk : t ≤ k)
    (hlo : b * ((k:ℝ)+d) ≤ r*d) (hhi : 2*((r:ℝ)*d) ≤ 7*((k:ℝ)+d)) (hb : 0 < b)
    (ha : (a:ℝ) ≤ 12) (hx0 : 0 < x) (hx1 : x < 1)
    (hneg : (1 - (a:ℝ)/100) * (1.04*x - a*(1-x)) + 1.04*a/100 ≤ -E) (hE : 0 ≤ E)
    (hneg' : 1.04*x - a*(1-x) ≤ 0)
    (hth : exp (-(b*(1-x)*(1-(a:ℝ)/100))) ≤ θ * x) (hθ : θ < 1)
    (hfin : exp (-(t*b*E)) < 1 - θ) : Scal t r (a*t) k d := by
  have hT : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hR : 100*(t:ℝ) ≤ r := by exact_mod_cast hr
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hK : (t:ℝ) ≤ k := by exact_mod_cast htk
  have hN : 0 < (k:ℝ)+d := by linarith
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hle : a*t ≤ r := by
    have : (a:ℝ)*t ≤ r := by nlinarith
    exact_mod_cast this
  set q : ℝ := d/((k:ℝ)+d) with hq
  have hq0 : 0 < q := by positivity
  have hRq1 : b ≤ r*q := by rw [hq, ← mul_div_assoc, le_div_iff₀ hN]; exact hlo
  have hM : 0 < (k:ℝ)-t+1 := by linarith
  have hw : (d:ℝ)/((k:ℝ)-t+1) ≤ 1.04*q := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ hM hN]
    -- The loss d+t−1 is at most dt, even when there is only one omitted
    -- point. Thus the same 1.04 estimate works all the way to β = 3.5.
    have loss : (d:ℝ)+t-1 ≤ d*t := by nlinarith
    have : (k:ℝ)+d ≤ 1.04*(k-t+1) := by
      linarith [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg d)]
    calc (d:ℝ)*(k+d) ≤ d*(1.04*(k-t+1)) := by gcongr
      _ = _ := by ring
  have hw0 : 0 ≤ (d:ℝ)/((k:ℝ)-t+1) := by positivity
  set w : ℝ := (d:ℝ)/((k:ℝ)-t+1) with hwd
  set g : ℝ := 1 - (1-x)*q with hg
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hN]; linarith
  have hg0 : 0 ≤ g := by rw [hg]; nlinarith
  have hge : g ≤ exp (-((1-x)*q)) := by rw [hg]; linarith [add_one_le_exp (-((1-x)*q))]
  have hh : ((r - a*t : ℕ):ℝ) = r - a*t := by push_cast [Nat.cast_sub hle]; ring
  set h : ℕ := r - a*t with hhd
  -- `h q ≥ (1 - a/100) r q`
  have hhr : (1-(a:ℝ)/100)*(r*q) ≤ h*q := by
    rw [hh]
    have : (a:ℝ)*(100*t) ≤ a*r := by gcongr
    have := mul_le_mul_of_nonneg_right this hq0.le
    linarith
  have ha1 : 0 ≤ 1-(a:ℝ)/100 := by linarith
  have hhb : (1-(a:ℝ)/100)*b ≤ h*q := le_trans (by gcongr) hhr
  have hx1' : 0 ≤ 1 - x := by linarith
  have hθ1 : g^h/x ≤ θ := by
    rw [div_le_iff₀ hx0]
    refine le_trans ?_ hth
    calc g^h ≤ (exp (-((1-x)*q)))^h := by gcongr
      _ = exp (-((1-x)*(h*q))) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ _ := by
          rw [exp_le_exp, neg_le_neg_iff]
          calc _ = (1-x)*((1-(a:ℝ)/100)*b) := by ring
            _ ≤ _ := by gcongr
  refine ⟨x, w, g, hx0, hx1, rfl, rfl, by linarith, lt_of_le_of_lt ?_ (hfin.trans_le (by linarith))⟩
  have hxw : 1 + x*w ≤ exp (x*w) := by linarith [add_one_le_exp (x*w)]
  have hww : 1 + w ≤ exp w := by linarith [add_one_le_exp w]
  have hs0 : ((a*t:ℕ):ℝ) = a*t := by push_cast; ring
  calc _ ≤ (exp (x*w))^(t*h) * (exp (-((1-x)*q)))^(h*(a*t)) * (exp w)^(t*(a*t)) := by
        have h0 : 0 ≤ x*w := by positivity
        gcongr
    _ = exp (t*(h*(x*w)) - (1-x)*(h*q)*(a*t) + t*(a*t)*w) := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
        congr 1; push_cast; ring
    _ ≤ _ := by
        rw [exp_le_exp]
        have e1 : (t:ℝ)*(h*(x*w)) ≤ t*(h*(x*(1.04*q))) := by gcongr
        have e2 : (t:ℝ)*(a*t)*w ≤ t*(a*t)*(1.04*q) := by gcongr
        have e3 : (t:ℝ)*q ≤ r*q/100 := by
          have := mul_le_mul_of_nonneg_right hR hq0.le
          linarith
        have e4 : (t:ℝ)*(a*t)*(1.04*q) ≤ t*(1.04*a*(r*q/100)) := by
          calc _ = t*(1.04*a*(t*q)) := by ring
            _ ≤ _ := by gcongr
        have e5 : (h*q)*(1.04*x - a*(1-x)) ≤ ((1-(a:ℝ)/100)*(r*q))*(1.04*x - a*(1-x)) :=
          mul_le_mul_of_nonpos_right hhr hneg'
        have e6 : (r*q)*((1 - (a:ℝ)/100) * (1.04*x - a*(1-x)) + 1.04*a/100) ≤ (r*q)*(-E) :=
          mul_le_mul_of_nonneg_left hneg (hb.le.trans hRq1)
        have e7 : b*E ≤ (r*q)*E := by gcongr
        have e8 : t*((h*q)*(1.04*x - a*(1-x)) + 1.04*a*(r*q/100)) ≤ t*(-(b*E)) := by
          gcongr; linarith
        linarith

theorem star_rows {n k t r : ℕ} (ht : 2 ≤ t) (hr : 100 * t ≤ r) (htk : t ≤ k) (hkn : k < n)
    (hq : (t = 2 ∧ 135 * n ≤ 100 * (r * (n - k))) ∨ (3 ≤ t ∧ 130 * n ≤ 100 * (r * (n - k))))
    (F : Fin r → Finset (Finset (Fin n))) (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n - t).choose (k - t) ^ r ∧
      (∏ i, (F i).card = (n - t).choose (k - t) ^ r ↔
        ∃ T : Finset (Fin n), T.card = t ∧ ∀ i, F i = fullStar k T) := by
  by_cases h7 : 7 * n ≤ 2 * (r * (n - k))
  · refine star_of_scal (s := t) (by omega) htk hkn (by omega) (fun hk => ?_) hU hF
    obtain ⟨x, w, g, hx0, hx1, hw, hg, -, h⟩ :=
      scalar (k := k) (d := n-k) (by omega : 1 ≤ t) (by omega : 100*t ≤ r) (by omega)
        (by rwa [show k + (n-k) = n by omega])
    exact ⟨x, w, g, hx0, hx1, hw, hg, h⟩
  have hc : ((n:ℕ):ℝ) = (k:ℝ) + ((n-k:ℕ):ℝ) := by rw [Nat.cast_sub hkn.le]; ring
  have hhi : 2*((r:ℝ)*((n-k:ℕ):ℝ)) ≤ 7*((k:ℝ)+((n-k:ℕ):ℝ)) := by
    rw [← hc]; exact_mod_cast (not_le.mp h7).le
  rcases hq with ⟨rfl, hq⟩ | ⟨h3, hq⟩
  · have hlo : (1.35:ℝ)*((k:ℝ)+((n-k:ℕ):ℝ)) ≤ r*((n-k:ℕ):ℝ) := by
      rw [← hc]
      have : 135*(n:ℝ) ≤ 100*(r*((n-k:ℕ):ℝ)) := by exact_mod_cast hq
      linarith
    refine star_of_scal (s := 12*2) (by omega) htk hkn (by omega) (fun _ => ?_) hU hF
    refine scal_row (a := 12) (b := 1.35) (x := 0.73) (E := 2.058) (θ := 0.9948) le_rfl hr (by omega) htk hlo hhi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) ?_
    · have := exp_neg_le (a := 0.32) (c := 0.7262) 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine le_trans (exp_le_exp.mpr ?_) (this.trans ?_) <;> norm_num
    · have := exp_neg_le (a := 5.5) (c := 0.0051) 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine lt_of_le_of_lt (exp_le_exp.mpr ?_) (this.trans_lt ?_) <;> norm_num
  · have hlo : (1.3:ℝ)*((k:ℝ)+((n-k:ℕ):ℝ)) ≤ r*((n-k:ℕ):ℝ) := by
      rw [← hc]
      have : 130*(n:ℝ) ≤ 100*(r*((n-k:ℕ):ℝ)) := by exact_mod_cast hq
      linarith
    have hT : (3:ℝ) ≤ t := by exact_mod_cast h3
    refine star_of_scal (s := 10*t) (by omega) htk hkn (by omega) (fun _ => ?_) hU hF
    refine scal_row (a := 10) (b := 1.3) (x := 0.748) (E := 1.4638) (θ := 0.9963) ht hr (by omega) htk hlo hhi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) ?_
    · have := exp_neg_le (a := 5/17) (c := 0.7452324) 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine le_trans (exp_le_exp.mpr ?_) (this.trans ?_) <;> norm_num
    · have := exp_neg_le (a := 5.7) (c := 0.0036) 10 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine lt_of_le_of_lt (exp_le_exp.mpr ?_) (this.trans_lt ?_)
      · linarith
      · norm_num

end Near
