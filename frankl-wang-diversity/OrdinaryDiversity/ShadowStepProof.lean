module

public import OrdinaryDiversity.ShadowStep

@[expose] public section

open Finset
namespace FranklWang.ShadowStep
variable {ι : Type} {s : Finset ι} {h a : ι → ℝ}
variable {m p u M σ e₁ e₂ ik x b y B δ H r V Z c : ℝ}
variable {R T : ℝ}
theorem covariance (hb : 0 < b) (hd : 0 ≤ δ) (hu : u ≤ 1) (hp : 0 < p) (v w : ℝ) :
    u*v-p*w-δ/(b+δ)*u*(b-p*w+v) =
    -(p*(1-u*δ/(b+δ)))*(w-coeff b δ p u*(v-δ)) := by
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu
  have h : 0 < b+(1-u)*δ := by positivity
  unfold coeff
  field_simp
  ring

theorem projection (q : Params m p u M σ e₁ e₂ ik)
    (g : Input s h a m p u M σ e₁ e₂ b δ R T) (hb : 0 < b) :
    σ/ik * (1-u*δ/(b+δ))^2 *
      (∑ i ∈ s, (h i-coeff b δ p u*(a i-δ))^2) ≤ M*T := by
  have hproj := g.proj
  simp_rw [covariance hb g.hd q.hu'.le q.hp, mul_pow, neg_sq] at hproj
  rw [← mul_sum] at hproj
  rw [← q.rel]
  convert hproj using 1
  ring

theorem harmonic {d D x y c : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hx : 0 < x)
    (hxy : x ≤ y) (hc : 0 ≤ c) : d*x/(x+c*d) ≤ D*y/(y+c*D) := by
  have hy := hx.trans_le hxy
  have hD := hd.trans hdD
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hdD (mul_nonneg hx.le hy.le),
    mul_le_mul_of_nonneg_left hxy (show 0 ≤ c*d*D by positivity)]

theorem coeff_le (q : Params m p u M σ e₁ e₂ ik) (hb : 0 < b) (hd : 0 ≤ δ)
    (hbB : b+δ ≤ B) (_hx : 0 < x) (hxb : x ≤ b) (hby : b ≤ y) :
    m*coeff b δ p u*δ ≤ mass m p u x y B := by
  have g := harmonic hd (show δ ≤ B-x by linarith) hb hby (sub_nonneg.mpr q.hu'.le)
  have hg := mul_le_mul_of_nonneg_left g
    (div_nonneg (mul_nonneg q.hm.le q.hu.le) q.hp.le)
  unfold mass coeff
  rw [← div_div]
  convert hg using 1 <;> ring

theorem coeff_point (q : Params m p u M σ e₁ e₂ ik) (hd : 0 ≤ δ)
    (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b) (hb2 : B ≤ 2*x) :
    m*coeff b δ p u*δ ≤ mass m p u x x B := by
  apply le_trans (coeff_le q (hx.trans_le hxb) hd hbB (hx.trans_le hxb) le_rfl le_rfl)
  have g := shift_decreasing hx hxb (by linarith : b ≤ B) hb2 q.hu.le q.hu'.le
  have hg := mul_le_mul_of_nonneg_left g
    (div_nonneg (mul_nonneg q.hm.le q.hu.le) q.hp.le)
  unfold mass
  rw [show b+(1-u)*(B-b) = (1-u)*B+u*b by ring,
      show x+(1-u)*(B-x) = (1-u)*B+u*x by ring]
  convert hg using 1 <;> ring

variable {K d base E : ℝ}

private theorem truncated {f : ι → ℝ}
    (j : ℕ) (hf : ∀ i ∈ s, 0 ≤ f i) (hz : ∀ i ∈ s, f i ≤ Z+d)
    (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hc : ∑ i ∈ s, f i ≤ V) (hV : V ≤ c) :
    ∑ i ∈ s, (f i)^2 ≤ psi j c Z + 2*d*V := by
  let g := fun i => min (f i) Z
  have hg := quadratic (q := g) (s := s) j (fun i hi => le_min (hf i hi) hZ)
    (fun i _ => min_le_right _ _) ((sum_le_sum fun i _ => min_le_left (f i) Z).trans (hc.trans hV))
  calc
    _ ≤ ∑ i ∈ s, ((g i)^2 + 2*d*f i) := by
      apply sum_le_sum
      intro i hi
      dsimp [g]
      rcases le_total (f i) Z with h | h
      · rw [min_eq_left h]
        have := hf i hi
        exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right h]
      nlinarith only [sq_nonneg (f i - Z),mul_nonneg (hf i hi) (sub_nonneg.mpr (hz i hi))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add hg (mul_le_mul_of_nonneg_left hc (by positivity))

theorem cap (j : ℕ)
    (hm : 0 < m) (hs : (s.card : ℝ) = m) (hσ : 0 ≤ σ)
    (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hV : 0 ≤ V)
    (hc : ∀ i ∈ s, h i ≤ H+d) (hv : ∀ i ∈ s, -(V/m) ≤ a i)
    (h0 : ∑ i ∈ s, h i = 0) (a0 : ∑ i ∈ s, a i = 0)
    (ineq : E ≤ base - σ*K*(∑ i ∈ s, (h i-a i)^2) + σ*(∑ i ∈ s, (h i)^2))
    (hbudget : V/r ≤ c) (hheight : H+V/m ≤ Z) :
    E + σ*V^2/m ≤ base + σ*(min (2*V*(H+V/m)/(1+r)) (psi j c Z)
      + 2*d*(V/r)) := by
  rw [← min_add_add_right,mul_min_of_nonneg _ _ hσ,← min_add_add_left]
  apply le_min
  · have h' := projected_cap j hm hs hσ hr hr' hk hH hd hV hc hv h0 a0 ineq
    rw [show 2*V*(H+V/m) = 2*(H+V/m)*V by ring]
    exact h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (min_le_left _ _) le_rfl) hσ))
  have hp : 0 ≤ Z := le_trans (by positivity) hheight
  let f := fun i => min (Z+d) ((a i+V/m)/r)
  have hn (i) (hi : i ∈ s) : 0 ≤ a i + V/m := by linarith [hv i hi]
  have hsum : ∑ i ∈ s, f i ≤ V/r := by
    refine (sum_le_sum (fun i (_ : i ∈ s) => min_le_right (Z+d) ((a i+V/m)/r))).trans ?_
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,a0,sum_const,nsmul_eq_mul]
    rw [hs,zero_add,mul_assoc m V,← div_eq_mul_inv V m,mul_div_cancel₀ _ hm.ne']
  have hz (i) (hi : i ∈ s) : h i + V/m ≤ Z+d := by linarith [hc i hi]
  have hbound := truncated j (f := f) (fun i hi => le_min (add_nonneg hp hd)
    (div_nonneg (hn i hi) hr.le)) (fun i _ => min_le_left _ _) hp hd hsum hbudget
  exact (shifted_score hm hs h0 ineq).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i hi => quad_point hr hr' hk (hz i hi) (hn i hi)
    (add_nonneg hp hd)).trans hbound) hσ))

theorem energy_mono (q : Params m p u M σ e₁ e₂ ik)
    (hx : 0 < x) (hxb : x ≤ b) (hb : b ≤ 1/2) :
    energy e₁ e₂ x ≤ energy e₁ e₂ b := by
  unfold energy
  rw [mul_assoc e₂,mul_assoc e₂ b]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxb _) q.he₁)
    (mul_le_mul_of_nonneg_left (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxb) (show 0 ≤ 1-x-b by linarith)]) q.he₂)

private theorem ratio_bounds (hu : 0 < u) (hu' : u < 1)
    (hd : 0 ≤ δ) (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b) :
    0 < 1-u*(B-x)/B ∧ 1-u*(B-x)/B ≤ 1-u*δ/(b+δ) := by
  have hB : 0 < B := by linarith
  have hb := hx.trans_le hxb
  constructor
  · apply sub_pos.mpr
    rw [div_lt_iff₀ hB]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu'.le) (show 0 ≤ B-x by linarith)]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) hB]
  have g : δ*B ≤ (B-x)*(b+δ) := by
    nlinarith only [mul_le_mul hxb hbB (by positivity) hb.le]
  linarith only [mul_le_mul_of_nonneg_left g hu.le]

theorem combined (q : Params m p u M σ e₁ e₂ ik)
    (g : Input s h a m p u M σ e₁ e₂ b δ R T)
    (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b)
    (hbase : M*δ*b/(b+δ) ≤ base) :
    energy e₁ e₂ x ≤ base - σ*((1-u*(B-x)/B)^2/ik)*
      (∑ i ∈ s, (h i-coeff b δ p u*(a i-δ))^2) + σ*∑ i ∈ s, (h i)^2 := by
  have hb := hx.trans_le hxb
  have hd := g.hd
  have f := ratio_bounds q.hu q.hu' hd hbB hx hxb
  have ineq := projection q g hb
  have coeff_bound : σ*((1-u*(B-x)/B)^2/ik) ≤ σ/ik*(1-u*δ/(b+δ))^2 := by
    rw [show σ*((1-u*(B-x)/B)^2/ik) = σ/ik*(1-u*(B-x)/B)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.1.le f.2 _)
      (div_nonneg q.hσ.le q.hik.le)
  have hcost := (mul_le_mul_of_nonneg_right coeff_bound
    (sum_nonneg fun i (_ : i ∈ s) => sq_nonneg (h i-coeff b δ p u*(a i-δ)))).trans ineq
  have spec := (energy_mono q hx hxb g.hb).trans g.spec
  rw [g.orth,show M*(δ-(δ^2/(b+δ)+T)) = M*δ*b/(b+δ)-M*T by field_simp; ring] at spec
  exact spec.trans (add_le_add (sub_le_sub hbase hcost) le_rfl)

private theorem package_bound (q : Params m p u M σ e₁ e₂ ik)
    (g : Input s h a m p u M σ e₁ e₂ b δ R T)
    (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b)
    (he : r^2 = 1-ik/(1-u*(B-x)/B)^2) (hr : 0 < r)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hc : ∀ i ∈ s, h i ≤ H+d)
    (hv : m*coeff b δ p u*δ ≤ V)
    (j : ℕ) (hbudget : V/r ≤ c) (hheight : H+V/m ≤ Z) :
    energy e₁ e₂ x + σ*V^2/m ≤ M*δ*b/(b+δ) +
      σ*(min (2*V*(H+V/m)/(1+r)) (psi j c Z) + 2*d*(V/r)) := by
  have f := (ratio_bounds q.hu q.hu' g.hd hbB hx hxb).1
  have hik := q.hik
  have hr' : r < 1 := by
    nlinarith only [he,show 0 < ik/(1-u*(B-x)/B)^2 by positivity]
  have hk : ((1-u*(B-x)/B)^2/ik)*(1-r^2) = 1 := by
    rw [he,sub_sub_cancel]
    field_simp
  have hcoeff : 0 ≤ coeff b δ p u := by
    unfold coeff
    have hb := hx.trans_le hxb
    have hu := q.hu
    have hp := q.hp
    have hδ := g.hd
    have h1 := sub_nonneg.mpr q.hu'.le
    positivity
  have hV := (mul_nonneg (mul_nonneg q.hm.le hcoeff) g.hd).trans hv
  have hscaled : coeff b δ p u*δ ≤ V/m := by
    rw [le_div_iff₀ q.hm]
    linarith only [hv]
  refine cap j q.hm g.hs q.hσ.le hr hr' hk hH hd hV hc ?_ g.hh0 ?_
    (combined q g hbB hx hxb le_rfl) hbudget hheight
  · intro i hi
    linarith only [hscaled,mul_nonneg hcoeff (g.ha i hi)]
  rw [← mul_sum,sum_sub_distrib,g.ha0,sum_const,nsmul_eq_mul,g.hs,sub_self,mul_zero]

theorem interval (q : Params m p u M σ e₁ e₂ ik)
    (g : Input s h a m p u M σ e₁ e₂ b δ R T)
    (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b) (hby : b ≤ y)
    (hH : 0 ≤ H) (hc : ∀ i ∈ s, h i ≤ H+(b-x)/p)
    (he : r^2 = 1-ik/(1-u*(B-x)/B)^2) (hr : 0 < r) :
    Test m p u M σ e₁ e₂ x y B H r := by
  intro j c Z hbudget hheight
  have hd := g.hd
  have hb := hx.trans_le hxb
  have hm := coeff_le q hb hd hbB hx hxb hby
  have cap' (i) (hi : i ∈ s) : h i ≤ H+(y-x)/p+0 := by
    rw [add_zero]
    exact (hc i hi).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub hby le_rfl) q.hp.le))
  have hH' := add_nonneg hH (div_nonneg (sub_nonneg.mpr (hxb.trans hby)) q.hp.le)
  have step := package_bound q g hbB hx hxb he hr hH' le_rfl cap' hm j hbudget hheight
  rw [mul_zero,zero_mul,add_zero] at step
  have base := harmonic hd (show δ ≤ B-x by linarith) hb hby (show (0:ℝ) ≤ 1 by exact zero_le_one)
  simp only [one_mul] at base
  apply step.trans
  apply add_le_add _ le_rfl
  convert mul_le_mul_of_nonneg_left base q.hM using 1 <;> ring

theorem at_point (q : Params m p u M σ e₁ e₂ ik)
    (g : Input s h a m p u M σ e₁ e₂ b δ R T)
    (hbB : b+δ ≤ B) (hx : 0 < x) (hxb : x ≤ b) (hb2 : B ≤ 2*x)
    (hH : 0 ≤ H) (hc : ∀ i ∈ s, h i ≤ H+(b-x)/p)
    (he : r^2 = 1-ik/(1-u*(B-x)/B)^2) (hr : 0 < r)
    (slope : 2*σ*mass m p u x x B/p*(1/r+u) ≤ M*(2*x/B-1)) :
    Test m p u M σ e₁ e₂ x x B H r := by
  intro j c Z hbudget hheight
  simp only [sub_self,zero_div,add_zero] at hheight ⊢
  have hd := g.hd
  have hb := hx.trans_le hxb
  have hm := coeff_point q hd hbB hx hxb hb2
  have step := package_bound q g hbB hx hxb he hr hH
    (div_nonneg (sub_nonneg.mpr hxb) q.hp.le) hc hm j hbudget hheight
  have hM := q.hm
  have hu := q.hu
  have hp := q.hp
  have h1 := sub_nonneg.mpr q.hu'.le
  have d : 0 ≤ B-x := by linarith
  have mass0 : 0 ≤ mass m p u x x B := by unfold mass; positivity
  have pay := slope_payment q.hM q.hp (show 0 < B by linarith) q.hu.le q.hσ.le
    mass0 hxb hr slope
  have base := harmonic hd (show δ ≤ B-b by linarith) hb le_rfl (show (0:ℝ) ≤ 1 by exact zero_le_one)
  rw [one_mul,one_mul,show b+(B-b) = B by ring] at base
  have base' := mul_le_mul_of_nonneg_left base q.hM
  rw [show x+(B-x) = B by ring]
  simp only [div_eq_mul_inv] at step pay base' ⊢
  linarith only [step,pay,base']

end FranklWang.ShadowStep
