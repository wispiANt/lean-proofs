module

public import CrossUniform.Root

@[expose] public section

namespace CrossUniform.Numeric

structure Factor (x b c j : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1
  low : 0 ≤ c
  order : c ≤ b
  high : b < 1
  first : root x * (1-c) < 1-b
  second : root x * (root b-root c) ≤ j*(1-root x)

variable {x b c v p j : ℝ}

theorem factor_bound (hx : 0 < x) (hx' : x < 1) (hv : 0 < v) (hv' : v ≤ 1)
    (bc : b*(1+v) = 1-x*v) (cc : c*(1+x*v) = 1-v) (hb : 0 < b)
    (hc : 0 ≤ c) (hcb : c ≤ b) :
    2*(root b - root c)^2 ≤ v^2*(1-x) := by
  have h1 : 0 < 1+x*v := by nlinarith
  have h2 : 0 < 1+v := by linarith
  have hr := root_mono hc hcb
  have hd : (root b-root c)*root b ≤ b-c := by
    nlinarith [root_sq hb.le,root_sq hc,mul_le_mul_of_nonneg_left hr (root_nn c)]
  have hd' := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr) (root_nn b)) hd 2
  rw [mul_pow,root_sq hb.le] at hd'
  have diff : (b-c)*((1+v)*(1+x*v)) = v^2*(1-x)*(1+x) := by
    linarith only [congrArg (fun z => z*(1+x*v)) bc,congrArg (fun z => z*(1+v)) cc]
  have hvx : v*(1+x)^2 ≤ (1+x*v)^2 := by
    have he : x^2*v ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show x^2 ≤ 1 by nlinarith) hv.le).trans (by linarith)
    linarith only [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr he)]
  have hl : 2*v^2*(1-x)*(1+x)^2 ≤ (1+v)*(1-x*v)*(1+x*v)^2 := by
    have h3 : 1-x ≤ 1-x*v := by nlinarith
    calc
      _ = (2*v)*(1-x)*(v*(1+x)^2) := by ring
      _ ≤ (1+v)*(1-x*v)*(1+x*v)^2 := by
        gcongr <;> nlinarith
  apply le_of_mul_le_mul_right _ hb
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos h2 h1) 2)
  have he := mul_le_mul_of_nonneg_right hd' (sq_nonneg ((1+v)*(1+x*v)))
  have hf := mul_le_mul_of_nonneg_left hl (show 0 ≤ v^2*(1-x) from
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx'.le))
  have hg := congrArg (fun z => v^2*(1-x)*(1+v)*(1+x*v)^2*z) bc
  have hh := congrArg (fun z => z^2) diff
  linarith only [he,hf,hg,hh]

theorem factor_second (hx : 0 < x) (hx' : x < 1) (hv : 0 < v)
    (hp : 2 ≤ p) (hpx : x ≤ p*(1-x)) (hj : j = v*p)
    (bound : 2*(root b - root c)^2 ≤ v^2*(1-x)) :
    root x * (root b-root c) ≤ j*(1-root x) := by
  have he := root_sq hx.le
  have hr := root_nn x
  have hl : root x < 1 := by nlinarith
  have h1 : x*(1+root x)^2 ≤ 2*p^2*(1-x) := by
    calc
      _ ≤ p*(1-x)*4 := mul_le_mul hpx (by nlinarith) (sq_nonneg _) (by linarith)
      _ ≤ _ := by
        linarith only [mul_nonneg (show 0 ≤ p*(p-2) by nlinarith) (sub_nonneg.mpr hx'.le)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v^2*(1-x) from
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx'.le))
  have h3 := mul_le_mul_of_nonneg_left bound (mul_nonneg hx.le (sq_nonneg (1+root x)))
  have h4 : (root x * (root b-root c) * (1+root x))^2 ≤ (j*(1-x))^2 := by
    rw [mul_pow,mul_pow,he,hj]
    linarith only [h2,h3]
  have h5 : 0 ≤ j*(1-x) := mul_nonneg (by rw [hj];nlinarith) (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < 1+root x by linarith)
  rw [mul_assoc j,show (1-root x)*(1+root x) = 1-x by nlinarith]
  nlinarith only [h4,h5]

theorem make_factor (hx : 0 < x) (hx' : x < 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hp : 2 ≤ p) (hpx : x ≤ p*(1-x)) (hj : j = v*p)
    (bc : b*(1+v) = 1-x*v) (cc : c*(1+x*v) = 1-v) :
    Factor x b c j := by
  have h1 : 0 < 1+x*v := by nlinarith
  have h2 : 0 < 1+v := by linarith
  have hb : 0 < b := pos_of_mul_pos_left (by rw [bc];nlinarith : 0 < b*(1+v)) h2.le
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (by rw [cc];linarith : 0 ≤ c*(1+x*v)) h1
  have hcb : c ≤ b := by
    apply le_of_mul_le_mul_right _ h2
    apply le_of_mul_le_mul_right _ h1
    linarith only [congrArg (fun z => z*(1+x*v)) bc,congrArg (fun z => z*(1+v)) cc,
      mul_nonneg (sq_nonneg v) (show 0 ≤ 1-x^2 by nlinarith)]
  have hbl : b < 1 := lt_of_mul_lt_mul_right (by nlinarith : b*(1+v) < 1*(1+v)) h2.le
  refine ⟨hx,hx',hc,hcb,hbl,?_,factor_second hx hx' hv hp hpx hj
    (factor_bound hx hx' hv hv' bc cc hb hc hcb)⟩
  have he := root_sq hx.le
  have hr := root_nn x
  have hl : root x < 1 := by nlinarith
  have ho : root x*(1+v) < 1+x*v := by
    have hvx : root x*v < 1 := by nlinarith
    linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hvx),congrArg (fun z => z*v) he]
  apply lt_of_mul_lt_mul_right _ h2.le
  have hgoal := mul_lt_mul_of_pos_right ho (show 0 < 1-c by linarith)
  linarith only [hgoal,bc,cc]

end CrossUniform.Numeric
