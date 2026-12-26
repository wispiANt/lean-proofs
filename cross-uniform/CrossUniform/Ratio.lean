module

public import CrossUniform.Factor

@[expose] public section

namespace CrossUniform.Numeric

theorem power_line {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (j : ℕ) :
    (j+1:ℝ)*z^j*(1-z) ≤ 1-z^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := mul_le_mul_of_nonneg_left ih hz
    have hi : z^(j+1) ≤ 1 := pow_le_one₀ hz hz'
    have hl := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hz')
    push_cast
    rw [pow_succ] at hl
    rw [pow_succ _ (j+1),pow_succ]
    rw [pow_succ] at hh
    linarith only [hh,hl]

variable {x y b c d e : ℝ} {j : ℕ}

theorem combine (f : Factor x b c ((j+1:ℕ):ℝ)) (g : Factor y d e ((j+1:ℕ):ℝ)) :
    let z := root (x*y)
    z * (1-c*e) < 1-b*d ∧
    z^(j+1)*(1+root (b*d)) ≤ 1+z*root (c*e) := by
  intro z
  have hx := root_nn x
  have hy := root_nn y
  have hx' : root x < 1 := by nlinarith [root_sq f.pos.le,f.lt]
  have hy' : root y < 1 := by nlinarith [root_sq g.pos.le,g.lt]
  have ez : z = root x*root y := root_mul f.pos.le g.pos.le
  have hz : 0 ≤ z := root_nn _
  have hz' : z ≤ 1 := by nlinarith
  have hcb := f.order
  have hed := g.order
  have hc := f.low
  have he := g.low
  have hb := hc.trans hcb
  have hd := he.trans hed
  constructor
  · have hzx : z ≤ root x := by nlinarith
    have hzy : z ≤ root y := by nlinarith
    have h1 := (mul_le_mul_of_nonneg_right hzx (show 0 ≤ 1-c by linarith [f.high])).trans_lt f.first
    have h2 := (mul_le_mul_of_nonneg_right hzy (show 0 ≤ 1-e by linarith [g.high])).trans g.first.le
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hc,
      mul_le_mul_of_nonneg_right hcb (show 0 ≤ 1-d by linarith [g.high])]
  have hbc := root_mono hc hcb
  have hde := root_mono he hed
  have hdl : root d ≤ 1 := by nlinarith [root_sq hd,g.high]
  have hcl : root c ≤ 1 := by nlinarith [root_sq hc,f.high]
  have hdif : root (b*d)-root (c*e) ≤ (root b-root c)+(root d-root e) := by
    rw [root_mul hb hd,root_mul hc he]
    linarith only [mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdl),
      mul_nonneg (sub_nonneg.mpr hde) (sub_nonneg.mpr hcl)]
  have hmain : z*(root (b*d)-root (c*e)) ≤ (j+1:ℝ)*(1-z) := by
    apply le_trans (mul_le_mul_of_nonneg_left hdif hz)
    rw [ez]
    have h1 := mul_le_mul_of_nonneg_left f.second hy
    have h2 := mul_le_mul_of_nonneg_left g.second hx
    push_cast at h1 h2
    linarith only [h1,h2,mul_nonneg (show (0:ℝ) ≤ j+1 by positivity)
      (mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hy'.le))]
  have hpow := mul_le_mul_of_nonneg_left hmain (pow_nonneg hz j)
  have hsmall := mul_le_mul_of_nonneg_right (show z^j ≤ 1 from pow_le_one₀ hz hz') (mul_nonneg hz (root_nn (c*e)))
  have line := power_line hz hz' j
  rw [pow_succ] at line ⊢
  linarith only [line,hpow,hsmall]

theorem factor_nat {p k : ℕ} (hp : 2 ≤ p) (hk : p < k) (hj : j+1 ≤ p)
    (bc : b*((p:ℝ)+(j+1)) = p-(p:ℝ)/k*(j+1))
    (cc : c*((p:ℝ)+(p:ℝ)/k*(j+1)) = p-(j+1:ℝ)) :
    Factor ((p:ℝ)/k) b c ((j+1:ℕ):ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (p:ℝ)+1 ≤ k := by exact_mod_cast hk
  have hp0 : (0:ℝ) < p := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have hs : ((p:ℝ)/k)*k = p := div_mul_cancel₀ _ hk0.ne'
  have hx : (0:ℝ) < (p:ℝ)/k := div_pos hp0 hk0
  have hv : ((j+1:ℝ)/p)*p = j+1 := div_mul_cancel₀ _ hp0.ne'
  apply make_factor hx ((div_lt_iff₀ hk0).mpr (by linarith))
    (div_pos (by positivity : (0:ℝ)<j+1) hp0)
    ((div_le_iff₀ hp0).mpr (by rw [one_mul];exact_mod_cast hj)) hp'
  · linarith only [hs,mul_le_mul_of_nonneg_left hk' hx.le]
  · push_cast;exact hv.symm
  · apply mul_right_cancel₀ hp0.ne'
    linarith only [bc,congrArg (fun z : ℝ => z*b) hv,congrArg (fun z : ℝ => z*((p:ℝ)/k)) hv]
  · apply mul_right_cancel₀ hp0.ne'
    linarith only [cc,hv,congrArg (fun z : ℝ => z*((p:ℝ)/k)*c) hv]

end CrossUniform.Numeric
