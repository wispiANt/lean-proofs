module

public import BollobasScott.RankFourFull.RealMulti

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {x : ℝ} {h j : ℕ} {S : ℝ}

lemma Eadjust (h : ℕ) (z : ℤ) (x : ℝ) : E x (adjust h z) = rowAdjust h z x := by
  simp [adjust,rowAdjust,apply_ite (E x)]

lemma Esave₁ (x : ℝ) : E x save₁ = E x D * (295/1000) := by
  norm_num [save₁]
  ring

lemma Esave₂ (hx : |x| < 1) :
    E x save₂ = E x D * (313/1000-2/5*(premium x-16/5*tilt x^2)) := by
  norm_num [save₂,EPr hx]
  ring

lemma Esave₃ (hx : |x| < 1) :
    E x save₃ = E x D * (16/25+8*(2*tilt x^2/(16/25)-premium x)) := by
  norm_num [save₃,EPr hx]
  ring

lemma marked_row (h j : ℕ) (S : ℝ) (p : 0 ≤ x) (hx : |x| < 1) :
    rowMean h S x (markedCost j) =
      2*slow x*price (-x)*(1+fast x)^(j-2)*(1+rowQ h S-S) := by
  have a := (shift_bounds (t := x) ⟨p,(abs_lt.mp hx).2.le⟩).1
  rw [rowMean,markedCost,markedCost,slow_neg,fast_neg,neg_neg,sub_neg_eq_add,
    max_eq_left a,max_eq_right (neg_nonpos.mpr a)]
  ring

lemma one_credit {z : ℤ} {c : P} {v : ℝ}
    (p : 0 ≤ x) (hx : |x| < 1) (ec : E x c = E x D * v)
    (ok : pass (witness h j z c) = true) :
    v ≤ 1+premium x-rowMean h z x (markedCost j)+rowAdjust h z x := by
  obtain ⟨b,i,g,f⟩ := branch p hx
  have chk := pass_sound i ok
  have r : (E x (den b)+E x (num b))^(j-2) = E x (den b)^(j-2) * (1+fast x)^(j-2) := by
    rw [← mul_pow,f,mul_add,mul_one]
  simp only [witness,ES,EA,EM,EK,EP,ER,EQ,Eadjust,EB hx,EPr hx,ec,
    Int.cast_one,Int.cast_ofNat,r] at chk
  rw [marked_row h j _ p hx]
  apply le_of_mul_le_mul_left _ (mul_pos (Dpos hx) (pow_pos g (j-2)))
  linarith only [chk]

theorem witness_nonneg (row : smallRow h S) (lo : 2 ≤ j) (hi : j+h ≤ 4)
    (p : 0 ≤ x) (hx : |x| < 1) :
    saving (tilt x^2) (premium x) ≤
      1+premium x-rowMean h S x (markedCost j)+rowAdjust h S x := by
  obtain ⟨z,rfl,ok⟩ := rows_checked row lo hi
  unfold checked at ok
  have a := ((Bool.and_eq_true _ _).mp ok).2
  unfold allSavings at a
  have b := (Bool.and_eq_true _ _).mp a
  have l := (Bool.and_eq_true _ _).mp b.1
  exact max_le (one_credit p hx (Esave₁ x) l.1) (max_le
    (one_credit p hx (Esave₂ hx) l.2) (one_credit p hx (Esave₃ hx) b.2))

theorem witness_all (h j : ℕ) (S x : ℝ) (row : smallRow h S)
    (lo : 2 ≤ j) (hi : j+h ≤ 4) (hx : |x| < 1) :
    saving (tilt x^2) (premium x) ≤
      1+premium x-rowMean h S x (markedCost j)+rowAdjust h S x := by
  rcases le_total 0 x with p|p
  · exact witness_nonneg row lo hi p hx
  have a := witness_nonneg (small_neg row) lo hi (neg_nonneg.mpr p) (by rwa [abs_neg])
  rw [row_neg,premium_even,tilt_neg,neg_sq] at a
  simpa [rowAdjust,rowQ,tilt_neg] using a

theorem verified : ScalarChecks :=
  ⟨low,fast_bound,multi_all,witness_all⟩

end
end BollobasScott.RankFour.Full.Cert
