module

public import BollobasScott.RankFourFull.RowsChecked
public import BollobasScott.RankFourFull.PriceIdentities

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {x : ℝ} {h j k : ℕ} {S : ℝ}

@[simp] lemma EQ (x : ℝ) (h : ℕ) (S : ℤ) : E x (Q h S) = rowQ h S := by
  norm_num [Q,rowQ]
  ring

@[simp] lemma EZ (x : ℝ) (j k : ℕ) : E x (Z j k) = slope j k := by
  norm_num [Z,slope]
  ring

@[simp] lemma ET (x : ℝ) (h j k : ℕ) (S : ℤ) : E x (T h j k S) = penalty h j k S := by
  simp [T,penalty,apply_ite (E x)]

theorem multi_nonneg (row : smallRow h S) (lo : 2 ≤ j) (hi : j+h ≤ 4)
    (hk : k ≤ 1) (p : 0 ≤ x) (hx : |x| < 1) :
    rowMean h S x (ordinaryCost j k) ≤
      1+premium x+(rowQ h S-slope j k*S*tilt x-penalty h j k S*tilt x^2) := by
  obtain ⟨z,rfl,ok⟩ := rows_checked row lo hi
  unfold checked at ok
  have good := Bool.and_eq_true _ _ |>.mp ok
  have both := (Bool.and_eq_true _ _).mp good.1
  obtain ⟨b,i,g,f⟩ := branch p hx
  have test : pass (multi h j k z) = true := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact both.1
    · exact both.2
  have chk := pass_sound i test
  have l : (E x (den b)-E x (num b))^k = E x (den b)^k * (1-fast x)^k := by
    rw [← mul_pow,f,mul_sub,mul_one]
  have r : (E x (den b)+E x (num b))^k = E x (den b)^k * (1+fast x)^k := by
    rw [← mul_pow,f,mul_add,mul_one]
  simp only [multi,ES,EA,EM,EK,EP,EU,ER,EQ,EZ,ET,EW hx,EB hx,EPr hx,
    Int.cast_one,Int.cast_ofNat,l,r] at chk
  apply le_of_mul_le_mul_left _ (mul_pos (Dpos hx) (pow_pos g k))
  rw [rowMean,ordinaryCost,ordinaryCost,slow_neg,fast_neg,sub_neg_eq_add,sub_neg_eq_add]
  linarith only [chk]

lemma small_neg (row : smallRow h S) : smallRow h (-S) := by
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> norm_num [smallRow]

lemma row_neg (h : ℕ) (S x : ℝ) (f : ℝ → ℝ) :
    rowMean h (-S) (-x) f = rowMean h S x f := by
  unfold rowMean rowQ
  rw [neg_neg,neg_sq]
  ring

theorem multi_all (h j k : ℕ) (S x : ℝ) (row : smallRow h S)
    (lo : 2 ≤ j) (hi : j+h ≤ 4) (hk : k ≤ 1) (hx : |x| < 1) :
    rowMean h S x (ordinaryCost j k) ≤
      1+premium x+(rowQ h S-slope j k*S*tilt x-penalty h j k S*tilt x^2) := by
  rcases le_total 0 x with p|p
  · exact multi_nonneg row lo hi hk p hx
  have a := multi_nonneg (small_neg row) lo hi hk (neg_nonneg.mpr p) (by rwa [abs_neg])
  rw [row_neg,premium_even,tilt_neg,neg_sq] at a
  simpa [rowQ,penalty] using a

end
end BollobasScott.RankFour.Full.Cert
