module

public import OrdinaryDiversity.LeafSpectral

@[expose] public section

open Finset
namespace FranklWang.Replay

variable {n i k t : ℕ}
noncomputable section
def wFirst (n k : ℕ) := ((n-2:ℕ):ℝ)/(k-1:ℕ)
def wThird (n k : ℕ) := ((n-4:ℕ):ℝ)/(n-k-2:ℕ)
def wFactor (n k t : ℕ) :=
  wFirst n k * (((t*(n-k):ℕ):ℝ)/(k*(n-t):ℕ))
end

theorem ratio2_inv (n k : ℕ) : ratio2 n k = (fallRatio n k 2)⁻¹ := by
  have h (i : ℕ) : i.descFactorial 2 = f2 i := by
    simp [Nat.descFactorial,f2,mul_comm]
  simp only [ratio2,fallRatio,h,inv_div]

theorem signed_quot (n k t i : ℕ) :
    signedRatio n k i / signedRatio n t i = fallRatio n k i / fallRatio n t i := by
  unfold signedRatio
  exact mul_div_mul_left _ _ (by simp)

theorem signed_abs (n k i : ℕ) : |signedRatio n k i| = fallRatio n k i := by
  unfold signedRatio
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg]
  unfold fallRatio
  positivity

theorem fallRatio_one (n k : ℕ) :
    fallRatio n k 1 = (k:ℝ)/(n-k:ℕ) := by simp [fallRatio]

theorem weight_one (hk : 4 ≤ k) (hn : 2*k ≤ n) :
    1-ratio2 n k*signedRatio n k 1 = wFirst n k := by
  have hp := fallRatio_pos (show 1 ≤ k by omega) hn
  have hp' : (0:ℝ) < (k-1:ℕ) := Nat.cast_pos.mpr (by omega)
  have g : (((n-2:ℕ):ℝ)) = (k-1:ℕ)+(↑(n-k-1:ℕ):ℝ) := by
    exact_mod_cast (show n-2 = k-1+(n-k-1) by omega)
  have hd : (0:ℝ) < (n-k-1:ℕ) := Nat.cast_pos.mpr (by omega)
  rw [wFirst,g,ratio2_inv,show (2:ℕ) = 1+1 by rfl,fallRatio_step,signedRatio,pow_one]
  field_simp
  ring

theorem weight_two (hk : 4 ≤ k) (hn : 2*k ≤ n) :
    1-ratio2 n k*signedRatio n k 2 = 0 := by
  rw [ratio2_inv,signedRatio,neg_one_sq,one_mul,inv_mul_cancel₀
    (fallRatio_pos (show 2 ≤ k by omega) hn).ne',sub_self]

theorem weight_three (hk : 4 ≤ k) (hn : 2*k ≤ n) :
    1+ratio2 n k*fallRatio n k 3 = wThird n k := by
  have hp := fallRatio_pos (show 2 ≤ k by omega) hn
  have hd : (0:ℝ) < (n-k-2:ℕ) := Nat.cast_pos.mpr (by omega)
  have g : (((n-4:ℕ):ℝ)) = (k-2:ℕ)+(↑(n-k-2:ℕ):ℝ) := by
    exact_mod_cast (show n-4 = k-2+(n-k-2) by omega)
  rw [wThird,g,ratio2_inv,show (3:ℕ) = 2+1 by rfl,fallRatio_step n k 2]
  field_simp
  ring

theorem weight_four (hk : 4 ≤ k) (hn : 2*k < n) :
    0 < 1-ratio2 n k*fallRatio n k 4 := by
  have h := fallRatio_anti (show 3 ≤ 4 by decide) hk hn.le
  have h2 := fallRatio_pos (show 2 ≤ k by omega) hn.le
  have h3 : fallRatio n k 3 < fallRatio n k 2 := by
    rw [show (3:ℕ) = 2+1 by rfl,fallRatio_step]
    exact mul_lt_of_lt_one_left h2 ((div_lt_one (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (show k-2 < n-k-2 by omega)))
  rw [ratio2_inv,← div_eq_inv_mul]
  exact sub_pos.mpr ((div_lt_one h2).mpr (h.trans_lt h3))

theorem cost_first (hk : 4 ≤ k) (hkt : k ≤ t) (ht : 2*t ≤ n) :
    wFactor n k t * (signedRatio n k 1 / signedRatio n t 1) =
    1-ratio2 n k*signedRatio n k 1 := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha : (0:ℝ) < (n-k:ℕ) := Nat.cast_pos.mpr (by omega)
  have hb : (0:ℝ) < (n-t:ℕ) := Nat.cast_pos.mpr (by omega)
  rw [weight_one hk (by omega),signed_quot,fallRatio_one,fallRatio_one,wFactor]
  simp only [Nat.cast_mul]
  field_simp

private theorem multiplier (hk : 4 ≤ k) (hkt : k ≤ t) (ht : 2*t ≤ n)
    (hi : 3 ≤ i) (hi' : i ≤ k) :
    (1-ratio2 n t*signedRatio n t i)^2 ≤ wThird n t ^ 2 := by
  have p : 0 ≤ ratio2 n t := by unfold ratio2; positivity
  have q : |signedRatio n t i| ≤ fallRatio n t 3 := by
    rw [signed_abs]
    exact fallRatio_anti hi (hi'.trans hkt) ht
  rw [← weight_three (hk.trans hkt) ht,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul,abs_of_nonneg p]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left q p)

theorem spectral_expansion (n k t : ℕ) :
    spectralSq n k t =
    max (fallRatio n k 3 / fallRatio n t 3 / (1+ratio2 n k*fallRatio n k 3))
        (fallRatio n k 4 / fallRatio n t 4 / (1-ratio2 n k*fallRatio n k 4)) *
        wThird n t^2 := by
  have h3 (i : ℕ) : i.descFactorial 3 = f3 i := by
    simp only [Nat.descFactorial,f3,f2,Nat.sub_zero]
    ring
  have h4 (i : ℕ) : i.descFactorial 4 = f4 i := by
    rw [show (4:ℕ) = 3+1 by rfl,Nat.descFactorial_succ,h3,f4,mul_comm]
  simp only [spectralSq,fallRatio,h3,h4,wThird,div_div_eq_mul_div,div_mul_eq_mul_div]
  congr 2 <;> ring

theorem spectral_nonneg (n k t : ℕ) : 0 ≤ spectralSq n k t := by
  rw [spectral_expansion]
  apply mul_nonneg _ (sq_nonneg _)
  apply le_trans _ (le_max_left _ _)
  unfold fallRatio ratio2
  positivity

private theorem multiplier_cost {u v a b E C : ℝ}
    (hu : u ≤ C) (hv : 0 ≤ v) (hv' : v ≤ a)
    (hb : 0 < b) (hc : 0 ≤ C) (he : a/b*C ≤ E) :
    u*v ≤ E*b := by
  have g := mul_le_mul hu hv' hv hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at he
  rw [mul_comm C] at g
  exact g.trans he

theorem weight_pos (hk : 4 ≤ k) (hn : 2*k < n) (hi : 1 ≤ i) (hi' : i ≤ k) :
    0 ≤ 1-ratio2 n k*signedRatio n k i := by
  by_cases h : i = 1
  · rw [h,weight_one hk hn.le,wFirst]
    positivity
  have u := (le_abs_self (signedRatio n k i)).trans
    ((signed_abs n k i).le.trans (fallRatio_anti (by omega : 2 ≤ i) hi' hn.le))
  have p := fallRatio_pos (show 2 ≤ k by omega) hn.le
  rw [ratio2_inv,← div_eq_inv_mul]
  exact sub_nonneg.mpr ((div_le_one p).mpr u)

theorem weight_tail (hk : 4 ≤ k) (hn : 2*k < n) (hkt : k ≤ t) (ht : 2*t ≤ n)
    (hi : 2 ≤ i) (hi' : i ≤ k) :
    (1-ratio2 n t*signedRatio n t i)^2 * (signedRatio n k i/signedRatio n t i) ≤
    spectralSq n k t * (1-ratio2 n k*signedRatio n k i) := by
  by_cases he : i = 2
  · rw [he,weight_two hk hn.le,weight_two (hk.trans hkt) ht]
    simp
  have u := multiplier hk hkt ht (by omega : 3 ≤ i) hi'
  have v := div_nonneg (fallRatio_pos hi' hn.le).le (fallRatio_pos (hi'.trans hkt) ht).le
  rw [signed_quot,spectral_expansion]
  by_cases h : i = 3
  · have e : 1-ratio2 n k*signedRatio n k 3 = 1+ratio2 n k*fallRatio n k 3 := by
      unfold signedRatio; ring
    subst i
    rw [e]
    exact multiplier_cost u v le_rfl (by unfold ratio2 fallRatio; positivity)
      (sq_nonneg _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have g : signedRatio n k i ≤ fallRatio n k 4 :=
    (le_abs_self _).trans ((signed_abs _ _ _).le.trans (fallRatio_anti (by omega) hi' hn.le))
  have p : 0 ≤ ratio2 n k := by unfold ratio2; positivity
  have C := multiplier_cost u v (crossRatio_anti (by omega : 4 ≤ i) hi' hkt ht)
    (weight_four hk hn) (sq_nonneg _)
    (mul_le_mul_of_nonneg_right (le_max_right (fallRatio n k 3 / fallRatio n t 3 /
      (1+ratio2 n k*fallRatio n k 3)) _) (sq_nonneg _))
  apply C.trans
  apply mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left g p) _)
  rw [← spectral_expansion]
  exact spectral_nonneg n k t

theorem weights (hk : 4 ≤ k) (hn : 2*k < n) (hkt : k ≤ t) (ht : 2*t ≤ n) :
    Weights (Icc 1 k) (signedRatio n k) (signedRatio n t)
      (ratio2 n k) (ratio2 n t) (spectralSq n k t) (wFactor n k t) (wFirst n t) where
  pos _ hi := weight_pos hk hn (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  first := by unfold wFactor wFirst; positivity
  cost := cost_first hk hkt ht
  target := (weight_one (hk.trans hkt) ht).symm
  tail i hi h := weight_tail hk hn hkt ht (by have := (mem_Icc.mp hi).1; omega)
    (mem_Icc.mp hi).2

variable {a b H low : ℝ} {f g c : ℕ → ℝ}

theorem rate_of_slices (hk : 4 ≤ k) (hn : 2*k < n) (hkt : k ≤ t) (ht : 2*t ≤ n)
    (hl : 0 < low) (ha : low ≤ a) (den : 0 < rateDen n k t)
    (D : SliceData (Icc 1 k) f g c (signedRatio n k) (signedRatio n t)
      a b (ratio2 n k) (ratio2 n t) (1-prob n t) H) : realRate n k t low ≤ H := by
  have e : rateDen n k t = 2*(1-prob n t)*(wFirst n t -
      Real.sqrt (wFactor n k t*spectralSq n k t)) := by
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    change ((2*(n-t):ℕ):ℝ)/n * (wFirst n t - Real.sqrt (wFactor n k t*spectralSq n k t)) = _
    congr 1
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : t ≤ n),prob]
    field_simp
  rw [e] at den
  unfold realRate
  rw [e]
  exact D.lower (weights hk hn hkt ht) hl ha (spectral_nonneg n k t) den

end FranklWang.Replay
