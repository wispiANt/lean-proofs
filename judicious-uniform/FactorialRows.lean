module

public import FactorialCap

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

lemma ord_cap {Y : ℝ} (hf : 0 ≤ Y) (hv : v ∈ Ioo (0:ℝ) 1) (hi : i < r-1) (hz : eta P.clock v ≤ 1)
    (hx : (r:ℝ)*eta P.clock v ≤ 5)
    (hb : ∀ x ∈ Icc 0 (eta P.clock v), Large.prob (r-1-1) i x ≤ Y) :
    ((r-1-1).choose i:ℝ)*P.ord i v ≤ 6*Y := by
  let z := eta P.clock v
  have h0 : 0 ≤ z := P.en hv
  have h1 : 0 ≤ 1-z := sub_nonneg.mpr hz
  have ht := Large.primitive_bound (d := 1) (n := r-1) (by omega) (by omega : 1+i ≤ r-1) h0 hb
  simp only [show 1+i-1 = i by omega,pow_one,Nat.cast_one,div_one] at ht
  have hm := hb z ⟨h0,le_rfl⟩
  have ht0 : 0 ≤ primitive (r-1) i z := by
    simpa [primitive] using Large.primitive_mono (r-1) i (by simp : (0:ℝ) ∈ Icc 0 1)
      ⟨h0,hz⟩ h0
  have ht1 : P.A v*(1-z-slope a w v) ≤ 1 := by
    apply le_trans _ (P.a_le hv)
    exact mul_le_of_le_one_right (P.an hv) (by linarith [(P.sn v).1])
  simp only [ord,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,mul_add,
    show r-1-i-1 = r-1-1-i by omega]
  apply max_le (by positivity)
  rw [show 6*Y = Y + 5*Y by ring]
  apply add_le_add
  · apply le_trans _ hm
    unfold Large.prob z at *
    linear_combination (↑((r-1-1).choose i):ℝ)*eta P.clock v^i*
      (1-eta P.clock v)^(r-1-1-i)*ht1
  · have h := mul_le_mul (P.signed_le hv) ht (by positivity) (by positivity)
    unfold z at *
    linarith only [h,mul_le_mul_of_nonneg_right hx hf]

lemma fac_ord (hv : v ∈ Ioo (0:ℝ) 1) (hi : i < r-1) (hz : eta P.clock v ≤ 1)
    (hx : (r:ℝ)*eta P.clock v ≤ 5) :
    ((r-1-1).choose i:ℝ)*P.ord i v ≤ 6*fac i := by
  let z := eta P.clock v
  have h0 : 0 ≤ z := P.en hv
  have h1 : 0 ≤ 1-z := sub_nonneg.mpr hz
  have hb (x : ℝ) (h : x ∈ Icc 0 z) : Large.prob (r-1-1) i x ≤ fac i :=
    fac_prob ⟨h.1,h.2.trans hz⟩ ((mul_le_mul
      (Nat.cast_le.mpr (show r-1-1 ≤ r by omega)) h.2 h.1 (by positivity)).trans hx)
  exact P.ord_cap (fac_pos i).le hv hi hz hx hb

lemma extra_cap {Y : ℝ} (hf : 0 ≤ Y) (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p)
    (hr : R p ∈ Icc (0:ℝ) 3072) (hz : eta P.clock v ≤ 1)
    (hm : Large.prob (r-1-1) i (eta P.clock v) ≤ Y) :
    ((r-1-1).choose i:ℝ)*P.extra R i p v ≤ 6146*Y := by
  rcases le_total v a with g|g
  · rw [P.no_extra R g,mul_zero]; positivity
  have he := P.en hv
  have hy := sub_nonneg.mpr hz
  have hq := sub_pos.mpr hv.2
  have ht := P.toSplit.tilt_ge r hv g
  have ht' := P.toSplit.tilt_ge r hp (g.trans h)
  have hH : Large.tilt0 r a b p / Large.tilt0 r a b v ≤ 2 :=
    (div_le_self (by linarith) ht).trans ((P.toSplit.tilt_le r hp).trans P.hi)
  have hQ := pow_le_one₀ (div_pos (sub_pos.mpr hp.2) hq).le
    ((div_le_one hq).mpr (sub_le_sub_left h _)) (n := i+1)
  have hz' := pow_le_pow_left₀ (P.en hp) (P.ea (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) h) i
  have hF : P.future i p v ≤ 2*eta P.clock v^i := by
    rw [P.future_right hv g hp h]
    have := sub_pos.mpr hp.2
    exact mul_le_mul ((mul_le_mul hH hQ (by positivity) (by norm_num)).trans_eq (mul_one _))
      hz' (pow_nonneg (P.en hp) _) (by norm_num)
  have hfee : P.fee R i p v ∈ Icc (0:ℝ) 3073 := by
    unfold fee; split <;> constructor <;> linarith [hr.1,hr.2]
  have hh := mul_le_mul hF hfee.2 hfee.1 (by positivity)
  rw [extra,show r-1-i-1 = r-1-1-i by omega,mul_assoc (slope a w v * _)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_of_le_one_left (pow_nonneg hy _) (P.sn v).2) hh
    (show 0 ≤ P.future i p v * P.fee R i p v from by
      rw [P.future_right hv g hp h]
      have := P.en hp
      have := hfee.1
      have := sub_pos.mpr hp.2
      have hp0 : 0 < Large.tilt0 r a b p := by linarith
      have hv0 : 0 < Large.tilt0 r a b v := by linarith
      positivity) (by positivity)) (Nat.cast_nonneg _))
  unfold Large.prob at hm
  linarith only [hm]

lemma fac_extra (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p)
    (hr : R p ∈ Icc (0:ℝ) 3072) (hz : eta P.clock v ≤ 1)
    (hx : (r:ℝ)*eta P.clock v ≤ 5) (i : ℕ) :
    ((r-1-1).choose i:ℝ)*P.extra R i p v ≤ 6146*fac i := by
  have he := P.en hv
  have hm : Large.prob (r-1-1) i (eta P.clock v) ≤ fac i :=
    fac_prob ⟨he,hz⟩ ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show r-1-1 ≤ r by omega)) he).trans hx)
  exact P.extra_cap R (fac_pos i).le hv hp h hr hz hm

end AllColours.Bounded.Data
