module

public import BoundedReduction

@[expose] public section

open Set Finset TwoColours
noncomputable section
namespace AllColours.Bounded

def fac (i : ℕ) : ℝ := 5^i / i.factorial
lemma fac_pos (i : ℕ) : 0 < fac i := by
  have := Nat.factorial_pos i
  unfold fac; positivity

lemma fac_sum (n : ℕ) : ∑ i ∈ range n, fac (28+i) ≤ 1/1000000000 := by
  have step (k : ℕ) : fac (28+(k+1)) ≤ fac (28+k) / 5 := by
    rw [fac,fac,← Nat.add_assoc,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
    have := Nat.factorial_pos (28+k)
    field_simp
    norm_num
    linarith
  have aux (m : ℕ) : (∑ i ∈ range m, fac (28+i)) + 5/4*fac (28+m) ≤ 5/4*fac 28 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linarith [step m]
  have tiny : 5/4 * fac 28 ≤ 1/1000000000 := by norm_num [fac,Nat.factorial]
  linarith [aux n,fac_pos (28+n)]

lemma fac_prob {n i : ℕ} {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hx : n*z ≤ 5) :
    Large.prob n i z ≤ fac i := by
  have h := hz.1
  have h1 := sub_nonneg.mpr hz.2
  have hm := pow_le_one₀ h1 (sub_le_self 1 h) (n := n-i)
  rw [Large.prob]
  apply (mul_le_mul (mul_le_of_le_one_right (pow_nonneg h i) hm)
    (Nat.choose_le_pow_div i n) (by positivity) (by positivity)).trans
  rw [← mul_div_assoc,← mul_pow,mul_comm z]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _) (by positivity)

namespace Data
variable {r i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w)

lemma a_le (hv : v ∈ Ioo (0:ℝ) 1) : P.A v ≤ 1 :=
  (div_le_one (P.yp hv)).mpr (P.tilt hv)

lemma signed_eq (hv : v ∈ Ioo (0:ℝ) 1) (h : P.z ≤ v) :
    P.signed v = r*P.A v - (a/b-1)*((1-v)/b)^r*(1-v)*speed r a b d v := by
  have hy := P.yp hv
  have hb := P.hb
  have hq := sub_pos.mpr hv.2
  have hn := P.rank
  have he : (1-v)^(r-1)*(1-v) = (1-v)^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  simp only [signed,dY,ite_eq_right (not_lt.mpr h),potD,rawD,← P.y_eq hv,A,ratio,
    potential,rates,H,multiplier,div_pow]
  field_simp
  linear_combination b*(r:ℝ)*raw r a b d v*he

lemma signed_le (hv : v ∈ Ioo (0:ℝ) 1) : P.signed v ≤ r := by
  rcases lt_or_ge v P.z with h|h
  · simp [signed,dY,h]
  rw [P.signed_eq hv h]
  have := P.sp hv
  have := P.hb
  have ht : 0 ≤ a/b-1 := by linarith [P.lo]
  have hq := sub_pos.mpr hv.2
  exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (by positivity) (P.a_le hv))

end Data
end AllColours.Bounded
