module

public import CrossBiased.Slope

@[expose] public section

open Real Filter Topology
namespace CrossBiased

theorem fair_drop {m i : ℕ} (lo : m/2 ≤ i) (hi : i ≤ m) :
    (m:ℝ)*(bin m (1/2) (m/2) - bin m (1/2) i) ≤
      (2*(i:ℝ)-m)^2*bin m (1/2) (m/2) := by
  induction i,lo using Nat.le_induction with
  | base => rw [sub_self,mul_zero]; exact mul_nonneg (sq_nonneg _) (fair_nonneg ..)
  | succ i h ih =>
    have le : i ≤ m := by omega
    have e := bin_step (1/2) le
    have hn : 0 ≤ 2*(i:ℝ)+1-m := sub_nonneg.mpr (by exact_mod_cast (show m ≤ 2*i+1 by omega))
    have a := mul_le_mul_of_nonneg_left (fair_central_max le) hn
    have d : 0 ≤ bin m (1/2) i - bin m (1/2) (i+1) := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < (i:ℝ)+1 by positivity)
      linarith only [e,mul_nonneg hn (fair_nonneg m i)]
    have u := mul_nonneg (show 0 ≤ 2*(i:ℝ)+2-m by linarith) d
    push_cast
    linarith only [ih le,u,e,a,mul_nonneg hn (fair_nonneg m (m/2))]

theorem tilted_factor {m i : ℕ} (lo : m ≤ 2*i) (hi : i ≤ m) (x : ℝ) :
    bin m x i = bin m (1/2) i * (1-(1-2*x)^2)^(m-i) * (2*x)^(2*i-m) := by
  rw [fair_bin _ _ hi,bin,atom,show 1-(1-2*x)^2 = 2*(1-x)*(2*x) by ring,
    mul_pow, mul_pow, mul_pow, ← mul_assoc]
  have ha : m-i+(2*i-m) = i := by omega
  have hb : m-i+(m-i)+(2*i-m) = m := by omega
  field_simp
  rw [show (2:ℝ)^m = 2^(m-i)*2^(m-i)*2^(2*i-m) by rw [←pow_add,←pow_add,hb],
    show x^i = x^(m-i)*x^(2*i-m) by rw [←pow_add,ha]]
  ring

theorem tilted_drop {m i : ℕ} (lo : m ≤ 2*i) (hi : i ≤ m) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    0 ≤ bin m (1/2) i - bin m x i ∧
    bin m (1/2) i - bin m x i ≤
      bin m (1/2) i * (m*(1-2*x)^2+(2*(i:ℝ)-m)*(1-2*x)) := by
  rw [tilted_factor lo hi x]
  have ha : 0 ≤ 1-(1-2*x)^2 := by nlinarith
  have a := pow_le_one₀ ha (sub_le_self _ (sq_nonneg _)) (n := m-i)
  have b := pow_le_one₀ (show 0 ≤ 2*x by positivity) (by linarith) (n := 2*i-m)
  have c := one_add_mul_le_pow (show -2 ≤ -((1-2*x)^2) by linarith) (m-i)
  have d := one_add_mul_le_pow (show -2 ≤ -(1-2*x) by linarith) (2*i-m)
  rw [show 1 + -(1-2*x) = 2*x by ring,Nat.cast_sub lo] at d
  rw [←sub_eq_add_neg,Nat.cast_sub hi] at c
  push_cast at d
  rw [mul_assoc,show ∀ a b : ℝ, a - a*b = a*(1-b) from fun a b => by ring]
  constructor
  · exact mul_nonneg (fair_nonneg ..) (sub_nonneg.mpr (mul_le_one₀ a (by positivity) b))
  · apply mul_le_mul_of_nonneg_left _ (fair_nonneg ..)
    nlinarith only [c,d,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg (1-2*x))]

theorem near_bound {m i : ℕ} (lo : m ≤ 2*i) (hi : i ≤ m) {x K : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hu : m*(1-2*x) ≤ K) (hd : 2*(i:ℝ)-m ≤ K) :
    0 ≤ (m:ℝ)*(bin m (1/2) (m/2)-bin m x i) ∧
    (m:ℝ)*(bin m (1/2) (m/2)-bin m x i) ≤ 3*K^2*bin m (1/2) (m/2) := by
  have d := tilted_drop lo hi hx hx'
  have f := fair_drop (show m/2 ≤ i by omega) hi
  have hn := fair_central_max hi
  have ho : 0 ≤ 2*(i:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast lo)
  have hp : 0 ≤ 1-2*x := by linarith
  have hm : 0 ≤ (m:ℝ)*(1-2*x) := by positivity
  refine ⟨mul_nonneg (by positivity) (by linarith [d.1]),?_⟩
  have e := mul_le_mul_of_nonneg_left d.2 (Nat.cast_nonneg (α := ℝ) m)
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ho hd 2) (fair_nonneg m (m/2))
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hu 2) (fair_nonneg m i)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul hd hu hm (ho.trans hd)) (fair_nonneg m i)
  linarith only [a,b,c,e,f,mul_le_mul_of_nonneg_left hn (sq_nonneg K)]

theorem central_limit :
    Tendsto (fun m : ℕ => √(m:ℝ)*bin m (1/2) (m/2)) atTop (𝓝 (√(2/π))) := by
  have h : Tendsto (fun m : ℕ => (2/π)/(1+2/(m:ℝ))) atTop (𝓝 (2/π)) := by
    simpa using! (tendsto_const_nhds (x := (2:ℝ)/π)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop 2)) (by norm_num)
  have h' : Tendsto (fun m : ℕ => (m:ℝ)*bin m (1/2) (m/2)^2) atTop (𝓝 (2/π)) := by
    refine h.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall fun m => (central_envelope m).1)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    convert (central_envelope m).2 using 1
    field_simp
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (fair_nonneg ..)] using h'.sqrt

theorem central_vanish :
    Tendsto (fun m : ℕ => bin m (1/2) (m/2)) atTop (𝓝 0) := by
  refine (central_limit.div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply]
  field_simp
end CrossBiased
