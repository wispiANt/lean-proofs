module
public import Multipartite.Parameters
@[expose] public section
namespace Gap.Construction.Block
open Real Filter
noncomputable section


theorem geometric {x ε : ℝ} (hx : 0 ≤ x) (h : x < 1) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, C*x^j < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hx h).const_mul C
  rw [mul_zero] at ht
  exact ht.eventually_lt_const he

theorem fast {x C : ℝ} (hx : 1 < x) (hc : 0 < C) :
    ∀ᶠ j : ℕ in atTop, C^j * exp (-(x^j)) < 1/2 := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hx).const_mul (log C + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos,eventually_ge_atTop 2] with j hj hj'
  have hx' : 0 < x := by linarith
  simp only [pow_one, ← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < x^j),one_mul] at hj
  have h₂ : (2:ℝ) ≤ j := by exact_mod_cast hj'
  rw [← exp_log (pow_pos hc j),log_pow,← exp_add]
  refine (exp_lt_exp.mpr (show (j:ℝ)*log C + -(x^j) < -2 by linarith)).trans_le ?_
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])

variable (b : Block)
def base : ℝ := 2 * 2^b.P * (b.N:ℝ)
def words (j : ℕ) := count (2^j) (b.P*j) (b.m*j) (b.N^j)
def vol : ℝ := 2^(b.P*(b.Q*b.Q))

theorem base_ge : 1 ≤ b.base := by
  have hN : (1 : ℝ) ≤ b.N := by exact_mod_cast b.hN
  have h₁ : (1:ℝ) ≤ 2^b.P := one_le_pow₀ (by norm_num)
  unfold base
  exact one_le_mul_of_one_le_of_one_le (by linarith) hN

theorem count_le (j : ℕ) : (b.words j : ℝ) ≤ b.base^j := by
  unfold words count base
  push_cast
  rw [mul_pow,mul_pow,← pow_mul]
  have h : ((b.P*j).choose (b.m*j) : ℝ) ≤ (2:ℝ)^(b.P*j) := by
    exact_mod_cast Nat.choose_le_two_pow (b.P*j) (b.m*j)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem words_le (j : ℕ) : ((b.words j + b.Q : ℕ) : ℝ) ≤ (1+b.Q : ℝ)*b.base^j := by
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add (b.count_le j) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ b.base_ge))

theorem pairs_le (j : ℕ) :
    ((b.words j + b.words j * (b.words j + b.Q) : ℕ) : ℝ) ≤ (2+b.Q : ℝ)*(b.base^2)^j := by
  have h := mul_le_mul (b.count_le j) (b.words_le j) (by positivity)
    (pow_nonneg (zero_le_one.trans b.base_ge) j)
  rw [Nat.cast_add,Nat.cast_mul]
  refine (add_le_add (b.count_le j) h).trans ?_
  have hu := one_le_pow₀ (n := j) b.base_ge
  rw [← pow_mul,mul_comm 2 j,pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hu (zero_le_one.trans hu)]

theorem vol_eq (j : ℕ) : (subsets (b.P*j) b.Q : ℝ) = b.vol^j := by
  unfold subsets vol
  push_cast
  rw [← pow_mul]
  congr 1
  ring

theorem samples :
    ∀ᶠ j : ℕ in atTop,
    (((2^j) * (b.P*j).choose (b.m*j) * subsets (b.P*j) b.Q : ℕ) : ℝ) *
      exp (-((b.N^j : ℕ) * b.e^(b.P*j))) +
      subsets (b.P*j) b.Q * ((b.words j : ℝ)^b.L * (b.p^j)^b.L) < 1 := by
  have hp : 0 < b.p := (exp_pos _).trans_le b.rare
  have hv : 0 < b.vol := by unfold vol; positivity
  have hb : 0 ≤ b.base := zero_le_one.trans b.base_ge
  filter_upwards [fast b.avoid (by positivity : 0 < 2*2^b.P*b.vol),
    geometric (by positivity : 0 ≤ b.vol*(b.base*b.p)^b.L) b.sparse 1
      (by norm_num : (0:ℝ) < 1/2)] with j h₁ h₂
  rw [one_mul] at h₂
  refine lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt ?_ h₁) (lt_of_le_of_lt ?_ h₂))
    (by norm_num)
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,b.vol_eq,
      Nat.cast_pow,pow_mul b.e,← mul_pow,mul_pow (2*2^b.P : ℝ),mul_pow (2:ℝ),← pow_mul]
    have h : ((b.P*j).choose (b.m*j) : ℝ) ≤ (2:ℝ)^(b.P*j) := by
      exact_mod_cast Nat.choose_le_two_pow (b.P*j) (b.m*j)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) (exp_pos _).le
  · rw [b.vol_eq,mul_pow b.vol,← mul_pow,← pow_mul (b.base*b.p),mul_comm b.L j,
      pow_mul (b.base*b.p),mul_pow b.base]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (b.count_le j) (by positivity)) _) (by positivity)

theorem packing :
    ∀ᶠ j : ℕ in atTop, ((b.words j + b.Q : ℕ) : ℝ) *
        ((2:ℝ)^(b.B*j) * exp (-(b.u^2*((b.t:ℝ)*(b.a*j : ℕ)))/2)) +
      ((b.words j + b.words j * (b.words j + b.Q) : ℕ) : ℝ) *
        ((2:ℝ)^(b.B*j) * exp (-(b.R*j))) < 1 := by
  have hb := zero_le_one.trans b.base_ge
  filter_upwards [geometric (by positivity : 0 ≤ b.base * 2^b.B *
      exp (-(b.u^2*((b.t:ℝ)*b.a))/2)) b.overload (1+b.Q) (by norm_num : (0:ℝ) < 1/2),
    geometric (by positivity : 0 ≤ b.base^2 * 2^b.B * exp (-b.R))
      b.deletion (2+b.Q) (by norm_num : (0:ℝ) < 1/2)] with j h₁ h₂
  refine lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt ?_ h₁) (lt_of_le_of_lt ?_ h₂))
    (by norm_num)
  · refine (mul_le_mul_of_nonneg_right (b.words_le j) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,show -(b.u^2*((b.t:ℝ)*(b.a*(j:ℝ))))/2 =
      (j:ℝ)*(-(b.u^2*((b.t:ℝ)*b.a))/2) by ring, exp_nat_mul,
      pow_mul, mul_pow, mul_pow]
    ring
  · refine (mul_le_mul_of_nonneg_right (b.pairs_le j) (by positivity)).trans_eq ?_
    rw [show -(b.R*(j:ℝ)) = (j:ℝ)*(-b.R) by ring,exp_nat_mul,
      pow_mul, mul_pow, mul_pow]
    ring

theorem round_bound :
    ∀ᶠ j : ℕ in atTop, (((b.n*j : ℕ) : ℝ) / b.τ) / (b.g*j : ℕ) +
      ((b.words j + b.Q : ℕ) : ℝ) *
      (2^(b.B*j) * (((b.T : ℝ)+1) * exp (-(b.η^2*b.h)/2))^(b.a*j+1)) < 1 := by
  let A := ((b.T : ℝ)+1) * exp (-(b.η^2*b.h)/2)
  have ha : 0 < A := by unfold A; positivity
  have hb := zero_le_one.trans b.base_ge
  filter_upwards [eventually_gt_atTop 0, geometric
    (by positivity : 0 ≤ b.base * 2^b.B * A^b.a) b.round ((1+b.Q)*A)
    (sub_pos.mpr b.ratio)] with j hj h
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_right_comm,mul_div_mul_right _ _ (by positivity)]
  rw [add_comm,← lt_sub_iff_add_lt]
  refine lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right (b.words_le j) (by positivity)) ?_) h
  change (1+(b.Q:ℝ))*b.base^j * (2^(b.B*j) * A^(b.a*j+1)) ≤ _
  rw [pow_succ,pow_mul,pow_mul,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem direction_bound (j : ℕ) (hj : 0 < j) :
    ((2^j : ℕ):ℝ) * exp (((b.P*j : ℕ):ℝ) / ((b.Q-1 : ℕ) : ℝ) *
      (exp b.z - 1) - b.z*(b.e*(b.m*j : ℕ)/4)) < 1 := by
  have h := pow_lt_one₀ (by positivity) b.dirs hj.ne'
  rw [mul_pow,← exp_nat_mul] at h
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul]
  convert h using 3
  ring

theorem rare_bound (j : ℕ) :
    exp ((2*(b.m*j : ℕ) : ℝ) / b.Q * (exp b.q - 1) - b.q*(b.e*(b.m*j : ℕ)/2)) ≤ b.p^j := by
  have h := pow_le_pow_left₀ (exp_pos _).le b.rare j
  rw [← exp_nat_mul] at h
  rw [Nat.cast_mul]
  convert h using 2
  ring

theorem loss_word (j : ℕ) (hj : 0 < j) :
    ((b.m*j * b.Q : ℕ) : ℝ) * (4*(b.a*j : ℕ) / ((b.B*j : ℕ) : ℝ)) *
      (exp b.v-1) - b.v*(b.e*(b.m*j : ℕ)*b.Q) ≤ -(b.R*j) := by
  have h := mul_le_mul_of_nonneg_right b.lossW (Nat.cast_nonneg (α := ℝ) j)
  push_cast at h ⊢
  rw [← mul_assoc 4,mul_div_mul_right _ _ (by positivity)]
  linarith

theorem loss_mark (j : ℕ) (hj : 0 < j) :
    ((b.s*j : ℕ) : ℝ) * (4*(b.a*j : ℕ) / ((b.B*j : ℕ) : ℝ)) *
      (exp b.v-1) - b.v*((b.s*j : ℕ)-((b.c*j : ℕ) : ℝ)) ≤ -(b.R*j) := by
  have h := mul_le_mul_of_nonneg_right b.lossM (Nat.cast_nonneg (α := ℝ) j)
  push_cast
  rw [← mul_assoc 4,mul_div_mul_right _ _ (by positivity)]
  linarith

theorem colors_pos : 0 < b.colors := by
  have := b.hB
  have := b.primeT.pos
  unfold colors
  positivity

theorem scale :
    ∀ᶠ j : ℕ in atTop, ∀ k r : ℕ, 2 ≤ k → k ≤ 2^j → b.colors*j ≤ r →
      ∃ G : Graph k r, G.Spanning ∧ b.n*j ≤ G.cost := by
  let : Fact b.Q.Prime := ⟨b.primeQ⟩
  let : Fact b.T.Prime := ⟨b.primeT⟩
  filter_upwards [b.samples,b.packing,b.round_bound,eventually_ge_atTop 2]
    with j samples bucket hrnd hj
  intro k r hk hK hr
  have hj' : 0 < j := by omega
  have hr' : 2 ≤ r := hj.trans ((Nat.le_mul_of_pos_left j b.colors_pos).trans hr)
  have colors : b.B*j*b.T^2 + (b.P*j*b.Q)*3 ≤ r := by
    convert hr using 1
    unfold Block.colors
    ring
  refine numeric (N := b.N^j) (K := 2^j) (Q := b.Q) (T := b.T)
    (c := b.c*j) (g := b.g*j) (s := b.s*j) (a := b.a*j) (B := b.B*j)
    (P := b.P*j) (m := b.m*j) (p := b.p^j) (R := b.R*j)
    hk hr' (Nat.mul_pos b.hn hj') (Nat.mul_pos b.hc hj') b.slack
    (hK.trans (Nat.le_succ _)) colors (pow_pos b.hN _) (Nat.mul_le_mul_right j b.hm)
    (Nat.mul_pos b.hB hj') b.he b.he' b.hq ?_ ?_ ?_ ?_ ?_ b.hz
    (b.direction_bound j hj') b.hq' (b.rare_bound j) samples b.hu b.hu' b.hv ?_
    (b.loss_word j hj') (b.loss_mark j hj') bucket b.hτ b.hη b.hη' b.hτ'
    b.hh b.hh' (Nat.mul_pos b.hg hj') b.meanB hrnd
  · rw [Nat.cast_mul,Nat.cast_mul,b.floor,mul_assoc]
  · rw [Nat.cast_mul,Nat.cast_mul,b.floor,mul_assoc]
    linarith
  · push_cast
    linarith [mul_le_mul_of_nonneg_right b.hcut (Nat.cast_nonneg (α := ℝ) j)]
  · push_cast
    linarith [mul_le_mul_of_nonneg_right b.hmark (Nat.cast_nonneg (α := ℝ) j)]
  · push_cast
    linarith [mul_le_mul_of_nonneg_right b.hsize (Nat.cast_nonneg (α := ℝ) j)]
  · rw [Nat.mul_right_comm b.m j b.Q,Nat.cast_mul,Nat.cast_mul b.B,
      mul_div_mul_right _ _ (by positivity)]
    exact b.mean

end
end Gap.Construction.Block
