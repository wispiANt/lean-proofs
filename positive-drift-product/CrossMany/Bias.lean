module
public import CrossMany.Tilt
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Suffix
variable {m a k d L : ℕ} {X : PointSet m} {E : Family m}
def raised (L m d : ℕ) := 1-failure m d/(1+(L:ℝ)^6/m)
def baseRate (a m : ℕ) := (a:ℝ)/(m-1)
def fraction (L m d k : ℕ) := ((level L m d k:ℝ)-1)/(k-1)
local notation "K" => (L:ℝ)
local notation "ω₀" => failure m d
local notation "c" => slope L m d
local notation "z" => level L m d k
local notation "Q" => raised L m d
local notation "β" => baseRate a m
local notation "x" => fraction L m d k

namespace Params
variable (h : Params L m a d E)
include h
theorem mlarge : 2*K^2 ≤ m := by
  have k1 : 1 ≤ K := by linarith [h.big]
  have q := (pow_le_pow_right₀ k1 (by decide : 3 ≤ 8)).trans h.dim
  linarith [mul_le_mul_of_nonneg_right h.big (sq_nonneg K),sq_nonneg K]

theorem m2 : 2 ≤ (m:ℝ) := by nlinarith [h.mlarge,h.big]
theorem m1 : 0 < (m:ℝ)-1 := by linarith [h.m2]
theorem factor : K^6/m ≤ 1/K^2 := by
  have k0 := h.kp
  rw [div_le_div_iff₀ h.mp (by positivity)]
  linarith [h.dim]

theorem q_bounds : 0 < 1-Q ∧ 1-Q ≤ ω₀ ∧ c ≤ (1+3/K^2)*(1-Q) := by
  have k0 := h.kp
  have m0 := h.mp
  have w := h.op
  have f : 0 < 1+K^6/m := by positivity
  rw [raised,sub_sub_cancel]
  refine ⟨div_pos w f,div_le_self w.le (by simp; positivity),?_⟩
  rw [← mul_div_assoc,le_div_iff₀ f,slope]
  have u := h.factor
  have v : 1/K^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [h.big])
  have e : (1+1/K^2)*(1+K^6/m) ≤ 1+3/K^2 := by
    have r : 3/K^2 = 3*(1/K^2) := by ring
    nlinarith [show 0 ≤ K^6/m by positivity]
  linarith only [mul_le_mul_of_nonneg_right e w.le]

theorem q1 : Q < 1 := sub_pos.mp h.q_bounds.1
theorem q_lower : (d:ℝ)/m ≤ Q := by
  have u := h.q_bounds.2.1
  unfold failure at u
  linarith
theorem q_gap : (a:ℝ)/m+1/K ≤ Q := by
  apply le_trans _ h.q_lower
  rw [le_div_iff₀ h.mp,add_mul,div_mul_cancel₀ _ h.mp.ne',div_mul_eq_mul_div,one_mul]
  exact h.gap

theorem q_min : 1/K ≤ Q := (le_add_of_nonneg_left (by positivity)).trans h.q_gap
theorem q0 : 0 < Q := (one_div_pos.mpr h.kp).trans_le h.q_min

theorem base_gap : 99/(100*K) ≤ Q-β := by
  have m0 := h.mp
  have k0 := h.kp
  have mm := h.m1
  have am : (a:ℝ) ≤ m := by
    linarith [h.gap,(show (d:ℝ) < m by exact_mod_cast h.size),div_pos m0 k0]
  have v : β ≤ (a:ℝ)/m+1/(100*K) := by
    have u : (a:ℝ)/m ≤ 1 := (div_le_one m0).mpr am
    have g : 100*K ≤ (m:ℝ)-1 := by nlinarith [h.big,h.mlarge]
    apply le_trans (b := (a:ℝ)/m+1/((m:ℝ)-1))
    · rw [baseRate,div_le_iff₀ mm,add_mul,div_mul_cancel₀ _ mm.ne']
      linarith [div_mul_cancel₀ (a:ℝ) m0.ne']
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) g) _
  linarith [h.q_gap,show 99/(100*K) = 1/K-1/(100*K) by ring]

theorem base1 : β < 1 := by
  have k0 := h.kp
  linarith [h.base_gap,h.q1,show 0 < 99/(100*K) by positivity]

theorem base0 (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k) : 0 < β := by
  have u := (h.interior hx ha l).1
  have v := l.level_le
  apply div_pos _ h.m1
  exact_mod_cast (by omega : 0 < a)

theorem q_scale (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k) :
    Q/(1-Q)+1 ≤ 2*k := by
  have b : c ≤ 2*(1-Q) := by
    apply h.q_bounds.2.2.trans
    apply mul_le_mul_of_nonneg_right _ h.q_bounds.1.le
    have k0 := h.kp
    linarith [(div_le_one (by positivity : 0 < K^2)).mpr (by nlinarith [h.big] : 3 ≤ K^2)]
  have gl := (h.level_gap hx ha l).trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg k))
  rw [← le_sub_iff_add_le,div_le_iff₀ h.q_bounds.1]
  linarith

theorem near (long : L^3 ≤ k) : Q-x ≤ 6*(1-Q)/K^2 := by
  have k0 := h.kp
  have g : K^3 ≤ k := by exact_mod_cast long
  have v : K^2 ≤ (k:ℝ)-1 := by
    linarith [mul_le_mul_of_nonneg_right h.big (sq_nonneg K),
      show 1 ≤ K^2 by nlinarith [h.big]]
  have km : 0 < (k:ℝ)-1 := lt_of_lt_of_le (by positivity) v
  have e : 1-x ≤ c+c/K^2 := by
    have f : 0 < c := mul_pos (by positivity) h.op
    have w : c/((k:ℝ)-1) ≤ c/K^2 := div_le_div_of_nonneg_left f.le (by positivity) v
    apply le_trans (b := c+c/((k:ℝ)-1)) _ (add_le_add_right w _)
    rw [fraction,sub_le_comm,le_div_iff₀ km]
    have y : (1-c)*k ≤ (z:ℝ) := Nat.le_ceil _
    linarith [div_mul_cancel₀ c km.ne']
  have u : c ≤ 2*(1-Q) := by
    apply h.q_bounds.2.2.trans
    apply mul_le_mul_of_nonneg_right _ h.q_bounds.1.le
    linarith [(div_le_one (by positivity : 0 < K^2)).mpr (by nlinarith [h.big] : 3 ≤ K^2)]
  have w := div_le_div_of_nonneg_right u (sq_nonneg K)
  have b := h.q_bounds.2.2
  have y := div_pos h.q_bounds.1 (sq_pos_of_pos k0)
  simp only [div_eq_mul_inv] at e w b y ⊢
  linarith

theorem tilt_long (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k)
    (long : L^3 ≤ k) :
    tilt β Q (k-1) (z-1) ≤ exp (-(k:ℝ)/(4*K^2)) := by
  have k0 := h.kp
  obtain ⟨zi,zk⟩ := h.interior hx ha l
  have b0 := h.base0 hx ha l
  have q0 := h.q0
  have b1 := h.base1
  have q1 := h.q1
  have t0 : 0 < tilt β Q (k-1) (z-1) := by
    have := sub_pos.mpr b1
    have := sub_pos.mpr q1
    unfold tilt; positivity
  rw [← log_le_log_iff t0 (exp_pos _),log_exp,tilt_log b0 b1 q0 q1 (by omega),
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ z),Nat.cast_one]
  have kp : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have km : 0 < (k:ℝ)-1 := by linarith
  have r := mul_le_mul_of_nonneg_right (decay h.big b0 q1 h.base_gap (h.near long)) km.le
  have f : x*((k:ℝ)-1) = (z:ℝ)-1 := div_mul_cancel₀ _ km.ne'
  have y : -(2/(5*K^2))*((k:ℝ)-1) ≤ -(k:ℝ)/(4*K^2) := by
    field_simp
    linarith
  apply le_trans _ (r.trans y)
  apply le_of_eq
  linear_combination (log ((1-β)/(1-Q))-log (β/Q))*f
end Params
end CrossMany.Suffix
