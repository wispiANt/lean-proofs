module

public import AlonThree.DescentSize
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Rounding the target order during descent

The parameter y is an integer. At the root take the base-two floor
logarithm of the requested order. Before dividing by T, hold back a
quarter of the additive error to cover the new exterior.
-/
namespace AlonThree.Plan

def slack (v y : ℕ) := 2^(y-v)

structure Window (v y n : ℕ) : Prop where
  low : 2^(y-1) + slack v y ≤ n
  high : n < 2^(y+1)

def target (v y n τ : ℕ) := (n - 2^(y-v-2)) / 2^τ

variable {v w y n τ : ℕ}

theorem root_window (hv : 1 ≤ v) (hn : 2 ≤ n) : Window v (Nat.log 2 n) n := by
  refine ⟨?_, Nat.lt_pow_succ_log_self (by decide) _⟩
  have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  by_cases hy : 1 ≤ Nat.log 2 n
  · have small : slack v (Nat.log 2 n) ≤ 2^(Nat.log 2 n-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have eq : 2^(Nat.log 2 n-1) * 2 = (2:ℕ)^(Nat.log 2 n) := by
      rw [← pow_succ, Nat.sub_add_cancel hy]
    omega
  · have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn : 2^1 ≤ n)
    omega

theorem window_step (hn : Window v y n) (hv : 4 ≤ v) (hw : v+3 ≤ w)
    (hy : τ+w+2 ≤ y) :
    Window w (y-τ) (target v y n τ) ∧
    2^τ * target v y n τ + 2^(y-v-2) ≤ n ∧
    n ≤ 2^τ * target v y n τ + 2^(y-v-1) := by
  obtain ⟨lo,hi⟩ := hn
  let e := (2:ℕ)^(y-v-2)
  let T := (2:ℕ)^τ
  have a : slack v y = e*4 := by
    unfold slack e
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have b : 2^(y-v-1) = e*2 := by
    unfold e
    rw [← pow_succ,show y-v-2+1=y-v-1 by omega]
  have c : T ≤ e := Nat.pow_le_pow_right (by decide) (by omega)
  have d : T * target v y n τ ≤ n-e := Nat.mul_div_le _ _
  have h : n-e < T * target v y n τ + T := by
    change n-e < T * ((n-e)/T) + T
    have := Nat.div_add_mod (n-e) T
    have modlt := Nat.mod_lt (n-e) (by unfold T; positivity : 0 < T)
    omega
  have first : T * 2^(y-τ-1) = (2:ℕ)^(y-1) := by
    unfold T
    rw [← pow_add,show τ+(y-τ-1)=y-1 by omega]
  have second : T * slack w (y-τ) ≤ e := by
    unfold T slack e
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have third : T * 2^(y-τ+1) = (2:ℕ)^(y+1) := by
    unfold T
    rw [← pow_add,show τ+(y-τ+1)=y+1 by omega]
  change _ ∧ T * _ + e ≤ n ∧ n ≤ T * _ + _
  refine ⟨⟨?_,?_⟩,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ (by unfold T; positivity : 0 < T)
    rw [mul_add,first]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := T)
    omega

structure Fits (c : ℝ) (v y n m k : ℕ) : Prop where
  upper : m ≤ n
  lower : n ≤ m + slack v y
  cap : k ≤ m
  dense : c * n < (k:ℝ) + slack v y

variable {c : ℝ} {m k a s : ℕ}

theorem Fits.half (fit : Fits c v y n m k) (hn : Window v y n) : 2^(y-1) ≤ m := by
  have := fit.lower
  have := hn.low
  omega

theorem terminal (hc : c ≤ 1) (hn : Window v y n)
    (ha : 0 < a) (small : a ≤ slack v y) (hs : s ≤ a) (dense : c * a < (s:ℝ)) :
    0 < n/a ∧ Fits c v y n (n/a*a) (n/a*s) := by
  have := hn.low
  have pos : 0 < n/a := Nat.div_pos (small.trans ((Nat.le_add_left _ _).trans hn.low)) ha
  have upper := Nat.div_mul_le_self n a
  have lower : n ≤ n/a*a + slack v y := by
    have h := Nat.div_add_mod n a
    rw [mul_comm a] at h
    have := Nat.mod_lt n ha
    omega
  refine ⟨pos,upper,lower,Nat.mul_le_mul_left _ hs,?_⟩
  have err : (n:ℝ) - (↑(n/a : ℕ) : ℝ)*a ≤ slack v y := by
    rw [sub_le_iff_le_add']
    exact_mod_cast lower
  have hpos : (0:ℝ) < (↑(n/a : ℕ) : ℝ) := by exact_mod_cast pos
  have diff : 0 ≤ (n:ℝ) - (↑(n/a : ℕ) : ℝ)*a :=
    sub_nonneg.mpr (by exact_mod_cast upper)
  rw [Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left dense hpos,mul_le_mul_of_nonneg_right hc diff,err]

theorem descend {r H m₀ : ℕ} (hc : c ≤ 1) (hn : Window v y n)
    (hv : 4 ≤ v) (hw : v+3 ≤ w) (hy : τ+w+2 ≤ y) (hr : v+3 ≤ 25*r)
    (omitted : H * 2^(v+3) ≤ 2^τ)
    (fit : Fits c w (y-τ) (target v y n τ) m k)
    (lo : 2^τ*m ≤ m₀)
    (hi : m₀ * 2^(25*r) ≤ 2^τ*m * (2^(25*r)+1)) :
    Fits c v y n m₀ ((2^τ-H)*k) := by
  obtain ⟨_,budget,loss⟩ := window_step hn hv hw hy
  let T := (2:ℕ)^τ
  let e := (2:ℕ)^(y-v-2)
  have e4 : slack v y = e*4 := by
    unfold slack e
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have e2 : 2^(y-v-1) = e*2 := by
    unfold e
    rw [← pow_succ,show y-v-2+1=y-v-1 by omega]
  have pay : T * slack w (y-τ) ≤ e := by
    unfold T slack e
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have full : T*m + e ≤ n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left T fit.upper) e).trans budget
  have top : T*m ≤ e * 2^(v+3) := by
    unfold e
    rw [← pow_add,show y-v-2+(v+3)=y+1 by omega]
    exact (Nat.le_add_right _ _).trans (full.trans hn.high.le)
  have extra : m₀ ≤ T*m+e := by
    have bound := top.trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by decide) hr))
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(25*r))
    rw [add_mul]
    rw [mul_add,mul_one] at hi
    exact hi.trans (Nat.add_le_add_left bound _)
  have cut : H*k ≤ e := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(v+3))
    rw [mul_right_comm]
    exact (Nat.mul_le_mul omitted fit.cap).trans top
  have bal : (T-H)*k + H*k = T*k := by
    rw [← add_mul,Nat.sub_add_cancel ((Nat.le_mul_of_pos_right _ (by positivity)).trans omitted)]
  have hlow := Nat.mul_le_mul_left T fit.lower
  rw [mul_add] at hlow
  change n ≤ T * _ + _ at loss
  refine ⟨extra.trans full,by unfold T at *; omega,
    (Nat.mul_le_mul (Nat.sub_le _ _) fit.cap).trans lo,?_⟩
  have h₁ : (n:ℝ) ≤ (T:ℝ) * target v y n τ + 2 * e := by
    exact_mod_cast (show n ≤ T * target v y n τ + 2 * e by omega)
  have h₂ : (T:ℝ) * target v y n τ ≤ n := by
    exact_mod_cast (show T * target v y n τ ≤ n by unfold T; omega)
  have h₃ : (T:ℝ) * k ≤ (↑((2^τ-H)*k : ℕ) : ℝ) + e := by
    exact_mod_cast (show T*k ≤ (2^τ-H)*k+e by unfold T at *; omega)
  have h₄ : (T:ℝ) * slack w (y-τ) ≤ e := by exact_mod_cast pay
  have h₅ : (slack v y : ℝ) = e*4 := by exact_mod_cast e4
  have pos : 0 < (T:ℝ) := by unfold T; positivity
  linarith only [mul_lt_mul_of_pos_left fit.dense pos, h₁,h₃,h₄,h₅,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h₂)]

end AlonThree.Plan
