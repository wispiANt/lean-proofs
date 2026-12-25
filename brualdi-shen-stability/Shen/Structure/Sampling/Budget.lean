module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling

/-- Slots per nearby cell. -/
def slots (d k L : ℝ) : ℕ := ⌊(k - k/d^7) / (2*L)⌋₊

/-- The size hypotheses used by the rounding. -/
structure Sizes (d k L g : ℝ) : Prop where
  hd : 10^12 ≤ d
  hk : d^100 ≤ k
  L1 : 1 ≤ L
  hL : L ≤ 96001 * d
  g0 : 0 < g
  g1 : g ≤ 1
  hg : 1/d ≤ g

variable {d k L g : ℝ}

namespace Sizes
variable (S : Sizes d k L g)
include S

theorem dpos : 0 < d := lt_of_lt_of_le (by norm_num) S.hd
theorem kpos : 0 < k := lt_of_lt_of_le (pow_pos S.dpos _) S.hk

theorem pw {a b : ℕ} (h : a ≤ b) : d^a ≤ d^b :=
  pow_le_pow_right₀ (le_trans (by norm_num) S.hd) h

/-- Compare monomials with a large constant. -/
theorem mono {C : ℝ} {a b : ℕ} (hC : C ≤ (10^12)^b) : C * d^a ≤ d^(a+b) := by
  rw [pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (hC.trans (pow_le_pow_left₀ (by norm_num) S.hd b))
    (pow_nonneg S.dpos.le _)

theorem over {C : ℝ} {a b : ℕ} (hC : C ≤ (10^12)^b) : C * (k/d^(a+b)) ≤ k/d^a := by
  have := S.dpos
  have := S.kpos
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (S.mono (a := a) hC) S.kpos.le
  linarith

theorem y_small : 1000 * (k/d^7) ≤ k := by
  have := S.over (C := 1000) (a := 0) (b := 7) (by norm_num)
  simpa using this

theorem y_error : 1000 * (k/d^25) ≤ k/d^7 := S.over (a := 7) (b := 18) (by norm_num)

theorem L_small : 1000 * L ≤ k/d^7 := by
  have := S.dpos
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * L * d^7 ≤ 1000 * (96001 * d) * d^7 := by gcongr; exact S.hL
    _ = 96001000 * d^8 := by ring
    _ ≤ d^(8+1) := S.mono (by norm_num)
    _ ≤ d^100 := S.pw (by norm_num)
    _ ≤ k := S.hk

theorem slot_upper : (slots d k L : ℝ) * (2*L) ≤ k - k/d^7 := by
  have := S.L1
  rw [← le_div_iff₀ (by linarith)]
  apply Nat.floor_le
  apply div_nonneg _ (by linarith)
  have := S.y_small
  have := S.kpos
  linarith

theorem slot_lower : k - k/d^7 ≤ (slots d k L + 1) * (2*L) := by
  have := S.L1
  rw [← div_le_iff₀ (by linarith)]
  exact (Nat.lt_floor_add_one _).le

theorem slot_main : 0.49 * k ≤ slots d k L * L := by
  have := S.slot_lower
  have := S.L_small
  have := S.y_small
  have := S.kpos
  linarith

theorem slot_big : k / (10^6 * d) ≤ slots d k L := by
  have h := S.slot_main
  have hn : (0:ℝ) ≤ slots d k L := Nat.cast_nonneg _
  have := S.dpos
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left S.hL hn
  have := mul_nonneg hn S.dpos.le
  linarith

theorem slot_pos : 1 ≤ slots d k L := by
  have h := S.slot_big
  have : (0:ℝ) < slots d k L := lt_of_lt_of_le
    (div_pos S.kpos (mul_pos (by norm_num) S.dpos)) h
  exact_mod_cast this

theorem rest_lower {K : ℝ} (hK : |K - k/2| ≤ k/d^25) : 2 ≤ K - L * slots d k L := by
  have h1 := (abs_le.mp hK).1
  have := S.slot_upper
  have := S.y_error
  have := S.L_small
  have := S.L1
  linarith

theorem rest_upper {K : ℝ} (hK : |K - k/2| ≤ k/d^25) :
    K - L * slots d k L ≤ g^4/1000 * slots d k L / 100 := by
  have h1 := (abs_le.mp hK).2
  have h2 := S.slot_lower
  have h3 := S.y_error
  have h4 := S.L_small
  have h5 : k/d^7 ≤ g^4/1000 * slots d k L / 100 := by
    have dp := S.dpos
    have hg : (1/d)^4 ≤ g^4 := pow_le_pow_left₀ (by positivity) S.hg 4
    calc
      k/d^7 ≤ (1/d)^4/1000 * (k/(10^6*d)) / 100 := by
        have e : (1/d)^4/1000 * (k/(10^6*d)) / 100 = (k/d^5)/10^11 := by field_simp; ring
        rw [e,le_div_iff₀ (by norm_num)]
        have := S.over (C := 10^11) (a := 5) (b := 2) (by norm_num)
        linarith
      _ ≤ _ := by
        have := S.slot_big
        have := S.kpos
        gcongr
  have y0 : 0 ≤ k/d^7 := div_nonneg S.kpos.le (pow_nonneg S.dpos.le _)
  linarith

theorem density {K K' : ℝ} (hK : |K - k/2| ≤ k/d^25) (hK' : |K' - k/2| ≤ k/d^25) :
    25 * (2/(k*L)/d^10) ≤ 2/(k*L) - slots d k L / (K*K') := by
  have kp := S.kpos
  have dp := S.dpos
  have Lp : 0 < L := lt_of_lt_of_le one_pos S.L1
  set e := 1/d^25 with he
  have ke : k/d^25 = k*e := by rw [he]; ring
  have e0 : 0 < e := by positivity
  have e1 : 1000 * e ≤ 1/d^7 := by
    have := S.y_error
    rw [ke] at this
    have h : k/d^7 = k * (1/d^7) := by ring
    rw [h] at this
    nlinarith
  have t1 : 1000 * (1/d^10) ≤ 1/d^7 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have := S.mono (C := 1000) (a := 7) (b := 3) (by norm_num)
    norm_num at this
    linarith
  have t2 : 1000 * (1/d^7) ≤ 1 := by
    rw [mul_one_div,div_le_one (by positivity)]
    have := S.mono (C := 1000) (a := 0) (b := 7) (by norm_num)
    simpa using this
  rw [ke] at hK hK'
  have a1 := (abs_le.mp hK).1
  have a2 := (abs_le.mp hK').1
  have b0 : 0 < k * (1/2 - e) := mul_pos kp (by linarith)
  have prod : (k * (1/2 - e)) * (k * (1/2 - e)) ≤ K * K' :=
    mul_le_mul (by linarith) (by linarith) b0.le (by linarith)
  have hn : (slots d k L : ℝ) ≤ k * (1 - 1/d^7) / (2*L) := by
    rw [le_div_iff₀ (by linarith)]
    have := S.slot_upper
    calc _ ≤ _ := this
      _ = _ := by ring
  have h1 : (slots d k L : ℝ) / (K*K') ≤
      (k * (1 - 1/d^7) / (2*L)) / ((k * (1/2 - e)) * (k * (1/2 - e))) := by
    apply div_le_div₀ _ hn (mul_pos b0 b0) prod
    apply div_nonneg (mul_nonneg kp.le (by linarith)) (by linarith)
  have h2 : (k * (1 - 1/d^7) / (2*L)) / ((k * (1/2 - e)) * (k * (1/2 - e))) ≤
      2/(k*L) * (1 - 25 * (1/d^10)) := by
    rw [div_le_iff₀ (mul_pos b0 b0)]
    have eq : 2/(k*L) * (1 - 25 * (1/d^10)) * ((k * (1/2 - e)) * (k * (1/2 - e))) =
        (k/(2*L)) * ((1 - 25 * (1/d^10)) * (1-2*e)^2) := by field_simp
    rw [eq,show k * (1 - 1/d^7) / (2*L) = (k/(2*L)) * (1 - 1/d^7) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have q0 : 0 ≤ 1/d^10 := by positivity
    have : 1 - 4*e ≤ (1-2*e)^2 := by nlinarith [sq_nonneg e]
    calc
      1 - 1/d^7 ≤ (1 - 25*(1/d^10)) * (1 - 4*e) := by nlinarith [mul_nonneg q0 e0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
  have eq2 : 25 * (2/(k*L)/d^10) = 2/(k*L) * (25 * (1/d^10)) := by ring
  rw [eq2]
  linarith

theorem pair_lower {K₁ K₂ K₃ K₄ : ℝ} (h₁ : |K₁ - k/2| ≤ k/d^25) (h₂ : |K₂ - k/2| ≤ k/d^25)
    (h₃ : |K₃ - k/2| ≤ k/d^25) (h₄ : |K₄ - k/2| ≤ k/d^25) :
    1/(k*L)^2 ≤ (slots d k L : ℝ) * (slots d k L - 1) / ((K₁*K₂)*(K₃*K₄)) := by
  have kp := S.kpos
  have Lp : 0 < L := lt_of_lt_of_le one_pos S.L1
  have y1 := S.y_error
  have y2 := S.y_small
  have b (K : ℝ) (h : |K - k/2| ≤ k/d^25) : 0 < K ∧ K ≤ 0.51 * k := by
    have := abs_le.mp h
    constructor <;> linarith [this.1,this.2]
  obtain ⟨p₁,u₁⟩ := b K₁ h₁
  obtain ⟨p₂,u₂⟩ := b K₂ h₂
  obtain ⟨p₃,u₃⟩ := b K₃ h₃
  obtain ⟨p₄,u₄⟩ := b K₄ h₄
  have den : (K₁*K₂)*(K₃*K₄) ≤ ((0.51*k)*(0.51*k))*((0.51*k)*(0.51*k)) := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine den.trans ?_
  have m1 := S.slot_main
  have m2 : 0.48 * k ≤ (slots d k L - 1) * L := by
    have := S.L_small
    have := S.L1
    linarith
  have m3 : (0.49*k)*(0.48*k) ≤ (slots d k L * L) * ((slots d k L - 1) * L) :=
    mul_le_mul m1 m2 (by positivity) (le_trans (by positivity) m1)
  calc
    _ = 0.06765201 * k^4 := by ring
    _ ≤ (0.49*k)*(0.48*k) * k^2 := by nlinarith [pow_pos kp 4]
    _ ≤ (slots d k L * L) * ((slots d k L - 1) * L) * k^2 :=
      mul_le_mul_of_nonneg_right m3 (by positivity)
    _ = _ := by ring

theorem tail {n : ℝ} (hn : n = slots d k L) {B : ℝ} (hB : 0 < B) (hB2 : B ≤ 2) :
    d ≤ (g^4/1000 * n / 4)^2 / (2 * (32 * n * B^2)) := by
  have dp := S.dpos
  have kp := S.kpos
  have n0 : 0 < n := by rw [hn]; exact_mod_cast S.slot_pos
  have big : k/(10^6*d) ≤ n := by rw [hn]; exact S.slot_big
  have hg : (1/d)^8 ≤ g^8 := pow_le_pow_left₀ (by positivity) S.hg 8
  rw [le_div_iff₀ (by positivity)]
  have hB' : B^2 ≤ 4 := by nlinarith
  calc
    d * (2 * (32 * n * B^2)) ≤ d * (2 * (32 * n * 4)) := by gcongr
    _ = (256 * d) * n := by ring
    _ ≤ ((1/d)^8/(16 * 10^6) * (k/(10^6*d))) * n := by
      apply mul_le_mul_of_nonneg_right _ n0.le
      have e : (1/d)^8/(16 * 10^6) * (k/(10^6*d)) = (k/d^9)/(16*10^12) := by field_simp
      rw [e,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
      calc 256 * d * (16*10^12) * d^9 = (4096 * 10^12) * d^10 := by ring
        _ ≤ d^(10+2) := S.mono (by norm_num)
        _ ≤ d^100 := S.pw (by norm_num)
        _ ≤ k := S.hk
    _ ≤ (g^8/(16 * 10^6) * n) * n := by gcongr
    _ = _ := by ring

end Sizes
end BrualdiShen.Sampling
