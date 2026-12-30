module
public import SignBounds.TailBridge
public import SignBounds.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ}

theorem rate_root {q : ℝ} (hq : 1/2 ≤ q) (hq' : q ≤ 1) :
    0 ≤ rate q ∧ rate q ≤ 1/2 ∧
      (rate q)^2 - (7/2-2*q)*rate q + 2*(1-q) = 0 := by
  unfold rate
  split
  · have : q = 1/2 := by linarith
    norm_num [this]
  let t := 7/2-2*q
  have hd : (t-1)^2 ≤ t^2-8*(1-q) := by unfold t; nlinarith
  have hd' := (sq_nonneg _).trans hd
  have ht : 0 ≤ t-1 := by unfold t; linarith
  have lo := (Real.le_sqrt ht hd').mpr hd
  have hi : √(t^2-8*(1-q)) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  change 0 ≤ (t-√(t^2-8*(1-q)))/2 ∧ (t-√(t^2-8*(1-q)))/2 ≤ 1/2 ∧
    ((t-√(t^2-8*(1-q)))/2)^2 - t*((t-√(t^2-8*(1-q)))/2) + 2*(1-q) = 0
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [Real.sq_sqrt hd']

theorem rate_anti {q p : ℝ} (hp : p ≤ q) (hq : q ≤ 1) : rate q ≤ rate p := by
  by_cases h : q ≤ 1/2
  · simp only [rate, h, hp.trans h, ite_true]
    linarith
  obtain ⟨_,hq1,eq⟩ := rate_root (le_of_not_ge h) hq
  by_cases h' : p ≤ 1/2
  · have : rate p = 3/2 - 2*p := by simp only [rate, h', ite_true]
    linarith
  obtain ⟨_,hp1,ep⟩ := rate_root (le_of_not_ge h') (hp.trans hq)
  by_contra! hh
  have ht : 0 < 7/2 - 2*q - rate q - rate p := by linarith
  linarith only [mul_pos ht (sub_pos.mpr hh), eq, ep,
    mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 - rate p by linarith)]

theorem dual_eq {q : ℝ} (hq : 1/2 ≤ q) (hq' : q ≤ 1) :
    2*((1-q)/(3/2-rate q)+(2*q-1)/(2-rate q)) = 1 := by
  obtain ⟨_,h,e⟩ := rate_root hq hq'
  have h1 : 0 < 3/2-rate q := by linarith
  have h2 : 0 < 2-rate q := by linarith
  have h3 : 0 < 3 - 2*rate q := by linarith
  field_simp
  field_simp
  linarith only [e]

theorem anti_sum (g : Cube n → ℝ) : ∑ x, g (anti x) = ∑ x, g x := by
  have ha : Function.Involutive (@anti n) := by intro x; funext i; simp [anti]
  exact Fintype.sum_equiv (Equiv.mk anti anti ha ha) _ _ (fun _ => rfl)

theorem anti_dot (g : Cube n → ℝ) :
    (∑ x, g x * g (anti x)) / Fintype.card (Cube n) =
      ∑ s, (-1:ℝ)^(bits s).card * coeff g s ^ 2 := by
  symm
  calc
    _ = ∑ s, (∑ x, g x * (coeff g s * χ s (anti x))) / Fintype.card (Cube n) := by
      apply sum_congr rfl
      intro s _
      simp_rw [anti_char, show ∀ x, g x * (coeff g s * ((-1:ℝ)^(bits s).card * χ s x)) =
        (-1:ℝ)^(bits s).card * coeff g s * (g x * χ s x) from fun x => by ring, ← mul_sum]
      rw [mul_div_assoc, ← coeff, sq, mul_assoc]
    _ = _ := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]
      simp_rw [← mul_sum, inversion]

theorem spectral (g : Cube n → ℝ) :
    3/2*((∑ x, g x^2)/Fintype.card (Cube n)) +
    1/2*((∑ x, g x*g (anti x))/Fintype.card (Cube n)) -
    2*((∑ x, g x)/Fintype.card (Cube n))^2 ≤
    ∑ i, (∑ x, diff i g x^2)/Fintype.card (Cube n) := by
  have hc : ((∑ x, g x) / Fintype.card (Cube n))^2 =
      ∑ s : Cube n, if s = blank then coeff g s ^ 2 else 0 := by
    simp [coeff, blank, χ]
  rw [hc, ← parseval, anti_dot, flip_energy, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  rw [sum_boole]
  change _ ≤ ((bits s).card : ℝ) * _
  by_cases h0 : s = blank
  · subst s
    simp [blank,bits]
    linarith
  have hn : (bits s).card ≠ 0 := by
    intro h
    apply h0
    funext i
    have := show i ∉ bits s by rw [card_eq_zero.mp h]; simp
    simpa [bits, blank] using this
  rw [ite_eq_right h0]
  by_cases h1 : (bits s).card = 1
  · rw [h1]
    norm_num
    linarith
  have hl : (2:ℝ) ≤ (bits s).card := by exact_mod_cast (show 2 ≤ (bits s).card by omega)
  have hb : (-1:ℝ)^(bits s).card ≤ 1 := by
    have h : ((-1:ℝ)^(bits s).card)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (coeff g s)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (coeff g s))]
end QuadraticSigns.Tail
