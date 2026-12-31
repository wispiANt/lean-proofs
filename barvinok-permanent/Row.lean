module

public import GammaShape

@[expose] public section

noncomputable section
namespace Barvinok
open Shape Real Finset Equiv

def h (x : ℝ) := x * LG (1/x)

theorem diff_delta (x y : ℝ) :
    h x - h (x/(1-y)) = y * delta LG x y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [delta, mul_div_cancel₀ _ hy]
  simp [perWeight, h, div_eq_mul_inv, mul_comm]

theorem recurrence {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    h x + log x = -(1-x) * delta LG x x := by
  rcases hu.eq_or_lt with rfl | hx'
  · simp [h, LG, Gamma_add_one]
  have r : h x = -x*log x + (1-x)*h (x/(1-x)) := by
    have a : 1/x = (1-x)/x + 1 := by field_simp; ring
    have b : 1/(x/(1-x)) = (1-x)/x := by rw [one_div, inv_div]
    unfold h LG
    rw [b, add_comm 1 (1/x), Gamma_add_one (by positivity : (1:ℝ)/x ≠ 0),
      log_mul (by positivity) (Gamma_pos_of_pos (by positivity)).ne',
      log_div one_ne_zero hx.ne', log_one, a, add_comm 1 ((1-x)/x)]
    have ne := sub_pos.mpr hx'
    field_simp
    ring
  have d := diff_delta x x
  apply mul_left_cancel₀ hx.ne'
  linear_combination r - (1-x)*d

variable {n : ℕ}

def total (q : Fin n → ℝ) (S : Finset (Fin n)) := ∑ j ∈ S, q j
def share (q : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) := q i / total q S
def value (q : Fin n → ℝ) (S : Finset (Fin n)) := ∑ j ∈ S, q j * h (share q S j)
def term (q : Fin n → ℝ) (S : Finset (Fin n)) (i j : Fin n) :=
  q j * share q S i * (delta LG (share q S j) (share q S i) - delta LG (share q S i) (share q S i))

theorem erase_share (q : Fin n → ℝ) (hq : ∀ j, 0 ≤ q j)
    (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) :
    share q (S.erase i) j = share q S j / (1 - share q S i) := by
  have e : total q (S.erase i) + q i = total q S := sum_erase_add S q hi
  have he := eq_sub_of_add_eq e
  unfold share
  rw [he]
  by_cases hz : total q S = 0
  · have hz' : q i = 0 := le_antisymm ((single_le_sum (fun a _ => hq a) hi).trans_eq hz) (hq i)
    simp [hz, hz']
  · rw [show 1 - q i / total q S = (total q S - q i) / total q S by field_simp]
    rw [div_div_div_cancel_right₀ hz]
end Barvinok

namespace Barvinok
open Shape Real Finset Equiv
variable {n : ℕ} (q : Fin n → ℝ) (hq : ∀ j, 0 ≤ q j)
include hq

theorem term_pair (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) :
    0 ≤ term q S i j + term q S j i := by
  by_cases hij : i = j
  · simp [hij, term]
  by_cases h0 : q i = 0
  · simp [term, share, h0]
  by_cases h1 : q j = 0
  · simp [term, share, h1]
  have pi := lt_of_le_of_ne (hq i) (Ne.symm h0)
  have pj := lt_of_le_of_ne (hq j) (Ne.symm h1)
  have e : q i + q j ≤ total q S := by
    rw [← sum_pair hij]
    exact sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset (Fin n)) ⊆ S by intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption) (fun a _ _ => hq a)
  have ht : 0 < total q S := by linarith
  have h := pair_delta (div_pos pi ht) ((div_lt_one ht).mpr (by linarith))
    (div_pos pj ht) ((div_lt_one ht).mpr (by linarith))
  unfold term share
  rw [show q i * (q j / total q S) = q j * (q i / total q S) by ring, ← mul_add]
  exact mul_nonneg (by positivity) (by linarith)

theorem removal (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    value q S - value q (S.erase i) =
      q i * -log (share q S i) + ∑ j ∈ S, term q S i j := by
  have he : total q (S.erase i) + q i = total q S := sum_erase_add S q hi
  have corr : q i * (h (share q S i) + log (share q S i)) =
      -(total q (S.erase i) * share q S i * delta LG (share q S i) (share q S i)) := by
    by_cases hz : q i = 0
    · simp [share,hz]
    have hp := lt_of_le_of_ne (hq i) (Ne.symm hz)
    have hu : q i ≤ total q S := single_le_sum (fun a _ => hq a) hi
    have ht := hp.trans_le hu
    rw [recurrence (x := share q S i) (div_pos hp ht) (show share q S i ≤ 1 from (div_le_one ht).mpr hu)]
    rw [eq_sub_of_add_eq he]
    unfold share
    field_simp
  have e (j) : q j * h (share q S j) - q j * h (share q (S.erase i) j) =
      term q S i j + q j * (share q S i * delta LG (share q S i) (share q S i)) := by
    rw [erase_share q hq S i j hi, ← mul_sub, diff_delta, term]
    ring
  have es := sum_congr (s₁ := S.erase i) rfl (fun j _ => e j)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul] at es
  unfold value
  rw [← sum_erase_add S (fun j => q j * h (share q S j)) hi,
    ← sum_erase_add S (term q S i) hi, show term q S i i = 0 by simp [term]]
  unfold total at corr
  linarith
end Barvinok

namespace Barvinok
open Shape Real Finset Equiv
variable {n : ℕ}

def tailSet (ρ : Perm (Fin n)) (i : Fin n) := univ \ priorRows ρ i

theorem mem_tail (ρ : Perm (Fin n)) (i j : Fin n) :
    j ∈ tailSet ρ i ↔ ρ i ≤ ρ j := by simp [tailSet, priorRows]

theorem swap_tail (ρ : Perm (Fin n)) (i j : Fin n) (h : ρ i ≤ ρ j) :
    tailSet (ρ * swap i j) j = tailSet ρ i := by
  ext a
  rw [mem_tail, mem_tail, Perm.mul_apply, Perm.mul_apply, swap_apply_right]
  by_cases ha : a = i
  · simp [ha, h]
  by_cases hb : a = j
  · simp [hb, h]
  rw [swap_apply_of_ne_of_ne ha hb]

def exchange (q : Fin n → ℝ) (ρ : Perm (Fin n)) (i j : Fin n) :=
  if ρ i ≤ ρ j then term q (tailSet ρ i) i j else 0

theorem exchanged (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (ρ : Perm (Fin n)) (i j : Fin n) :
    0 ≤ exchange q ρ i j + exchange q (ρ * swap i j) j i := by
  simp only [exchange, Perm.mul_apply, swap_apply_left, swap_apply_right]
  split
  · next h =>
    rw [swap_tail ρ i j h]
    exact term_pair q hq _ i j ((mem_tail _ _ _).mpr le_rfl) ((mem_tail _ _ _).mpr h)
  · simp

theorem exchange_sum (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ ∑ ρ, ∑ i, ∑ j, exchange q ρ i j := by
  have e : (∑ ρ, ∑ i, ∑ j, exchange q (ρ * swap i j) j i) =
      ∑ ρ, ∑ i, ∑ j, exchange q ρ i j := by
    rw [sum_comm, sum_comm (f := fun ρ i => ∑ j, exchange q ρ i j)]
    conv_rhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm (f := fun i j => ∑ ρ, exchange q ρ i j)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact Equiv.sum_comp (Equiv.mulRight (swap i j)) (fun ρ => exchange q ρ j i)
  have h : 0 ≤ ∑ ρ, ∑ i, ∑ j, (exchange q ρ i j + exchange q (ρ * swap i j) j i) :=
    sum_nonneg fun ρ _ => sum_nonneg fun i _ => sum_nonneg fun j _ => exchanged q hq ρ i j
  simp only [sum_add_distrib, e] at h
  linarith

theorem order_value (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (ρ : Perm (Fin n)) :
    value q univ = (∑ i, q i * rowLoss q ρ i) + ∑ i, ∑ j, exchange q ρ i j := by
  have ht := telescope ρ (fun S => value q (univ \ S)) univ
  simp only [univ_inter, sdiff_empty, sdiff_self, bot_eq_empty, show value q ∅ = 0 by simp [value], sub_zero] at ht
  rw [← ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : univ \ insert i (priorRows ρ i) = (tailSet ρ i).erase i := by
    ext j
    simp [tailSet]
  have hm : total q (tailSet ρ i) = tailMass q ρ i := by
    have eq : tailSet ρ i = univ.filter (fun j => ρ i ≤ ρ j) := by ext; simp [mem_tail]
    rw [total, eq, sum_filter]
    unfold tailMass
    apply sum_congr rfl
    intro j _
    rcases lt_or_ge (ρ j) (ρ i) with l|l
    · simp [l,not_le.mpr l]
    · simp [l,not_lt.mpr l]
  have hs : ∑ j ∈ tailSet ρ i, term q (tailSet ρ i) i j = ∑ j, exchange q ρ i j := by
    have eq : tailSet ρ i = univ.filter (fun j => ρ i ≤ ρ j) := by ext; simp [mem_tail]
    conv_lhs => enter [1]; rw [eq]
    rw [sum_filter]
    rfl
  rw [he]
  change value q (tailSet ρ i) - _ = _
  rw [removal q hq (tailSet ρ i) i ((mem_tail _ _ _).mpr le_rfl), hs, share, hm]
  rfl
end Barvinok

namespace Barvinok
open Shape Real Finset Equiv

/-- The marginal Gamma entropy estimate. We pair row-order contributions by
swapping the next column with each later column. -/
theorem row_estimate : RowEstimate B := by
  intro n q hq ht
  have hv : value q univ = ∑ i, q i * (B (q i) - 1 - log (q i)) := by
    apply sum_congr rfl
    intro i _
    rw [share, total, ht, div_one, h, LG, B, one_div]
    ring
  rw [← hv, rowBound, div_le_iff₀ (orders_pos n)]
  have e := sum_congr (s₁ := univ) rfl (fun ρ _ => order_value q hq ρ)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm _ (value q univ)] at e
  unfold orders
  exact (le_add_of_nonneg_right (exchange_sum q hq)).trans_eq e.symm

theorem exact_of_comparison {n g k : ℕ} {β : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, ∑ j, A i j = 1) (hg : budget A ≤ g) (hsize : n = g*k) (hk : 0 < k)
    (hb : 0 < β) (hc : Comparison B (k : ℝ)⁻¹ β) :
    A.permanent ≤ ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ∧
    (A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ↔
      ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c) :=
  exact_of_estimates A hn ha hg hsize hk hb row_estimate hc B_inv_nat
end Barvinok
