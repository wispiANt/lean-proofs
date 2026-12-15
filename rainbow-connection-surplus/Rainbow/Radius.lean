module

public import Rainbow.Centres
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Rainbow
open Finset
noncomputable section

def m (i : ℕ) := 10 * 2^i
lemma m_ge (i : ℕ) : 10 ≤ m i := Nat.le_mul_of_pos_right _ (by positivity)
lemma m_succ (i : ℕ) : m (i+1) = 2*m i := by unfold m; rw [pow_succ]; ring
lemma pow_m (i : ℕ) : K i = 2^m i := by unfold K t m; rw [← pow_mul,mul_comm]

def radii (i : ℕ) := Ico (K i ^ 3) (K i ^ 5)
def Z (i : ℕ) : ℚ := ∑ r ∈ radii i, 1/(r:ℚ)
def rwgt (i r : ℕ) : ℚ := (1/(r:ℚ))/Z i

lemma harmonic (a n : ℕ) (ha : 0 < a) :
    (n:ℚ)/2 ≤ ∑ r ∈ Ico a (a * 2^n), 1/(r:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b := a*2^n
    have hab : a ≤ b := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : 0 < b := ha.trans_le hab
    have hu : Ico a (a*2^(n+1)) = Ico a b ∪ Ico b (2*b) := by
      rw [pow_succ,← mul_assoc]
      change Ico a (b*2) = _
      ext r
      simp only [mem_Ico,mem_union]
      omega
    have hd : Disjoint (Ico a b) (Ico b (2*b)) := disjoint_left.mpr fun r h1 h2 =>
      (mem_Ico.mp h1).2.not_ge (mem_Ico.mp h2).1
    have aux : (1:ℚ)/2 ≤ ∑ r ∈ Ico b (2*b), 1/(r:ℚ) := by
      calc
        _ = ∑ _r ∈ Ico b (2*b), 1/(2*(b:ℚ)) := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*b-b=b by omega]
          have hh : 0 < (b:ℚ) := by exact_mod_cast hb
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro r hr
          have h := mem_Ico.mp hr
          have hh : 0 < r := hb.trans_le h.1
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,one_mul]
          exact_mod_cast h.2.le
    rw [hu,sum_union hd,Nat.cast_succ]
    unfold b at aux ⊢
    linarith

lemma Z_ge (i : ℕ) : (m i:ℚ) ≤ Z i := by
  have h := harmonic (K i^3) (2*m i) (pow_pos (K_pos _) _)
  rw [mul_comm 2 (m i),pow_mul,← pow_m,← pow_add] at h
  rw [show 3+2 = (5:ℕ) by decide, Nat.cast_mul, Nat.cast_ofNat, show (m i:ℚ)*2 / 2 = m i by ring] at h
  exact h

lemma Z_pos (i : ℕ) : 0 < Z i := lt_of_lt_of_le (by
  exact_mod_cast (show 0 < m i from lt_of_lt_of_le (by decide) (m_ge _))) (Z_ge _)

lemma rwgt_nn (i r : ℕ) : 0 ≤ rwgt i r :=
  div_nonneg (div_nonneg (by norm_num) (by positivity)) (Z_pos i).le

lemma rwgt_sum (i : ℕ) : ∑ r ∈ radii i, rwgt i r = 1 := by
  unfold rwgt
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (Z_pos _).ne'

def extra (a h r : ℕ) : ℕ := (if r < h then 2 else 0) +
    (if r ∈ Ico a (a+h) then 1 else 0)

lemma extra_sum (a h : ℕ) (S : Finset ℕ) : ∑ r ∈ S, extra a h r ≤ 3*h := by
  unfold extra
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have u : S.filter (fun r => r < h) ⊆ range h := fun _ hr => mem_range.mpr (mem_filter.mp hr).2
  have v : S.filter (fun r => r ∈ Ico a (a+h)) ⊆ Ico a (a+h) := fun _ hr => (mem_filter.mp hr).2
  have hu := card_le_card u
  have hv := card_le_card v
  rw [card_range] at hu
  rw [Nat.card_Ico] at hv
  omega

def L (i : ℕ) : ℚ := 1+12/(m i:ℚ)
lemma m_pos (i : ℕ) : 0 < (m i:ℚ) := by exact_mod_cast (lt_of_lt_of_le (by decide) (m_ge i) : 0 < m i)
lemma L_bounds (i : ℕ) : 1 ≤ L i ∧ L i ≤ 3 := by
  have hm : (10:ℚ) ≤ m i := by exact_mod_cast m_ge i
  unfold L
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (by norm_num) (m_pos i).le)
  · have h : (12:ℚ)/m i ≤ 2 := (div_le_iff₀ (m_pos i)).mpr (by linarith)
    linarith

lemma L_pos (i : ℕ) : 0 ≤ L i := zero_le_one.trans (L_bounds i).1

lemma L_step (i : ℕ) : L (i+1) * (1+3/Z i) ≤ L i := by
  have hm : (10:ℚ) ≤ m i := by exact_mod_cast m_ge i
  have h : 3/Z i ≤ 3/(m i:ℚ) := (div_le_div_iff₀ (Z_pos _) (m_pos _)).mpr
    (by linarith [Z_ge i])
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (L_pos (i+1))).trans
  unfold L
  rw [m_succ,Nat.cast_mul,Nat.cast_ofNat]
  have hp := m_pos i
  field_simp
  linarith

lemma radius_cost (i a h : ℕ) :
    ∑ r ∈ radii i, rwgt i r * (L (i+1) * ((h:ℚ) + r * (extra a h r:ℚ))) ≤ L i * h := by
  calc
    _ = ∑ r ∈ radii i, (rwgt i r * (L (i+1)*h) + (extra a h r:ℚ)*(L (i+1)/Z i)) := by
      apply sum_congr rfl
      intro r hr
      have hr' : 0 < r := (pow_pos (K_pos _) _).trans_le (mem_Ico.mp hr).1
      have hp : 0 < (r:ℚ) := by exact_mod_cast hr'
      have hz := Z_pos i
      unfold rwgt
      field_simp
    _ ≤ L (i+1)*h + (3*(h:ℚ))*(L (i+1)/Z i) := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,rwgt_sum,one_mul]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (L_pos _) (Z_pos _).le)
      exact_mod_cast extra_sum a h (radii i)
    _ = L (i+1)*(1+3/Z i)*h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (L_step i) (by positivity)
