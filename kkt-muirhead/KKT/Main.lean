module

public import KKT.Boundary
public import KKT.Jensen
public import KKT.Curve
public import KKT.Pair
public import KKT.Poly

@[expose] public section

namespace KKT
open Finset Real

private lemma hzero (m : ℕ) (g : ℝ) (hg : 0 < g) : h (m+1) g 0 = 0 := by
  have hp := posP (Nat.succ_pos m) hg.le
  unfold h
  rw [exp_zero, mul_one]
  split_ifs with he
  · have he' : g = 1 := by
      apply pow_left_inj₀ hg.le zero_le_one (Nat.succ_ne_zero m) |>.mp
      simpa using he
    simp [he', P]
  · have he' : P (m+1) g - (1 - g^(m+1)) = g * P (m+1) g := by
      have ht : (g - 1) * P (m+1) g = g^(m+1) - 1 := mul_geom_sum g _
      linarith
    rw [he', div_self (mul_pos hg hp).ne', log_one, zero_div]

private lemma logs (m : ℕ) (hm : 2 ≤ m) (x : Fin (m+1) → ℝ) (hx : ∀ i, 0 < x i)
    (g : ℝ) (hg : 0 < g) (ha : g^(m+1) = ∏ i, x i)
    (u : Fin (m+1) → ℝ) (hu : ∀ i, g * exp (u i) = x i) :
    ((∑ i, h (m+1) g (u i)) < 0 → 0 < F m x - B m x) ∧
    ((∑ i, h (m+1) g (u i)) = 0 → F m x - B m x = 0) := by
  have hP i := posP (Nat.succ_pos m) (hx i).le
  have hp := prod_pos (s := univ) (fun i _ => hP i)
  by_cases he : g^(m+1) = 1
  · rw [poly_one m hm x (fun i => (hx i).le) (ha.symm.trans he)]
    have hsum : ∑ _i : Fin (m+1), 1 / ((↑(m+1 : ℕ)) : ℝ) = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self (by positivity)]
    simp only [h, ite_eq_left he, hu, sum_sub_distrib, hsum]
    constructor
    · intro ht
      exact mul_pos hp (by linarith)
    · intro ht
      rw [show (∑ i, 1 / P (m+1) (x i)) - 1 = 0 by linarith, mul_zero]
  let a := ∏ i, x i
  have ap : 0 < a := prod_pos (fun i _ => hx i)
  have an : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun e : a = 1 => he (ha.trans e)))
  let R i := (P (m+1) (x i) - (1 - a)) / (g * P (m+1) (x i))
  have rp i : 0 < R i := by
    apply div_pos _ (mul_pos hg (hP i))
    rw [shiftP]
    linarith [mul_pos (hx i) (posP (show 0 < m by omega) (hx i).le)]
  have ep : 0 < ∏ i, R i := prod_pos (fun i _ => rp i)
  have sumh : ∑ i, h (m+1) g (u i) = log (∏ i, R i) / (1 - a) := by
    rw [log_prod (fun i _ => (rp i).ne'), sum_div]
    apply sum_congr rfl
    intro i _
    rw [h, ite_eq_right he, hu, ha]
  have hi : (1-a) * (F m x - B m x) = (∏ i, P (m+1) (x i)) * (1 - ∏ i, R i) := by
    unfold R
    rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ha]
    apply mul_left_cancel₀ ap.ne'
    rw [← mul_assoc, poly_id m hm x]
    change a * _ - _ = a * (_ * (1 - _ / (a * _)))
    rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ (mul_pos ap hp).ne']
  rw [sumh]
  constructor
  · intro ht
    rcases lt_or_gt_of_ne an with hn|hn
    · have hl := (div_lt_iff_of_neg hn).mp ht
      rw [zero_mul] at hl
      have er := (log_pos_iff ep.le).mp hl
      exact pos_of_mul_neg_right (hi.symm ▸ mul_neg_of_pos_of_neg hp (sub_neg.mpr er) :
        (1-a)*(F m x - B m x) < 0) hn.le
    · have hl := (div_lt_iff₀ hn).mp ht
      rw [zero_mul] at hl
      have er := (log_neg_iff ep).mp hl
      exact pos_of_mul_pos_right (hi.symm ▸ mul_pos hp (sub_pos.mpr er) :
        0 < (1-a)*(F m x - B m x)) hn.le
  · intro ht
    have hl := (div_eq_zero_iff.mp ht).resolve_right an
    have er : ∏ i, R i = 1 := by rw [← exp_log ep, hl, exp_zero]
    rw [er, sub_self, mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left an

private theorem positive_case (m : ℕ) (hm : 2 ≤ m) (x : Fin (m+1) → ℝ)
    (hx : ∀ i, 0 < x i) :
    0 ≤ F m x - B m x ∧ (F m x - B m x = 0 ↔ ∀ i j, x i = x j) := by
  let a := ∏ i, x i
  have ap : 0 < a := prod_pos (fun i _ => hx i)
  let g := a ^ ((↑(m+1 : ℕ) : ℝ)⁻¹)
  have hg : 0 < g := Real.rpow_pos_of_pos ap _
  have ha : g^(m+1) = ∏ i, x i := Real.rpow_inv_natCast_pow ap.le (Nat.succ_ne_zero m)
  let u i := log (x i) - log g
  have hu i : g * exp (u i) = x i := by
    unfold u
    rw [exp_sub, exp_log (hx i), exp_log hg, mul_div_cancel₀ _ hg.ne']
  have hs : ∑ i, u i = 0 := by
    unfold u
    rw [sum_sub_distrib, ← log_prod (fun i _ => (hx i).ne'), ← ha, log_pow,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  have hl := logs m hm x hx g hg ha u hu
  have h0 := hzero m g hg
  by_cases hc : ∀ i j, x i = x j
  · have uz i : u i = 0 := by
      have ec j : u j = u i := by unfold u; rw [hc j i]
      have e : (↑(m+1 : ℕ) : ℝ) * u i = 0 := by
        simpa only [ec, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
      exact (mul_eq_zero.mp e).resolve_left (by positivity)
    have he := hl.2 (by simp [uz, h0])
    exact ⟨he.ge, iff_of_true he hc⟩
  · have hn : ¬ ∀ i, u i = 0 := by
      intro he
      apply hc
      intro i j
      rw [← hu i, ← hu j, he i, he j]
    have ht := hl.1 (balanced m hm _ (conc m hm g hg) h0 (fun t => pair m hm g t hg) u hs hn)
    exact ⟨ht.le, iff_of_false ht.ne' hc⟩

/-- Kato, Kosuda and Tokushige, Extending Muirhead's inequality, Conjecture 2.
Here r = m+1 and B denotes the polynomial called G in (8). -/
theorem conjecture2 (m : ℕ) (hm : 2 ≤ m) (x : Fin (m+1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ F m x - B m x ∧ (F m x - B m x = 0 ↔ ∀ i j, x i = x j) := by
  by_cases hpos : ∀ i, 0 < x i
  · exact positive_case m hm x hpos
  push Not at hpos
  obtain ⟨k, hk⟩ := hpos
  have hz := le_antisymm hk (hx k)
  rw [poly_zero m hm x k hz]
  by_cases hc : ∀ i j, x i = x j
  · have he i : x i = 0 := (hc i k).trans hz
    have h0 (n : ℕ) (hn : 0 < n) : P n 0 = 1 := by
      cases n with
      | zero => omega
      | succ n => simp [shiftP]
    have ht : (univ.erase k).card = m := by simp
    simp [he, prod_const, ht, show m ≠ 0 by omega, h0 m (by omega), h0 _ (Nat.succ_pos m)]
  · have hn : ∃ i ∈ univ.erase k, 0 < x i := by
      by_contra! hh
      have e i : x i = 0 := by
        by_cases hi : i = k
        · exact hi ▸ hz
        exact le_antisymm (hh i (by simp [hi])) (hx i)
      exact hc (fun i j => (e i).trans (e j).symm)
    have ht := sub_pos.mpr (boundary (univ.erase k) m hm (by simp) x hx hn)
    exact ⟨ht.le, iff_of_false ht.ne' hc⟩
end KKT
