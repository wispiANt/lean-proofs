module

public import MCycles.Patterns
public import MCycles.CycleWalks

@[expose] public section

/-!
# Closed walks as traces
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `W = J + A`. -/
def mW (A : Matrix V V ℝ) : Matrix V V ℝ := fun i j => 1 + A i j

/-- Product of the matrices `B 0, ..., B (k - 1)`. -/
noncomputable def pB (B : ℕ → Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | k + 1 => pB B k * B k

theorem pB_add (B : ℕ → Matrix V V ℝ) (a b : ℕ) :
    pB B (a + b) = pB B a * pB (fun i => B (a + i)) b := by
  induction b with
  | zero => simp [pB]
  | succ b ih => rw [← add_assoc, pB, ih, pB, Matrix.mul_assoc]

theorem pB_const (W : Matrix V V ℝ) (k : ℕ) : pB (fun _ => W) k = W ^ k := by
  induction k with
  | zero => simp [pB]
  | succ k ih => rw [pB, ih, pow_succ]

theorem pB_congr {B C : ℕ → Matrix V V ℝ} (k : ℕ) (h : ∀ i < k, B i = C i) : pB B k = pB C k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pB, pB, ih fun i hi => h i (by omega), h k (by omega)]

/-- Sum over paths. -/
theorem path_sum (B : ℕ → Matrix V V ℝ) (k : ℕ) (f : V → V → ℝ) :
    ∑ x : Fin (k + 1) → V, (∏ i : Fin k, B i (x i.castSucc) (x i.succ)) * f (x 0) (x (Fin.last k)) =
      ∑ u, ∑ v, pB B k u v * f u v := by
  induction k generalizing f with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
    simp [pB, Matrix.one_apply]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => V)), Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    rw [sum_comm]
    have e : ∀ (x : Fin (k + 1) → V) (v : V),
        (∏ i : Fin (k + 1), B i ((Fin.snoc x v : Fin (k + 2) → V) i.castSucc)
          ((Fin.snoc x v : Fin (k + 2) → V) i.succ)) *
          f ((Fin.snoc x v : Fin (k + 2) → V) 0) ((Fin.snoc x v : Fin (k + 2) → V) (Fin.last (k + 1))) =
        (∏ i : Fin k, B i (x i.castSucc) (x i.succ)) * (B k (x (Fin.last k)) v * f (x 0) v) := by
      intro x v
      rw [Fin.prod_univ_castSucc]
      have h0 : (Fin.snoc x v : Fin (k + 2) → V) 0 = x 0 := by
        have := Fin.snoc_castSucc (α := fun _ => V) v x 0
        simpa using this
      have h1 : ∀ i : Fin k, (Fin.snoc x v : Fin (k + 2) → V) i.castSucc.succ = x i.succ := by
        intro i
        rw [Fin.succ_castSucc]; exact Fin.snoc_castSucc (α := fun _ => V) v x _
      simp only [Fin.snoc_castSucc, h0, h1, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last]
      ring
    simp only [e, ← mul_sum]
    rw [ih (fun u w => ∑ v, B k w v * f u v)]
    refine sum_congr rfl fun u _ => ?_
    simp only [pB, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

/-- Closed walks. -/
theorem closed_sum (B : ℕ → Matrix V V ℝ) (k : ℕ) :
    ∑ x : Fin (k + 1) → V, ∏ i : Fin (k + 1), B i (x i) (x (i + 1)) = (pB B (k + 1)).trace := by
  have e : ∀ x : Fin (k + 1) → V, ∏ i : Fin (k + 1), B i (x i) (x (i + 1)) =
      (∏ i : Fin k, B i (x i.castSucc) (x i.succ)) * B k (x (Fin.last k)) (x 0) := by
    intro x
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [Fin.coeSucc_eq_succ]; rfl
    · rw [Fin.last_add_one]; rfl
  simp only [e]
  rw [path_sum B k (fun u v => B k v u)]
  simp only [Matrix.trace, Matrix.diag, pB, Matrix.mul_apply]

theorem sum_wk (A : Matrix V V ℝ) (k : ℕ) :
    ∑ x : Fin (k + 1) → V, wk A x = (mW A ^ (k + 1)).trace := by
  rw [← pB_const, ← closed_sum]; rfl

/-- Closed walks with one coincidence. -/
theorem sum_wk_pair (A : Matrix V V ℝ) (k : ℕ) (i j : Fin (k + 1)) (h : i < j) :
    ∑ x : Fin (k + 1) → V, (if x i = x j then wk A x else 0) =
      ∑ v, (mW A ^ (j.val - i.val)) v v * (mW A ^ (k + 1 - (j.val - i.val))) v v := by
  let P : V → Matrix V V ℝ := fun v => Matrix.single v v 1
  let B : V → ℕ → Matrix V V ℝ := fun v l => if l = i.val ∨ l = j.val then P v * mW A else mW A
  have hB : ∀ (v : V) (l : ℕ) (a b : V), B v l a b =
      (if l = i.val ∨ l = j.val then (if a = v then 1 else 0) else 1) * mW A a b := by
    intro v l a b
    simp only [B, P]
    split_ifs with h1 h2
    · subst h2; simp [Matrix.mul_apply, Matrix.single_apply]
    · rw [Matrix.mul_apply]
      simp [Matrix.single_apply, Ne.symm h2]
    · simp
  have e : ∀ x : Fin (k + 1) → V, (if x i = x j then wk A x else 0) =
      ∑ v, ∏ l : Fin (k + 1), B v l (x l) (x (l + 1)) := by
    intro x
    have q : ∀ v, ∏ l : Fin (k + 1), B v l (x l) (x (l + 1)) =
        (if x i = v ∧ x j = v then 1 else 0) * wk A x := by
      intro v
      simp only [hB, prod_mul_distrib]
      congr 1
      split_ifs with g
      · refine prod_eq_one fun l _ => ?_
        split_ifs with g1 g2
        · rfl
        · exfalso; apply g2
          rcases g1 with g1 | g1
          · rw [Fin.ext g1]; exact g.1
          · rw [Fin.ext g1]; exact g.2
        · rfl
      · rw [not_and_or] at g
        rcases g with g | g
        · exact prod_eq_zero (mem_univ i) (by simp [g])
        · exact prod_eq_zero (mem_univ j) (by simp [g])
    simp only [q, ← sum_mul]
    split_ifs with g
    · rw [g]; simp
    · have : ∀ v, ¬ (x i = v ∧ x j = v) := fun v hv => g (hv.1.trans hv.2.symm)
      simp [this]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [closed_sum]
  have ij : i.val < j.val := h
  have jk := j.isLt
  have split : pB (B v) (k + 1) = mW A ^ i.val * (P v * mW A ^ (j.val - i.val)) *
      (P v * mW A ^ (k + 1 - j.val)) := by
    have s1 : k + 1 = i.val + (j.val - i.val) + (k + 1 - j.val) := by omega
    have seg : ∀ (o a : ℕ), 0 < a → B v o = P v * mW A → (∀ l, 0 < l → l < a → B v (o + l) = mW A) →
        pB (fun l => B v (o + l)) a = P v * mW A ^ a := by
      intro o a ha h0 hl
      obtain ⟨b, rfl⟩ : ∃ b, a = 1 + b := ⟨a - 1, by omega⟩
      rw [pB_add, pB_congr (C := fun _ => mW A) b fun l hl' => hl (1 + l) (by omega) (by omega),
        pB_const]
      simp only [pB, Matrix.one_mul, add_zero, h0]
      rw [pow_add, pow_one, Matrix.mul_assoc]
    conv_lhs => rw [s1]
    rw [pB_add, pB_add, seg _ _ (by omega) (by simp [B]) fun l h1 h2 => by
      have a1 : i.val + l ≠ i.val := by omega
      have a2 : i.val + l ≠ j.val := by omega
      simp only [B, a1, a2, or_self, ite_false]]
    rw [show i.val + (j.val - i.val) = j.val by omega, seg _ _ (by omega) (by simp [B])
      fun l h1 h2 => by
        have a1 : j.val + l ≠ i.val := by omega
        have a2 : j.val + l ≠ j.val := by omega
        simp only [B, a1, a2, or_self, ite_false]]
    rw [pB_congr (C := fun _ => mW A) i.val fun l hl => by
      have a1 : l ≠ i.val := by omega
      have a2 : l ≠ j.val := by omega
      simp only [B, a1, a2, or_self, ite_false], pB_const]
  have sing : ∀ X Y : Matrix V V ℝ, (P v * X * (P v * Y)).trace = X v v * Y v v := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag, P, Matrix.mul_apply, Matrix.single_apply]
    simp [sum_mul, ite_and]
  rw [split, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc (P v) _ (mW A ^ i.val),
    sing, ← pow_add, show k + 1 - j.val + i.val = k + 1 - (j.val - i.val) by omega]

/-- The part of the count with one coincidence. -/
theorem sum_cn (A : Matrix V V ℝ) (k : ℕ) :
    2 * ∑ x : Fin (k + 1) → V, cn x * wk A x = (k + 1) * ∑ a ∈ range k,
      ∑ v, (mW A ^ (a + 1)) v v * (mW A ^ (k - a)) v v := by
  let g : ℕ → ℝ := fun a => ∑ v, (mW A ^ a) v v * (mW A ^ (k + 1 - a)) v v
  have gsym : ∀ a, a ≤ k + 1 → g (k + 1 - a) = g a := by
    intro a ha
    refine sum_congr rfl fun v _ => ?_
    rw [show k + 1 - (k + 1 - a) = a by omega, mul_comm]
  let h : Fin (k + 1) → ℝ := fun d => if d = 0 then 0 else g d.val
  have e1 : ∑ x : Fin (k + 1) → V, cn x * wk A x =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i < j then g (j.val - i.val) else 0 := by
    simp only [cn, sum_mul]
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · refine Eq.trans ?_ (sum_wk_pair A k i j hij)
      refine sum_congr rfl fun x _ => ?_
      by_cases q : x i = x j <;> simp [q, hij]
    · simp [hij]
  have e2 : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), h (j - i) =
      2 * ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i < j then g (j.val - i.val) else 0 := by
    have sw : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (if i < j then g (j.val - i.val) else 0) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if j < i then g (i.val - j.val) else 0 := sum_comm
    rw [two_mul]
    nth_rw 2 [sw]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with c | c | c
    · have n0 : j - i ≠ 0 := sub_ne_zero.mpr c.ne'
      simp only [h, n0, c, not_lt_of_gt c, ite_true, ite_false, add_zero]
      rw [Fin.sub_val_of_le c.le]
    · subst c; simp [h]
    · have n0 : j - i ≠ 0 := sub_ne_zero.mpr c.ne
      simp only [h, n0, c, not_lt_of_gt c, ite_true, ite_false, zero_add]
      have cv : j.val < i.val := c
      have iv := i.isLt
      rw [Fin.val_sub, ← gsym (i.val - j.val) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 1; omega
  have e3 : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), h (j - i) = (k + 1) * ∑ a ∈ range k, g (a + 1) := by
    have : ∀ i : Fin (k + 1), ∑ j : Fin (k + 1), h (j - i) = ∑ d, h d := fun i =>
      Equiv.sum_comp (Equiv.subRight i) h
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    congr 1
    rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range (fun a => g (a + 1))]
    simp [h, Fin.succ_ne_zero]
  rw [e1, ← e2, e3]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  rw [show k + 1 - (a + 1) = k - a by omega]

end SavchenkoEight
