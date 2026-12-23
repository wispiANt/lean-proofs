module

public import YS.Rounding
public import YS.CertData
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The factor 0.545

A mixture of 18 laws on the 480 points `s / 481`. Each law has constant masses on 30 blocks of 16
points. The masses are explicit rational data, rounded to multiples of `1 / 1000`
of the law. All checks are kernel computations. -/

namespace YusterSharp

open Finset

lemma count_eq (y : ℕ) : ∑ j ∈ range 16, ∑ j' ∈ range 16,
    (if j' + 16 ≤ j + y then 1 else 0) = tb y := by
  rcases lt_or_ge y 32 with h | h
  · exact tab_eq y (mem_range.2 h)
  · have h1 : tb y = tb 31 := by
      simp only [tb]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show tab.length ≤ y from h)]
      rfl
    rw [h1, ← tab_eq 31 (by simp)]
    refine sum_congr rfl fun j hj => sum_congr rfl fun j' hj' => ?_
    have := mem_range.1 hj; have := mem_range.1 hj'
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]

lemma acc_eq (l : List ℕ) (y : ℕ) :
    acc l y = ∑ d ∈ range l.length, l.getD d 0 * tb (y - 16 * d) := by
  induction l generalizing y with
  | nil => simp [acc]
  | cons p l ih =>
    rw [acc, List.length_cons, sum_range_succ', ih, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, tsub_zero]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [show y - 16 - 16 * d = y - 16 * (d + 1) by omega]

/-- The count in blocks. -/
lemma blocks (n : ℕ) : ∑ a ∈ range 30, ∑ b ∈ range 30, cq a b *
    ∑ j ∈ range 16, ∑ j' ∈ range 16, (if 16 * b + j' + 481 ≤ 16 * a + j + n then 1 else 0) =
      acc diffs (n - 1) := by
  have h1 : ∀ a ∈ range 30, ∀ b ∈ range 30, ∑ j ∈ range 16, ∑ j' ∈ range 16,
      (if 16 * b + j' + 481 ≤ 16 * a + j + n then 1 else 0) = tb (n - 1 - 16 * (b + 29 - a)) := by
    intro a ha b hb
    have := mem_range.1 ha; have := mem_range.1 hb
    rw [← count_eq]
    refine sum_congr rfl fun j hj => sum_congr rfl fun j' hj' => ?_
    have := mem_range.1 hj; have := mem_range.1 hj'
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have h2 : ∀ a ∈ range 30, ∀ b ∈ range 30, cq a b * tb (n - 1 - 16 * (b + 29 - a)) =
      ∑ d ∈ range 59, (if b + 29 - a = d then cq a b else 0) * tb (n - 1 - 16 * d) := by
    intro a ha b hb
    have := mem_range.1 ha; have := mem_range.1 hb
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [h1 a ha b hb, h2 a ha b hb],
    acc_eq, show diffs.length = 59 from rfl]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← diffs_eq d hd, sum_mul]
  exact sum_congr rfl fun a _ => (sum_mul _ _ _).symm

/-- **The certificate.** -/
theorem admFin_545 : AdmFin 0.545 := by
  classical
  let φ : Fin 30 × Fin 16 → ℝ := fun s => (16 * s.1 + s.2 : ℕ) / 481
  let p : Fin 18 → Fin 30 × Fin 16 → ℝ := fun i s => cm i s.1 / 16000
  let q : Fin 18 → ℝ := fun i => cw i / 1000
  have hq0 : ∀ i, 0 ≤ q i := fun i => by positivity
  have hp0 : ∀ i s, 0 ≤ p i s := fun i s => by positivity
  have hq1 : ∑ i, q i = 1 := by
    rw [← sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range, sum_cw]; norm_num
  have hp1 : ∀ i, ∑ s, p i s = 1 := by
    intro i
    simp only [p]
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (cm i),
      sum_cm i (mem_range.2 i.2)]
    norm_num
  refine ⟨Fin 18, Fin 30 × Fin 16, inferInstance, inferInstance, q, p, φ, hq0, hq1, hp0, hp1,
    fun s => ⟨by positivity, ?_⟩, fun e he => ?_⟩
  · have := s.1.2; have := s.2.2
    rw [div_lt_one (by norm_num)]
    exact_mod_cast (show 16 * s.1.1 + s.2.1 < 481 by omega)
  have hlow1 : ∀ i, lowProb φ (p i) e ≤ 1 := by
    intro i
    calc _ ≤ ∑ s, ∑ t, p i s * p i t := sum_le_sum fun s _ => sum_le_sum fun t _ =>
          mul_le_of_le_one_right (mul_nonneg (hp0 _ _) (hp0 _ _)) (by split_ifs <;> norm_num)
      _ = 1 := by rw [← sum_mul_sum, hp1, one_mul]
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊481 * (1 + e)⌋₊ := ⟨_, rfl⟩
  have he0 : 0 ≤ 481 * (1 + e) := by linarith
  have hne : (n : ℝ) ≤ 481 * (1 + e) := hn ▸ Nat.floor_le he0
  rcases le_or_gt 962 n with h962 | h962
  · have h1 : (962 : ℝ) ≤ n := by exact_mod_cast h962
    calc _ ≤ ∑ i, q i := sum_le_sum fun i _ => mul_le_of_le_one_right (hq0 i) (hlow1 i)
      _ ≤ _ := by rw [hq1]; linarith
  have hcond : ∀ s t : Fin 30 × Fin 16, φ t - φ s ≤ e ↔
      16 * t.1.1 + t.2.1 + 481 ≤ 16 * s.1.1 + s.2.1 + n := by
    intro s t
    simp only [φ]
    rw [hn, ← sub_div, div_le_iff₀ (by norm_num), add_comm _ ⌊_⌋₊, ← Nat.floor_add_natCast he0,
      Nat.le_floor_iff (by positivity)]
    push_cast
    constructor <;> intro h <;> linarith
  have hsum : ∑ i, q i * lowProb φ (p i) e = (acc diffs (n - 1) : ℕ) / (1000 * 16000 ^ 2) := by
    have h1 : ∀ i : Fin 18, ∑ s : Fin 30 × Fin 16, ∑ t : Fin 30 × Fin 16, cm i s.1 * cm i t.1 *
        (if 16 * t.1.1 + t.2.1 + 481 ≤ 16 * s.1.1 + s.2.1 + n then 1 else 0) =
        ∑ a ∈ range 30, ∑ b ∈ range 30, cm i a * cm i b * ∑ j ∈ range 16, ∑ j' ∈ range 16,
          (if 16 * b + j' + 481 ≤ 16 * a + j + n then 1 else 0) := by
      intro i
      simp only [Fintype.sum_prod_type, Finset.sum_range, mul_sum]
      exact sum_congr rfl fun a _ => sum_comm
    have h2 : ∀ i, q i * lowProb φ (p i) e = ((cw i * ∑ a ∈ range 30, ∑ b ∈ range 30,
        cm i a * cm i b * ∑ j ∈ range 16, ∑ j' ∈ range 16,
          (if 16 * b + j' + 481 ≤ 16 * a + j + n then 1 else 0) : ℕ) : ℝ) / (1000 * 16000 ^ 2) := by
      intro i
      rw [← h1 i]
      simp only [q, p, lowProb, hcond]
      push_cast
      have h3 : ∀ a b c : ℝ, a / 16000 * (b / 16000) * c = a * b * c / 16000 ^ 2 := by
        intros; ring
      simp only [h3, ← sum_div]
      ring
    rw [sum_congr rfl fun i _ => h2 i, ← sum_div, ← Nat.cast_sum]
    refine congrArg (fun z : ℕ => (z : ℝ) / (1000 * 16000 ^ 2)) (Eq.trans ?_ (blocks n))
    rw [Fin.sum_univ_eq_sum_range (fun i => cw i * ∑ a ∈ range 30, ∑ b ∈ range 30,
        cm i a * cm i b * ∑ j ∈ range 16, ∑ j' ∈ range 16,
          (if 16 * b + j' + 481 ≤ 16 * a + j + n then 1 else 0)) 18]
    simp only [mul_sum (range 30)]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [cq, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  have h1 := acc_le n (mem_range.2 h962)
  have h2 : ((acc diffs (n - 1) : ℕ) : ℝ) * 481000 ≤ 545 * n * (1000 * 16000 ^ 2) := by
    exact_mod_cast h1
  have h3 : ((acc diffs (n - 1) : ℕ) : ℝ) / (1000 * 16000 ^ 2) ≤ 545 * n / 481000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact h2
  refine h3.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith

end YusterSharp
