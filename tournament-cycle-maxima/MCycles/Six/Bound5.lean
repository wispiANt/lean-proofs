module

public import MCycles.Six.Identity5
public import MCycles.Six.Parity

@[expose] public section

/-!
# The upper bound for 5-cycles, order 1 modulo 4

`exc = ∑_{i ≠ j} (M i j + 1)²`. The deficit is `5 (exc - 4 n (n - 1))` plus (5n² - 20n + 20) times
`sg`, minus `5 tau`.
-/

namespace SixGap
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The squared deviation of the off-diagonal entries of `M` from `-1`. -/
noncomputable def exc (A : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, if i = j then 0 else (mM A i j + 1) ^ 2

theorem IsSkew.S4_exc {A : Matrix V V ℚ} (h : IsSkew A) :
    S4 A = ord V ^ 2 * (ord V - 1) - 2 * sg A + exc A := by
  have e : ∀ i j, mM A i j ^ 2 = (if i = j then 0 else (mM A i j + 1) ^ 2)
      + (if i = j then ord V ^ 2 else 0) - 2 * mM A i j - 1 := by
    intro i j
    by_cases g : i = j
    · subst g; simp only [ite_true, h.M_diag]; ring
    · simp only [ite_eq_right g]; ring
  have t : ∑ i, ∑ j, mM A i j = sg A := by
    have := h.tot_A2
    simp only [tot] at this
    simp only [mM, Matrix.neg_apply, sum_neg_distrib, this, neg_neg]
  simp only [S4, exc, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, t, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

/-- The deficit. -/
theorem deficit (T : Tournament V) :
    ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14) - 160 * (T.cycleCount 5 : ℚ) =
    5 * (exc (sgn T) - 4 * ord V * (ord V - 1)) + (5 * ord V ^ 2 - 20 * ord V + 20) * sg (sgn T)
      - 5 * tau (sgn T) := by
  rw [five_cycles, (sgn_isSkew T).S4_exc]; ring

/-- The deficit vanishes for the matrix form of nearly doubly regular tournaments. -/
theorem deficit_eq_zero (T : Tournament V) (r : T.Regular)
    (m : ∀ i j, i ≠ j → (mM (sgn T) i j + 1) ^ 2 = 4) :
    ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14)
      - 160 * (T.cycleCount 5 : ℚ) = 0 := by
  have z : sg (sgn T) = 0 := (sg_eq_zero _).mpr ((regular_iff T).mp r)
  have q := (sgn_isSkew T).tau_le
  have q0 : 0 ≤ tau (sgn T) := sum_nonneg fun _ _ => sq_nonneg _
  have ex : exc (sgn T) = 4 * (ord V * (ord V - 1)) := by
    have : ∀ i j : V, (if i = j then (0 : ℚ) else (mM (sgn T) i j + 1) ^ 2) =
        4 - if i = j then 4 else 0 := by
      intro i j
      by_cases w : i = j
      · simp [w]
      · simp [w, m i j w]
    simp only [exc, this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul, ord]
    ring
  rw [z] at q
  rw [deficit, z, ex, show tau (sgn T) = 0 by linarith]; ring

section
variable (T : Tournament V) (hn : Fintype.card V % 4 = 1)
include hn

theorem exc_ge : 4 * (ord V * (ord V - 1) - 2 * (∑ i, odd2 T i) * (ord V - ∑ i, odd2 T i)) ≤
    exc (sgn T) := by
  have le : ∑ i, ∑ j, (4 * (1 - (odd2 T i - odd2 T j) ^ 2) - if i = j then 4 else 0) ≤
      exc (sgn T) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases g : i = j
    · subst g; simp
    · simp only [ite_eq_right g]; have := entry_ge T hn g; linarith
  have sq : ∀ i, odd2 T i ^ 2 = odd2 T i := by intro i; unfold odd2; split_ifs <;> norm_num
  have e : ∀ i j, 4 * (1 - (odd2 T i - odd2 T j) ^ 2) - (if i = j then (4 : ℚ) else 0) =
      4 - 4 * odd2 T i - 4 * odd2 T j + 8 * (odd2 T i * odd2 T j) - if i = j then 4 else 0 := by
    intro i j; linear_combination -4 * sq i - 4 * sq j
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, ← sum_mul] at le
  simp only [ord] at le ⊢
  linarith

theorem sg_ge : 4 * ∑ i, odd2 T i ≤ sg (sgn T) := by
  rw [mul_sum]; exact sum_le_sum fun i _ => rs_sq_ge T hn i

theorem tau_le : 4 * tau (sgn T) ≤ ord V * sg (sgn T) ^ 2 := by
  have h := sgn_isSkew T
  have a : ∑ j, |rs (sgn T) j| ≤ sg (sgn T) / 2 := by
    have := sum_le_sum fun i (_ : i ∈ univ) => abs_rs_le T hn i
    rw [← mul_sum] at this
    have e : sg (sgn T) = ∑ i, rs (sgn T) i ^ 2 := rfl
    linarith
  have b : ∀ i, rt (sgn T) i ^ 2 ≤ (sg (sgn T) / 2) ^ 2 := by
    intro i
    have : |rt (sgn T) i| ≤ sg (sgn T) / 2 := by
      refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun j _ => ?_) a)
      rw [abs_mul]
      have : |sgn T i j| ≤ 1 := by
        by_cases g : i = j
        · subst g; simp [h.diag]
        · rw [← abs_one]; exact sq_le_sq.mp (by rw [pow_two, h.sq i j g]; norm_num)
      exact mul_le_of_le_one_left (abs_nonneg _) this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have c := sum_le_sum fun i (_ : i ∈ univ) => b i
  rw [sum_const, card_univ, nsmul_eq_mul] at c
  have e : tau (sgn T) = ∑ i, rt (sgn T) i ^ 2 := rfl
  rw [e, ord]; linarith

omit hn in
theorem odd2_nat : ∃ r : ℕ, ∑ i, odd2 T i = r := by
  refine ⟨(univ.filter fun i => ¬ (4 : ℤ) ∣ rsZ T i).card, ?_⟩
  rw [card_filter]; push_cast
  exact sum_congr rfl fun i _ => by unfold odd2; split_ifs <;> simp_all

/-- The deficit controls `sg` for every order `n ≥ 9`. -/
theorem deficit_ge (h9 : 9 ≤ Fintype.card V) :
    sg (sgn T) + 5 * (exc (sgn T) - 4 * (ord V * (ord V - 1)
      - 2 * (∑ i, odd2 T i) * (ord V - ∑ i, odd2 T i))) ≤
    ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14) - 160 * (T.cycleCount 5 : ℚ) := by
  rw [deficit]
  have s := sg_ge T hn
  have q := (sgn_isSkew T).tau_le
  have q' := tau_le T hn
  have s0 := sg_nonneg (sgn T)
  obtain ⟨r, hr⟩ := odd2_nat T
  rw [hr] at s ⊢
  have r0 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  rcases (show Fintype.card V = 9 ∨ 13 ≤ Fintype.card V by omega) with e | e
  · have o : ord V = 9 := by rw [ord, e]; norm_num
    rw [o] at q q' ⊢
    suffices sg (sgn T) + 5 * tau (sgn T) + 40 * r * (9 - r) ≤ 245 * sg (sgn T) by linarith
    rcases le_or_gt (sg (sgn T)) 8 with l | l
    · have : 5 * tau (sgn T) ≤ 90 * sg (sgn T) := by nlinarith
      have : (r : ℚ) * (9 - r) ≤ 8 * r := by
        rcases Nat.eq_zero_or_pos r with z | z
        · subst z; norm_num
        · have : (1 : ℚ) ≤ r := by exact_mod_cast z
          nlinarith
      linarith
    · obtain ⟨z, hz⟩ := sg_int T
      have l9 : 9 ≤ sg (sgn T) := by
        rw [hz] at l ⊢
        have : (8 : ℤ) < z := by exact_mod_cast l
        exact_mod_cast (show (9 : ℤ) ≤ z by omega)
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with x | x | x | x
      · subst x; norm_num; linarith
      · subst x; norm_num; linarith
      · subst x; norm_num; linarith
      · have : (3 : ℚ) ≤ r := by exact_mod_cast x
        nlinarith
  · have o : (13 : ℚ) ≤ ord V := by rw [ord]; exact_mod_cast e
    have K : 1 ≤ 5 / 2 * ord V ^ 2 - 55 / 2 * ord V + 20 := by nlinarith
    have := mul_le_mul_of_nonneg_right K s0
    have := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ ord V)
    nlinarith [sq_nonneg (r : ℚ)]

/-- Equality forces regularity and `|M i j + 1| = 2` off the diagonal. -/
theorem deficit_nonneg (h9 : 9 ≤ Fintype.card V) :
    0 ≤ ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14)
      - 160 * (T.cycleCount 5 : ℚ) ∧
    (ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14)
      - 160 * (T.cycleCount 5 : ℚ) = 0 ↔
      T.Regular ∧ ∀ i j, i ≠ j → (mM (sgn T) i j + 1) ^ 2 = 4) := by
  have d := deficit_ge T hn h9
  have g := exc_ge T hn
  have s0 := sg_nonneg (sgn T)
  refine ⟨by linarith, fun e => ?_, fun ⟨r, m⟩ => ?_⟩
  · have z : sg (sgn T) = 0 := by linarith
    have od : ∀ i, odd2 T i = 0 := by
      intro i
      have a := rs_sq_ge T hn i
      rw [(sg_eq_zero _).mp z i] at a
      have : 0 ≤ odd2 T i := by unfold odd2; split_ifs <;> norm_num
      linarith
    have q := (sgn_isSkew T).tau_le
    have q0 : 0 ≤ tau (sgn T) := sum_nonneg fun _ _ => sq_nonneg _
    have x := deficit T
    rw [z] at q x
    have ex : exc (sgn T) = 4 * (ord V * (ord V - 1)) := by linarith
    refine ⟨(regular_iff T).mpr ((sg_eq_zero _).mp z), ?_⟩
    have ge : ∀ i j, (if i = j then (0 : ℚ) else 4) ≤
        if i = j then 0 else (mM (sgn T) i j + 1) ^ 2 := by
      intro i j
      by_cases w : i = j
      · simp [w]
      · have := entry_ge T hn w
        rw [od i, od j] at this
        simp only [ite_eq_right w]; linarith
    have tot4 : ∑ i : V, ∑ j : V, (if i = j then (0 : ℚ) else 4) = exc (sgn T) := by
      have : ∀ i j : V, (if i = j then (0 : ℚ) else 4) = 4 - if i = j then 4 else 0 := by
        intro i j; split_ifs <;> norm_num
      rw [ex]
      simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
        nsmul_eq_mul, ord]
      ring
    have r1 := (sum_eq_sum_iff_of_le fun i _ => sum_le_sum fun j _ => ge i j).mp tot4
    intro i j w
    have r2 := (sum_eq_sum_iff_of_le fun j _ => ge i j).mp (r1 i (mem_univ i)) j (mem_univ j)
    simpa [w] using r2.symm
  · exact deficit_eq_zero T r m

end
end SixGap
