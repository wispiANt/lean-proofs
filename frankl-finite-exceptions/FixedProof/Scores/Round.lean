module

public import Joined.Last.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic

@[expose] public section

/-! Lemma 46: a monotone vector that is nearly integral, nearly at most `1` and nearly nonnegative (with the sign of the side) is close to
the indicators of an end segment of `[m]` and an initial segment outside. -/
open Finset

namespace Last.Sc
variable {n m : ℕ}

/-- `y_x = c_x` inside, `-c_x` outside -/
noncomputable def ysign (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ := if x.val < m then c x else -c x

/-- the end segment `[a, m)` with `+1` and the initial segment `[m, b)` with `-1` -/
noncomputable def step (m a b : ℕ) (x : Fin n) : ℝ := (if a ≤ x.val ∧ x.val < m then 1 else 0) - if m ≤ x.val ∧ x.val < b then 1 else 0

theorem segments (hm : m ≤ n) {c : Fin n → ℝ} (hc : MonoSides m c) : ∃ a b : ℕ, a ≤ m ∧ m ≤ b ∧ b ≤ n ∧
    ∀ x : Fin n, (ysign m c x - if 1 / 2 < ysign m c x then 1 else 0) ^ 2 = (c x - step m a b x) ^ 2 := by
  classical
  let I : Finset (Fin n) := univ.filter fun x => x.val < m ∧ c x ≤ 1 / 2
  let O : Finset (Fin n) := univ.filter fun x => m ≤ x.val ∧ 1 / 2 < -c x
  let a := I.sup fun x => x.val + 1
  let b := max m (O.sup fun x => x.val + 1)
  have ha : ∀ x : Fin n, x.val < m → (a ≤ x.val ↔ 1 / 2 < c x) := fun x hx => by
    constructor
    · intro h; by_contra h'
      have : x.val + 1 ≤ a := le_sup (f := fun x : Fin n => x.val + 1) (show x ∈ I by simp only [I, mem_filter, mem_univ, true_and]; exact ⟨hx, not_lt.mp h'⟩)
      omega
    · intro h
      refine Finset.sup_le fun z hz => ?_
      simp only [I, mem_filter, mem_univ, true_and] at hz
      by_contra h'
      have := hc x z (Fin.le_def.mpr (by omega)) ⟨fun _ => hz.1, fun _ => hx⟩
      linarith [hz.2]
  have hb : ∀ x : Fin n, m ≤ x.val → (x.val < b ↔ 1 / 2 < -c x) := fun x hx => by
    constructor
    · intro h
      have h1 : x.val < O.sup fun x => x.val + 1 := by
        rcases lt_max_iff.mp h with h | h
        · omega
        · exact h
      obtain ⟨z, hz, h2⟩ := Finset.lt_sup_iff.mp h1
      simp only [O, mem_filter, mem_univ, true_and] at hz
      have := hc x z (Fin.le_def.mpr (by omega)) (by omega)
      linarith [hz.2]
    · intro h
      have : x.val + 1 ≤ O.sup fun x => x.val + 1 := le_sup (f := fun x : Fin n => x.val + 1) (show x ∈ O by simp only [O, mem_filter, mem_univ, true_and]; exact ⟨hx, h⟩)
      exact lt_max_of_lt_right (by omega)
  refine ⟨a, b, Finset.sup_le fun x hx => ?_, le_max_left _ _, max_le hm (Finset.sup_le fun x _ => x.2), fun x => ?_⟩
  · simp only [I, mem_filter, mem_univ, true_and] at hx; omega
  · unfold ysign step
    by_cases h : x.val < m
    · have h1 := ha x h
      by_cases h2 : 1 / 2 < c x
      · simp only [h, h2, h1.mpr h2, not_le.mpr h, false_and, and_self, ite_true, ite_false]; norm_num
      · have : ¬ a ≤ x.val := fun h' => h2 (h1.mp h')
        simp only [h, h2, this, not_le.mpr h, false_and, ite_true, ite_false]
        norm_num
    · have h0 := not_lt.mp h
      have h1 := hb x h0
      by_cases h2 : 1 / 2 < -c x
      · simp only [h, h0, h2, h1.mpr h2, and_false, and_self, ite_true, ite_false]; ring
      · have : ¬ x.val < b := fun h' => h2 (h1.mp h')
        simp only [h, h2, this, and_false, ite_false]; ring

/-- one label: `y` from `c`, `y₀` from `c⁰` -/
theorem round_one {y y₀ : ℝ} (h1 : y₀ ≤ 5 / 4) : (y - if 1 / 2 < y then 1 else 0) ^ 2 ≤
    (y - round y) ^ 2 + 4 * (y - y₀) ^ 2 + if y₀ < -(1 / 4) then 2 * y₀ ^ 2 else 0 := by
  have n0 : (0 : ℝ) ≤ if y₀ < -(1 / 4) then 2 * y₀ ^ 2 else 0 := by split_ifs <;> positivity
  have r0 := sq_nonneg (y - round y)
  have d0 := sq_nonneg (y - y₀)
  split_ifs with h2 h3 h3
  · nlinarith
  · rcases lt_or_ge y (3 / 2) with h4 | h4
    · have : round y = 1 := by rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; linarith
    · have : y - 1 ≤ 2 * (y - y₀) := by linarith
      nlinarith
  · nlinarith [sq_nonneg (y - 2 * y₀)]
  · rcases le_or_gt (-(1 / 2)) y with h4 | h4
    · rcases (not_lt.mp h2).eq_or_lt with h5 | h5
      · have a1 := abs_sub_round y
        have : (y - round y) ^ 2 = 1 / 4 := by
          have : round y = 1 := by rw [round_eq, Int.floor_eq_iff, h5]; norm_num
          rw [this, h5]; norm_num
        rw [this, h5]; nlinarith [sq_nonneg (1 / 2 - y₀)]
      · have : round y = 0 := by
          rw [round_eq, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        rw [this]; push_cast; linarith
    · have : -y ≤ 2 * (y₀ - y) := by linarith [not_lt.mp h3]
      nlinarith

/-- **Lemma 46** with explicit errors. `c` is monotone on the sides, `y⁰ ≤ 5/4`, and then
`Σ (c⁰ - 1_{H_B} + 1_{H_O})² ≤ 2 Σ dist(c, ℤ)² + 10 ‖c - c⁰‖² + 4 Σ_{y⁰ < -1/4} (y⁰)²`. -/
theorem lemma46 (hm : m ≤ n) {c c₀ : Fin n → ℝ} (hc : MonoSides m c) (h1 : ∀ x, ysign m c₀ x ≤ 5 / 4) :
    ∃ a b : ℕ, a ≤ m ∧ m ≤ b ∧ b ≤ n ∧ ∑ x, (c₀ x - step m a b x) ^ 2 ≤ 2 * ∑ x, (c x - round (c x)) ^ 2 + 10 * normSq (fun x => c x - c₀ x) +
      4 * ∑ x ∈ univ.filter (fun x => ysign m c₀ x < -(1 / 4)), ysign m c₀ x ^ 2 := by
  obtain ⟨a, b, ha, hb, hbn, H⟩ := segments hm hc
  refine ⟨a, b, ha, hb, hbn, ?_⟩
  unfold normSq
  rw [sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have k := round_one (y := ysign m c x) (h1 x)
  rw [H] at k
  have e1 : (ysign m c x - ysign m c₀ x) ^ 2 = (c x - c₀ x) ^ 2 := by unfold ysign; split_ifs <;> ring
  have e2 : (ysign m c x - round (ysign m c x)) ^ 2 ≤ (c x - round (c x)) ^ 2 := by
    rw [← sq_abs, ← sq_abs (c x - _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold ysign; split_ifs
    · exact le_rfl
    · refine (round_le (-c x) (-round (c x))).trans_eq ?_
      push_cast; rw [← abs_neg]; congr 1; ring
  rw [e1] at k
  have k2 : (c₀ x - step m a b x) ^ 2 ≤ 2 * (c x - step m a b x) ^ 2 + 2 * (c x - c₀ x) ^ 2 := by nlinarith [sq_nonneg (c x - step m a b x + (c x - c₀ x))]
  have k3 : 4 * (if ysign m c₀ x < -(1 / 4) then ysign m c₀ x ^ 2 else 0) = 2 * if ysign m c₀ x < -(1 / 4) then 2 * ysign m c₀ x ^ 2 else 0 := by
    split_ifs <;> ring
  rw [k3]; linarith

end Last.Sc
