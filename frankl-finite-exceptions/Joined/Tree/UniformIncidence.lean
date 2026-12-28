module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

variable {X Y : Type*}

/-- Uniform conditional draws agree in both orders when each direction has
constant fibre size. The test may depend on both endpoints. -/
theorem expect_regular_incidence (S : Finset X) (T : Finset Y)
    (R : X → Y → Prop) [DecidableRel R] {c d : ℕ}
    (hc : ∀ x ∈ S, (T.filter (R x)).card = c)
    (hd : ∀ y ∈ T, (S.filter (fun x => R x y)).card = d)
    (f : X → Y → ℝ) :
    (𝔼 x ∈ S, 𝔼 y ∈ T.filter (R x), f x y) =
      𝔼 y ∈ T, 𝔼 x ∈ S.filter (fun x => R x y), f x y := by
  have hsum (g : X → Y → ℝ) :
      (∑ x ∈ S, ∑ y ∈ T.filter (R x), g x y) =
        ∑ y ∈ T, ∑ x ∈ S.filter (fun x => R x y), g x y := by
    simp_rw [sum_filter]
    exact sum_comm
  have hcard : (S.card : ℝ) * c = (T.card : ℝ) * d := by
    have h := hsum (fun _ _ => 1)
    simp_rw [sum_const, nsmul_eq_mul, mul_one] at h
    have hleft : (∑ x ∈ S, ((T.filter (R x)).card : ℝ)) = (S.card : ℝ) * c := by
      rw [sum_congr rfl (fun x hx => congrArg (fun i : ℕ => (i : ℝ)) (hc x hx))]
      simp [nsmul_eq_mul]
    have hright : (∑ y ∈ T, ((S.filter (fun x => R x y)).card : ℝ)) = (T.card : ℝ) * d := by
      rw [sum_congr rfl (fun y hy => congrArg (fun i : ℕ => (i : ℝ)) (hd y hy))]
      simp [nsmul_eq_mul]
    rwa [hleft, hright] at h
  simp only [expect_eq_sum_div_card]
  have hleft : (∑ x ∈ S, (∑ y ∈ T.filter (R x), f x y) / ((T.filter (R x)).card : ℝ)) =
      (∑ x ∈ S, ∑ y ∈ T.filter (R x), f x y) / c := by
    rw [sum_div]
    exact sum_congr rfl (fun x hx => by rw [hc x hx])
  have hright :
      (∑ y ∈ T, (∑ x ∈ S.filter (fun x => R x y), f x y) /
          ((S.filter (fun x => R x y)).card : ℝ)) =
        (∑ y ∈ T, ∑ x ∈ S.filter (fun x => R x y), f x y) / d := by
    rw [sum_div]
    exact sum_congr rfl (fun y hy => by rw [hd y hy])
  rw [hleft, hright, hsum, div_div, div_div, mul_comm (c : ℝ), mul_comm (d : ℝ), hcard]

/-- A uniformly weighted sum of a Boolean event is its slice density. -/
theorem expect_indicator_eq {X : Type*} (S : Finset X) (E : X → Prop) [DecidablePred E] :
    (𝔼 x ∈ S, if E x then (1 : ℝ) else 0) = (S.filter E).card / (S.card : ℝ) := by
  rw [expect_eq_sum_div_card, sum_boole]

/-- Union bound for simultaneous rejection of distinct rows. The quadratic
estimate is written with ordered pairs, so it does not need a convention for
counting unordered pairs. -/
theorem twoRejected_expect_le {Ω : Type*} (S : Finset Ω) (b : ℕ)
    (reject : Ω → Fin b → Prop) [DecidableRel reject] (p : ℝ) (hp : 0 ≤ p)
    (hpair : ∀ i j : Fin b, i ≠ j →
      (𝔼 x ∈ S, if reject x i ∧ reject x j then (1 : ℝ) else 0) ≤ p) :
    (𝔼 x ∈ S, if 2 ≤ (univ.filter (reject x)).card then (1 : ℝ) else 0) ≤ (b : ℝ)^2 * p := by
  classical
  let f (x : Ω) (i j : Fin b) := if i ≠ j ∧ reject x i ∧ reject x j then (1 : ℝ) else 0
  have hf : ∀ x i j, 0 ≤ f x i j := by intros; simp [f]; split_ifs <;> norm_num
  have ht (x : Ω) :
      (if 2 ≤ (univ.filter (reject x)).card then (1 : ℝ) else 0) ≤ ∑ i, ∑ j, f x i j := by
    by_cases h : 2 ≤ (univ.filter (reject x)).card
    · rw [ite_eq_left h]
      have h' : 1 < (univ.filter (reject x)).card := h
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h'
      have hone : f x i j = 1 := by
        simp [f, hij, (mem_filter.mp hi).2, (mem_filter.mp hj).2]
      rw [← hone]
      exact (single_le_sum (fun j _ => hf x i j) (mem_univ j)).trans
        (single_le_sum (fun i _ => sum_nonneg fun j _ => hf x i j) (mem_univ i))
    · rw [ite_eq_right h]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => hf x i j
  refine (expect_le_expect fun x _ => ht x).trans ?_
  simp_rw [expect_sum_comm]
  have hmi (i j : Fin b) : (𝔼 x ∈ S, f x i j) ≤ p := by
    by_cases h : i = j
    · simpa [f, h] using hp
    · simpa [f, h] using hpair i j h
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => hmi i j).trans_eq (by
    simp [nsmul_eq_mul, pow_two]; ring)

end WindowTree
