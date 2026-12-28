module

public import Mathlib.Tactic
public import Joined.TrialMarkLink
public import Joined.TrialSplitDrift

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

-- Adapted from an earlier disjoint-pair averaging argument on this problem.
theorem uniform_disjoint_swap {α : Type*} [DecidableEq α]
    (M : Finset α) (a b : ℕ) (F : Finset α → Finset α → ℝ) :
    smean M a (fun A => smean (M \ A) b (F A)) =
      smean M b (fun B => smean (M \ B) a (fun A => F A B)) := by
  have h1 (a b : ℕ) (F : Finset α → Finset α → ℝ) :
      smean M a (fun A => smean (M \ A) b (F A)) =
        (∑ A ∈ M.powersetCard a, ∑ B ∈ (M \ A).powersetCard b, F A B) /
          (M.card.choose a * (M.card - a).choose b) := by
    simp only [smean_eq]
    rw [← div_div, sum_div, sum_div, sum_div]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
    rw [card_sdiff_of_subset hsub, hcard, div_right_comm]
  rw [h1, h1]
  congr 1
  · refine sum_comm' fun A B => ?_
    simp only [mem_powersetCard, subset_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3, h5⟩
    · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3, h5⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4.symm⟩, h5⟩
  · have e1 := Nat.choose_mul (n := M.card) (k := a + b) (s := a) (by omega)
    have e2 := Nat.choose_mul (n := M.card) (k := a + b) (s := b) (by omega)
    rw [Nat.add_sub_cancel_left] at e1
    rw [Nat.add_sub_cancel] at e2
    have e3 := Nat.choose_symm_add (a := a) (b := b)
    exact_mod_cast (e1.symm.trans (by rw [e3])).trans e2

private theorem uniform_complement_mean {α : Type*} [DecidableEq α]
    (M : Finset α) (b : ℕ) (hb : b ≤ M.card) (F : Finset α → ℝ) :
    smean M b (fun X => F (M \ X)) = smean M (M.card - b) F := by
  apply expect_bij' (fun X _ => M \ X) (fun Y _ => M \ Y)
  · intro X hX
    obtain ⟨hXM, hcard⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hXM, hcard]⟩
  · intro Y hY
    obtain ⟨hYM, hcard⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hYM, hcard]; omega⟩
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hY).1
  · intro X _
    rfl

/-- The block marginal after sampling a uniform aggregate and then a
uniform sub-block is the uniform slice of the original population. -/
theorem trial_uniform_subslice {α : Type*} [DecidableEq α]
    (M : Finset α) (k n : ℕ) (hkn : k ≤ n) (hn : n ≤ M.card) (f : Finset α → ℝ) :
    smean M n (fun A => smean A k f) = smean M k f := by
  have h := uniform_complement_mean M (M.card - n) (by omega) (fun A => smean A k f)
  rw [show M.card - (M.card - n) = n by omega] at h
  rw [← h, ← uniform_disjoint_swap M k (M.card - n) (fun A _ => f A)]
  refine (smean_congr fun A hAM hAk => smean_const ?_ _)
  rw [card_sdiff_of_subset hAM, hAk]
  omega

/-- The actual shared-label comparison averages first over the already
exposed labels and then over a uniform possible mark in their complement.
A containing second row and an avoiding second row have squared link error
at most 4/k times the global squared test norm. -/
theorem trial_mark_link_pool_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (g : Finset α → ℝ) :
    smean M a (fun R => 𝔼 x ∈ M \ R,
      (smean ((M \ R).erase x) (k - 1) (fun Y => g (insert x Y)) -
        smean ((M \ R).erase x) k g) ^ 2) ≤
      (4 / (k : ℝ)) * smean M k (fun Y => g Y ^ 2) := by
  have hA : a ≤ M.card := by omega
  have hpoint :
      smean M a (fun R => 𝔼 x ∈ M \ R,
        (smean ((M \ R).erase x) (k - 1) (fun Y => g (insert x Y)) -
          smean ((M \ R).erase x) k g) ^ 2) ≤
        smean M a (fun R => (4 / (k : ℝ)) * smean (M \ R) k (fun Y => g Y ^ 2)) := by
    apply smean_mono
    intro R hR hcard
    apply trial_mark_link_conditional_L2 (M \ R) k hk _ g
    rw [card_sdiff_of_subset hR, hcard]
    omega
  refine hpoint.trans_eq ?_
  rw [smean_mul_left, uniform_complement_mean M a hA (fun U => smean U k (fun Y => g Y ^ 2)),
    trial_uniform_subslice M k (M.card - a) (by omega) (by omega)]

end Window.Pairs

namespace Window.Pairs

/-- Cauchy–Schwarz with the actual marked-complement law bounds the
first-order shared-label correction by the product of the two test
scales. The multiplier F can include the coefficient of the mark. -/
theorem trial_mark_link_weighted_error {α : Type*} [DecidableEq α]
    (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (f : Finset α → α → ℝ) (g : Finset α → ℝ) (R E : ℝ)
    (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hf : smean M a (fun A => 𝔼 x ∈ M \ A, f A x ^ 2) ≤ R ^ 2)
    (hg : smean M k (fun Y => g Y ^ 2) ≤ E ^ 2) :
    |smean M a (fun A => 𝔼 x ∈ M \ A, f A x *
      (smean ((M \ A).erase x) (k - 1) (fun Y => g (insert x Y)) -
        smean ((M \ A).erase x) k g))| ≤ R * (2 * E / Real.sqrt k) := by
  let D (A : Finset α) (x : α) :=
    smean ((M \ A).erase x) (k - 1) (fun Y => g (insert x Y)) - smean ((M \ A).erase x) k g
  have hD : smean M a (fun A => 𝔼 x ∈ M \ A, D A x ^ 2) ≤ (4 / (k : ℝ)) * E ^ 2 :=
    (trial_mark_link_pool_L2 M a k hk hroom g).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hscale : 0 ≤ 2 * E / Real.sqrt k := by positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hR hscale)
  rw [sq_abs]
  have h := trial_nested_expect_cauchy (M.powersetCard a) (fun A => M \ A) f D
  change (smean M a (fun A => 𝔼 x ∈ M \ A, f A x * D A x)) ^ 2 ≤ _ at h
  refine h.trans ((mul_le_mul hf hD ?_ (sq_nonneg R)).trans_eq ?_)
  · exact smean_nonneg fun _ _ _ => expect_nonneg fun _ _ => sq_nonneg _
  · rw [mul_pow, div_pow, Real.sq_sqrt hk'.le]
    ring

end Window.Pairs
