module

public import Joined.TrialMoment
public import Joined.TrialNormalizeAverage

@[expose] public section

open Finset
open scoped BigOperators NNReal
namespace Window.Pairs

theorem trial_success_tail {Γ Ω : Type*} (aggregates : Finset Γ) (orders : Γ → Finset Ω)
    (D : Γ → Ω → ℝ) (pass : Γ → Ω → Bool) (B : ℝ) (hB : 1 ≤ B)
    (ha : aggregates.Nonempty) (ho : ∀ a ∈ aggregates, (orders a).Nonempty)
    (hd : ∀ a ∈ aggregates, ∀ x ∈ orders a, 0 ≤ D a x ∧ D a x ≤ B) (z : ℤ) :
    let p (a : Γ) := ∑ x ∈ orders a, if pass a x then trialMass (orders a) (D a) x else 0
    |((𝔼 a ∈ aggregates, (p a + p a * (1-p a))).toNNReal : ℝ) - baseline z| ≤
      4*B*(𝔼 a ∈ aggregates, 𝔼 x ∈ orders a,
        |(if pass a x then (1 : ℝ) else 0) - baseline z|) := by
  intro p
  have hb (a) (h : a ∈ aggregates) : 0 ≤ p a ∧ p a ≤ 1 := by
    obtain ⟨hn,hu⟩ := trial_mass_probability _ _ (ho a h) (fun x hx => (hd a h x hx).1)
    constructor
    · exact sum_nonneg fun x hx => by split <;> [exact hn x hx; exact le_rfl]
    · exact le_trans (sum_le_sum fun x hx => by split <;> [exact le_rfl; exact hn x hx]) hu.le
  have hnn : 0 ≤ 𝔼 a ∈ aggregates, (p a + p a * (1-p a)) :=
    expect_nonneg fun a h => add_nonneg (hb a h).1
      (mul_nonneg (hb a h).1 (sub_nonneg.mpr (hb a h).2))
  rw [Real.coe_toNNReal _ hnn]
  have hh := expect_const ha (baseline z)
  conv_lhs => rw [← hh, ← expect_sub_distrib]
  rw [mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun a h => ?_)
  let f (x : Ω) := (if pass a x then (1 : ℝ) else 0) - baseline z
  let m := trialMass (orders a) (D a)
  have hdom := trial_expectation_domination (orders a) (D a) (fun x => |f x|) B hB
    (fun x hx => (hd a h x hx).2) (fun _ _ => abs_nonneg _)
  obtain ⟨hn,hu⟩ := trial_mass_probability _ _ (ho a h) (fun x hx => (hd a h x hx).1)
  have he : p a - baseline z = ∑ x ∈ orders a, m x * f x := by
    unfold f
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul]
    rw [show ∑ x ∈ orders a, m x = 1 from hu, one_mul]
  have h1 : |p a - baseline z| ≤ 2*B*((∑ x ∈ orders a, |f x|)/(orders a).card) := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hdom)
    intro x hx
    rw [abs_mul, abs_of_nonneg (show 0 ≤ m x from hn x hx)]
  have h2 : |p a + p a * (1-p a) - baseline z| ≤ 2 * |p a - baseline z| := by
    obtain ⟨h0,h1'⟩ := hb a h
    unfold baseline
    split
    · rw [abs_of_nonpos (sub_nonpos.mpr h1')]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [sub_zero, sub_zero, abs_of_nonneg h0]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  rw [expect_eq_sum_div_card]
  unfold f
  ring

end Window.Pairs
