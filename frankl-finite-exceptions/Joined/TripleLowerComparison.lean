module

public import Joined.TrialOrderLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_lower_comparison {Ω : Type*} [Fintype Ω] (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (Z X Y : Ω → ℤ) (A B : ℤ → Ω → ℤ)
    (hz : ∀ o, Z o ∈ Icc (l+l) (h+h)) (hx : ∀ o, X o ∈ Icc l h) (hy : ∀ o, Y o ∈ Icc l h)
    (hpass : ∀ i ∈ Ioc (l+l) (h+h), ∀ o, i ≤ A i o + B i o → i ≤ Z o)
    (hlaw : ∀ i ∈ Ioc (l+l) (h+h), ∀ f : ℤ → ℝ,
      (𝔼 o, (f (A i o)+f (B i o))) = 𝔼 o, (f (X o)+f (Y o)))
    (ψ : ℤ → ℝ) (hm : Antitone ψ) (hψ : ∀ i, 0 ≤ i → ψ i = 0) :
    (𝔼 o, ψ (Z o)) ≤ 𝔼 o, (ψ (X o+X o)+ψ (Y o+Y o)) := by
  let I := Ioc (l+l) (h+h)
  let F (i t : ℤ) := cutoffDifference t i * (ψ i-ψ (i-1))
  have he (t : ℤ) (ht : t ∈ Icc (l+l) (h+h)) : ψ t = ∑ i ∈ I, F i t := by
    have e := trial_window_weight_telescope _ _ t (add_nonpos hl hl) (add_nonneg hh hh)
      (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 ψ
    rw [hψ _ le_rfl,sub_zero] at e
    exact e
  have hd (t : ℤ) (ht : t ∈ Icc l h) := he (t+t)
    (mem_Icc.mpr ⟨add_le_add (mem_Icc.mp ht).1 (mem_Icc.mp ht).1,
      add_le_add (mem_Icc.mp ht).2 (mem_Icc.mp ht).2⟩)
  simp_rw [fun o => he _ (hz o),fun o => hd _ (hx o),fun o => hd _ (hy o),← sum_add_distrib]
  rw [expect_sum_comm,expect_sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← hlaw i hi (fun t => F i (t+t))]
  apply expect_le_expect
  intro o _
  have hp := hpass i hi o
  by_cases hi' : 0 < i
  · simp [F,hψ i hi'.le,hψ (i-1) (by omega)]
  have hm' := hm (show i-1 ≤ i by omega)
  simp only [F,cutoffDifference,baseline,if_pos (show i ≤ 0 by omega)]
  split_ifs <;> first | omega | linarith

end Window.Pairs
