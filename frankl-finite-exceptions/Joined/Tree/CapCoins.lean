module

public import Joined.Tree.CompletedMoments

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {Ω : Type*}

/-- Weights of the single private coin selecting the lower or upper
endpoint of an adjacent-integer cap. -/
def capCoinWeight (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1-θ

theorem cap_coin_normalized (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ b, 0 ≤ capCoinWeight θ b) ∧ (∑ b, capCoinWeight θ b) = 1 := by
  refine ⟨fun b => ?_,?_⟩
  · cases b
    · exact sub_nonneg.mpr hθ.2
    · exact hθ.1
  · simp [capCoinWeight]

/-- Extending any finite order experiment by a private cap coin leaves
its order marginal unchanged. The expectation of a cap test is exactly
the two terms in the cap comparison. -/
theorem cap_coin_expectation (S : Finset Ω) (w : Ω → ℝ)
    (F : Ω → Bool → ℝ) (θ : ℝ) :
    (∑ xb ∈ S ×ˢ (univ : Finset Bool), (w xb.1*capCoinWeight θ xb.2)*F xb.1 xb.2) =
      (1-θ)*(∑ x ∈ S, w x*F x false)+θ*(∑ x ∈ S, w x*F x true) := by
  rw [sum_product,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
  ring

/-- Pull the two cap mixtures back to a randomized signed rank, above
the same artificial clip bottom. -/
theorem signed_cap_rank (lo raw : ℤ) (h : lo ≤ raw) (c : ℕ) (b : Bool) :
    let cap := lo+(c : ℤ)+(if b then 1 else 0)
    encodeCutoff lo (min raw cap) = min (encodeCutoff lo raw) (if b then c+2 else c+1) := by
  intro cap
  have hc : lo ≤ cap := by dsimp [cap]; split <;> omega
  have e (z : ℤ) (hz : lo ≤ z) : ((encodeCutoff lo z : ℕ) : ℤ) = z-lo+1 := by
    rw [encodeCutoff,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (sub_nonneg.mpr hz)]
  have he := e (min raw cap) (le_min h hc)
  have hc' := e cap hc
  have hr := e raw h
  rcases le_total raw cap with hrc | hcr
  · rw [min_eq_left hrc] at he ⊢
    have hh : encodeCutoff lo raw ≤ if b then c+2 else c+1 := by
      cases b <;> simp only [cap,Bool.false_eq_true,ite_false,ite_true] at hrc ⊢
      all_goals
        apply Int.ofNat_le.mp
        push_cast
        rw [hr]
        omega
    rw [min_eq_left hh]
  · rw [min_eq_right hcr]
    have hc₀ : encodeCutoff lo cap = if b then c+2 else c+1 := by
      cases b <;> simp only [cap,Bool.false_eq_true,ite_false,ite_true] at hc' ⊢
      all_goals
        apply Int.ofNat_inj.mp
        push_cast
        omega
    rw [← hc₀,min_eq_right]
    exact Int.ofNat_le.mp (by omega)

/-- The centered moment expression of the cap comparison is the actual
weighted moment on the order and private-coin product space. -/
theorem capped_power_coin_law (S : Finset Ω) (w : Ω → ℝ) (X : Ω → ℕ)
    (cap : ℕ) (θ p m : ℝ) :
    (∑ xb ∈ S ×ˢ (univ : Finset Bool), (w xb.1*capCoinWeight θ xb.2) *
      |(min (X xb.1) (if xb.2 then cap+2 else cap+1) : ℕ)-m|^p) =
      cappedCenteredPower S w X cap θ p m := by
  rw [cap_coin_expectation S w (fun x b => |(min (X x) (if b then cap+2 else cap+1) : ℕ)-m|^p)]
  rfl

end WindowTree
