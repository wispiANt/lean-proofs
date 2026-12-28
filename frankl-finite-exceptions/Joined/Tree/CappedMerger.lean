module

public import Joined.Tree.CapConvexOrder

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- Couple the repaired greedy cutoff Y with the actual parent X.
After translating the bottom rank to one, cap the parent with an
independent adjacent-integer rounding. Its mean equals the repaired
greedy mean and its convex moments are at most those of Y. -/
theorem capped_parent_comparison (S : Finset Ω) (μ : Ω → ℝ)
    (X Y : Ω → ℕ) (n : ℕ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hnorm : ∑ x ∈ S, μ x = 1)
    (hX : ∀ x ∈ S, X x ≤ n) (hY : ∀ x ∈ S, 1 ≤ Y x ∧ Y x ≤ X x) :
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
        θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ)) = ∑ x ∈ S, μ x * Y x ∧
      ∀ f : ℕ → ℝ, Monotone (fun i => f (i+1)-f i) →
        (1-θ)*(∑ x ∈ S, μ x * f (min (X x) (cap+1))) +
          θ*(∑ x ∈ S, μ x * f (min (X x) (cap+2))) ≤ ∑ x ∈ S, μ x * f (Y x) := by
  let m := ∑ x ∈ S, μ x * (Y x : ℝ)
  have h₀ : (1 : ℝ) ≤ m := by
    rw [← hnorm]
    exact sum_le_sum fun x hx => le_mul_of_one_le_right (hμ x hx) (by exact_mod_cast (hY x hx).1)
  have h₁ : m ≤ ∑ x ∈ S, μ x * ((X x : ℤ) : ℝ) := by
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (by exact_mod_cast (hY x hx).2) (hμ x hx)
  have hs : S.Nonempty := by
    by_contra! h
    simp [h] at hnorm
  obtain ⟨x,hx⟩ := hs
  have hn : 1 ≤ n := (hY x hx).1.trans ((hY x hx).2.trans (hX x hx))
  have hX' (z : Ω) (hz : z ∈ S) : (X z : ℤ) ∈ Set.Icc 1 (n : ℤ) := by
    exact ⟨by exact_mod_cast (hY z hz).1.trans (hY z hz).2, by exact_mod_cast hX z hz⟩
  obtain ⟨c,hc,θ,hθ,hm⟩ := randomized_cap_mean S μ (fun x => (X x : ℤ)) 1 n
    (by exact_mod_cast hn) hX' hnorm m (by simpa using h₀) (by simpa using h₁)
  let cap := c.toNat - 1
  have hc₁ : (1 : ℤ) ≤ c := (mem_Icc.mp hc).1
  have hcN : (cap + 1 : ℤ) = c := by
    have hc' : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hnat : cap + 1 = c.toNat := by dsimp [cap]; omega
    exact_mod_cast (show ((cap+1 : ℕ) : ℤ) = c from (congrArg (fun z : ℕ => (z : ℤ)) hnat).trans hc')
  have hcN₂ : (cap + 2 : ℤ) = c+1 := by omega
  have hcap (z : ℕ) : cappedMean S μ (fun x => (X x : ℤ)) z =
      ∑ x ∈ S, μ x * (min (X x) z : ℕ) := by
    unfold cappedMean
    refine sum_congr rfl fun x _ => ?_
    simp [Int.cast_min, Nat.cast_min]
  change (1-θ)*cappedMean S μ (fun x => (X x : ℤ)) c +
    θ*cappedMean S μ (fun x => (X x : ℤ)) (c+1) = m at hm
  rw [← hcN₂, ← hcN] at hm
  change (1-θ)*cappedMean S μ (fun x => (X x : ℤ)) ((cap+1 : ℕ) : ℤ) +
    θ*cappedMean S μ (fun x => (X x : ℤ)) ((cap+2 : ℕ) : ℤ) = m at hm
  rw [hcap, hcap] at hm
  refine ⟨cap, θ, hθ, hm, ?_⟩
  intro f hf
  apply randomized_cap_convex_order S μ X Y n cap θ f hμ hX
    (fun z hz => (hY z hz).2.trans (hX z hz)) ?_ hm hf
  intro i _
  exact sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
      (mem_filter.mp hz).2.trans_le (hY z (mem_filter.mp hz).1).2⟩)
    (fun z hz _ => hμ z (mem_filter.mp hz).1)

/-- Local capped merger. A failed repair can cost at most the clip
width, and the capped parent preserves the repaired mean and improves
every convex finite moment. -/
theorem capped_greedy_merge (S : Finset Ω) (μ : Ω → ℝ)
    (X greedy : Ω → ℕ) (n : ℕ) (artificial fail : Ω → Prop)
    [DecidablePred artificial] [DecidablePred fail]
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hnorm : ∑ x ∈ S, μ x = 1)
    (hX : ∀ x ∈ S, 1 ≤ X x ∧ X x ≤ n) (hg : ∀ x ∈ S, 1 ≤ greedy x ∧ greedy x ≤ n)
    (hsuccess : ∀ x ∈ S, (¬ artificial x ∨ ¬ fail x) → greedy x ≤ X x) :
    let Y := fun x => if artificial x ∧ fail x then 1 else greedy x
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let mean := (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
        θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ))
      mean = (∑ x ∈ S, μ x * Y x) ∧
      (∑ x ∈ S, μ x * greedy x) ≤ mean + ((n-1 : ℕ) : ℝ) * (∑ x ∈ S.filter fail, μ x) ∧
      ∀ f : ℕ → ℝ, Monotone (fun i => f (i+1)-f i) →
        (1-θ)*(∑ x ∈ S, μ x * f (min (X x) (cap+1))) +
          θ*(∑ x ∈ S, μ x * f (min (X x) (cap+2))) ≤ ∑ x ∈ S, μ x * f (Y x) := by
  intro Y
  have hY (x : Ω) (hx : x ∈ S) : 1 ≤ Y x ∧ Y x ≤ X x := by
    dsimp [Y]
    split_ifs with h
    · exact ⟨le_rfl, (hX x hx).1⟩
    · have hh : ¬ artificial x ∨ ¬ fail x := by
        by_cases ha : artificial x
        · exact Or.inr (fun hf => h ⟨ha,hf⟩)
        · exact Or.inl ha
      exact ⟨(hg x hx).1, hsuccess x hx hh⟩
  obtain ⟨cap,θ,hθ,hmean,horder⟩ := capped_parent_comparison S μ X Y n hμ hnorm
    (fun x hx => (hX x hx).2) hY
  refine ⟨cap,θ,hθ,hmean,?_,horder⟩
  rw [hmean, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  by_cases hf : fail x
  · rw [ite_eq_left hf]
    have hh : (greedy x : ℝ) ≤ (Y x : ℝ) + ((n-1 : ℕ) : ℝ) := by
      have h := (hg x hx).2
      have hy := (hY x hx).1
      exact_mod_cast (show greedy x ≤ Y x+(n-1) by omega)
    exact (mul_le_mul_of_nonneg_left hh (hμ x hx)).trans_eq (by ring)
  · simp only [Y, hf, and_false, ite_false, add_zero, le_rfl]

end WindowTree
