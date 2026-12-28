module

public import Joined.TrialReadLaw
public import Joined.TrialReorderAggregate

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_read_family {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (Z : Finset ℤ) (s t : ℤ → ℤ)
    (hfit : ∀ z ∈ Z, TrialReadFits A B l h (s z) (t z))
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f) :
    ∃ X : ℤ → Equiv.Perm α × Equiv.Perm β → ℤ, ∀ z ∈ Z,
      (∀ p, X z p ∈ Icc l h) ∧
      (∀ p, ∀ i ∈ Icc l h, let R := trialRead A B front (s z) (t z) p i
        f i R.1 R.2 = true ↔ i ≤ X z p) ∧
      ∀ {Ω : Type*} (O : Finset Ω), O.Nonempty →
        ∀ (σ : Ω → Equiv.Perm α) (ρ : Ω → Equiv.Perm β) (ψ : ℤ → ℝ),
        (𝔼 p : Equiv.Perm α × Equiv.Perm β, 𝔼 w ∈ O, ψ (X z (p.1 * σ w,p.2 * ρ w))) =
          trialCutoffAverage A B l h f ψ := by
  have hx (z : ℤ) (p : Equiv.Perm α × Equiv.Perm β) :
      ∃ x ∈ Icc l h, z ∈ Z → ∀ i ∈ Icc l h,
        let R := trialRead A B front (s z) (t z) p i
        f i R.1 R.2 = true ↔ i ≤ x := by
    by_cases hz : z ∈ Z
    · obtain ⟨x,h₁,h₂⟩ := trial_read_cutoff A B front l h (s z) (t z) (hl.trans hh)
        (hfit z hz) f hf p
      exact ⟨x,h₁,fun _ => h₂⟩
    · exact ⟨0,mem_Icc.mpr ⟨hl,hh⟩,fun h => (hz h).elim⟩
  choose X hX hpass using hx
  refine ⟨X,?_⟩
  intro z hz
  refine ⟨hX z,fun p => hpass z p hz,?_⟩
  intro Ω O ho σ ρ ψ
  refine (trial_reorder_aggregate O ho σ ρ (fun π τ => ψ (X z (π,τ)))).trans ?_
  have hh' := trial_read_law A B front l h (s z) (t z) hl hh (hfit z hz) f (X z)
    (hX z) ψ (fun p => hpass z p hz)
  rw [← univ_product_univ,expect_product] at hh'
  exact hh'

end Window.Pairs
