module

public import Joined.TrialClippedPartition
public import Joined.TrialReadFamily
public import Joined.TrialReadPartition

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TrialReads {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (front : Bool) (l h s t : ℤ)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ) : Prop :=
  ∀ p, X p ∈ Icc l h ∧ ∀ i ∈ Icc l h, let R := trialRead A B front s t p i
    f i R.1 R.2 = true ↔ i ≤ X p

theorem trial_split_laws {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β) (l h : ℤ)
    (hl : l ≤ 0) (hh : 0 ≤ h) (f g : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g) :
    let Z := Icc (l+l) (h+h)
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let O (z : ℤ) := trialOrdersAt α β (s z) (t z)
    (∀ z ∈ Z, TrialReadFits A B l h (s z) (t z)) →
    (∀ z ∈ Z, TrialReadFits C D l h (s z) (t z)) →
    ∃ X Y : ℤ → TrialOrders α β → ℤ, ∀ z ∈ Z,
      TrialReads A B true l h (s z) (t z) f (X z) ∧
      TrialReads C D false l h (s z) (t z) g (Y z) ∧
      (∀ p, ∀ o ∈ O z, z ≤ X z (p*o) + Y z (p*o) →
        TrialPartition A C B D l h z f g ((trialFront α (s z)).map p.1.toEmbedding)
          ((trialFront β (t z)).map p.2.toEmbedding)) ∧
      ∀ ψ : ℤ → ℝ,
        (𝔼 p : TrialOrders α β, 𝔼 o ∈ O z, (ψ (X z (p*o)) + ψ (Y z (p*o)))) =
          trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ := by
  intro Z s t O hfit hfit'
  obtain ⟨X,hX⟩ := trial_read_family A B true l h hl hh Z s t hfit f hf
  obtain ⟨Y,hY⟩ := trial_read_family C D false l h hl hh Z s t hfit' g hg
  refine ⟨X,Y,?_⟩
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hX z hz
  obtain ⟨h₄,h₅,h₆⟩ := hY z hz
  refine ⟨fun p => ⟨h₁ p,h₂ p⟩,fun p => ⟨h₄ p,h₅ p⟩,?_,?_⟩
  · intro p o ho hpass
    obtain ⟨i,hi,hj,hxi,hyj⟩ :=
      (trial_clipped_partition l h z _ _ (h₁ (p*o)) (h₄ (p*o)) (mem_Icc.mp hz).1).mp
        (by omega)
    exact trial_read_partition A C B D l h z f g p o i (z-i) hi hj (by omega)
      (hfit z hz) (hfit' z hz) ho ((h₂ (p*o) i hi).mpr hxi) ((h₅ (p*o) _ hj).mpr hyj)
  · intro ψ
    have ho : (O z).Nonempty := (trial_order_preserves (s z) (t z)).1
    simp only [expect_add_distrib]
    exact congrArg₂ (· + ·) (h₃ (O z) ho Prod.fst Prod.snd ψ)
      (h₆ (O z) ho Prod.fst Prod.snd ψ)

end Window.Pairs
