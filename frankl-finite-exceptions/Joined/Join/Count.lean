module

public import Joined.Join.Averages
public import Joined.Long.DesignFields

@[expose] public section

/-! Uniform outcomes and uniform designs: the two placements carry the uniform law of the outcomes to
the uniform law on `designSets`, so few outcomes that are bad give few designs without a good outcome. -/

open Finset Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped BigOperators Pointwise

namespace WindowJoin

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b}

/-- The prescribed labels of an outcome. -/
def outcomeSets (D : Design b) (X : Parts b) (x : D.Outcome) : DesignSets a.n :=
  ((x.1 • D.A).map X.φ, (x.2 • univ.map D.label).map X.ψ)

theorem placed_average {m n : ℕ} (φ : Fin m ↪ Fin n) (A : Row m) (F : Row n → ℝ) :
    𝔼 π : Equiv.Perm (Fin m), F ((π • A).map φ) =
      𝔼 Y ∈ (univ.map φ).powersetCard A.card, F Y := by
  classical
  simp_rw [smul_eq_map]
  rw [trial_permutation_slice A fun Y => F (Y.map φ), powersetCard_map]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, sum_map, card_map]
  rfl

theorem outcome_average (F : DesignSets a.n → ℝ) :
    𝔼 x : D.Outcome, F (outcomeSets D X x) =
      𝔼 H ∈ (initialSegment a.n b.m).powersetCard D.A.card ×ˢ
        (initialSegment a.n b.m)ᶜ.powersetCard D.slots, F H := by
  classical
  have hc : (univ.map D.label).card = D.slots := by simp
  rw [← univ_product_univ, expect_product, expect_product, ← X.map_ψ, ← X.map_φ, ← hc]
  refine Eq.trans (expect_congr rfl fun π _ => ?_) (placed_average X.φ D.A fun Y =>
    𝔼 V ∈ (univ.map X.ψ).powersetCard (univ.map D.label).card, F (Y, V))
  exact placed_average X.ψ (univ.map D.label) fun V => F ((π • D.A).map X.φ, V)

/-- **Designs without a good outcome.** -/
theorem few_designs (bad : Finset D.Outcome) {S : Finset (DesignSets a.n)}
    (hS : S = (initialSegment a.n b.m).powersetCard D.A.card ×ˢ
      (initialSegment a.n b.m)ᶜ.powersetCard D.slots) {ν : ℝ}
    (hb : 𝔼 x : D.Outcome, (if x ∈ bad then (1:ℝ) else 0) ≤ ν) :
    ((S \ (badᶜ.image (outcomeSets D X))).card : ℝ) ≤ ν * S.card := by
  classical
  subst hS
  set S := (initialSegment a.n b.m).powersetCard D.A.card ×ˢ
      (initialSegment a.n b.m)ᶜ.powersetCard D.slots
  set G := badᶜ.image (outcomeSets D X)
  have h := outcome_average (D := D) (X := X) fun H => if H ∈ G then (0:ℝ) else 1
  have h1 : 𝔼 x : D.Outcome, (if outcomeSets D X x ∈ G then (0:ℝ) else 1) ≤ ν := by
    refine le_trans (expect_le_expect fun x _ => ?_) hb
    by_cases hx : x ∈ bad
    · rw [ite_eq_left hx]; split_ifs <;> norm_num
    · rw [ite_eq_right hx, ite_eq_left (mem_image_of_mem _ (mem_compl.mpr hx))]
  rw [h, expect_eq_sum_div_card] at h1
  have h2 : ∑ H ∈ S, (if H ∈ G then (0:ℝ) else 1) = (S \ G).card := by
    rw [card_eq_sum_ones, Nat.cast_sum, ← filter_notMem_eq_sdiff, sum_filter]
    exact sum_congr rfl fun H _ => by split_ifs <;> simp_all
  rw [h2] at h1
  rcases S.eq_empty_or_nonempty with h3 | h3
  · rw [h3]; simp
  · rwa [div_le_iff₀ (by exact_mod_cast h3.card_pos)] at h1

/-- Markov's inequality for the uniform law. -/
theorem uniform_markov {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) {l M : ℝ}
    (hl : 0 < l) (h : 𝔼 x, f x ≤ M) : 𝔼 x, (if l < f x then (1:ℝ) else 0) ≤ M / l := by
  rw [le_div_iff₀ hl, expect_mul]
  refine le_trans (expect_le_expect fun x _ => ?_) h
  split_ifs with hx
  · linarith
  · rw [zero_mul]; exact hf x

/-- The free labels of an outcome, back to their numbers. -/
theorem free_number {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (c : Fin n → ℝ)
    (h0 : 0 < m + N) :
    (∃ (φ : Fin n → Fin (m + N)) (μ : ℝ), Set.InjOn φ (univ.map σ : Row n) ∧
      ∀ x ∈ univ.map σ, freeJoin (nodeCentered σ c) (nodeCentered τ c) (φ x) = c x - μ) ∧
    ∃ (φ : Fin n → Fin (m + N)) (μ : ℝ), Set.InjOn φ (univ.map τ : Row n) ∧
      ∀ x ∈ univ.map τ, freeJoin (nodeCentered σ c) (nodeCentered τ c) (φ x) = c x - μ := by
  classical
  have part {k : ℕ} (ρ : Fin k ↪ Fin n) (e : Fin k ↪ Fin (m + N))
      (he : ∀ y, freeJoin (nodeCentered σ c) (nodeCentered τ c) (e y) = nodeCentered ρ c y) :
      ∃ (φ : Fin n → Fin (m + N)) (μ : ℝ), Set.InjOn φ (univ.map ρ : Row n) ∧
        ∀ x ∈ univ.map ρ, freeJoin (nodeCentered σ c) (nodeCentered τ c) (φ x) = c x - μ := by
    have : Nonempty (Fin (m + N)) := ⟨⟨0, h0⟩⟩
    refine ⟨Function.extend ρ e fun _ => Classical.arbitrary _, labelAverage univ (c ∘ ρ), ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨x, -, rfl⟩ := mem_map.mp hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp hy
      rw [ρ.injective.extend_apply, ρ.injective.extend_apply] at hxy
      rw [e.injective hxy]
    · intro x hx
      obtain ⟨x, -, rfl⟩ := mem_map.mp hx
      rw [ρ.injective.extend_apply, he]
      rfl
  exact ⟨part σ (Fin.castAddEmb N) fun y => Fin.addCases_left _,
    part τ (Fin.natAddEmb m) fun y => Fin.addCases_right _⟩

end WindowJoin
