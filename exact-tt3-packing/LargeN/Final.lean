module

public import LargeN.Interfaces

@[expose] public section

/-! # The final statement on `Fin n`, from the version with the definitions of `Defs.lean` -/

open Finset

namespace LargeN

/-- Every tournament on `n ≥ n₀` vertices has at least `⌈n(n-3)/6⌉` transitive triples of which any
two share at most one vertex, that is, no arc. The statement uses no definition of this project. -/
def YusterLarge : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ adj : Fin n → Fin n → Prop,
    (∀ u, ¬ adj u u) → (∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) →
    ∃ P : Finset (Finset (Fin n)),
      (∀ T ∈ P, ∃ x y z, adj x y ∧ adj y z ∧ adj x z ∧ T = {x, y, z}) ∧
      (∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → #(T ∩ T') ≤ 1) ∧
      ⌈(n : ℝ) * (n - 3) / 6⌉ ≤ (#P : ℤ)

theorem yuster_of
    (h : ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V), IsTour adj → n₀ ≤ #S →
      ∃ P : Finset (Finset V), IsPack adj S P ∧ yus #S ≤ #P) : YusterLarge := by
  obtain ⟨n₀, h⟩ := h
  refine ⟨max n₀ 3, fun n hn adj h1 h2 => ?_⟩
  obtain ⟨P, hP, hc⟩ := h (Fin n) adj univ ⟨h1, h2⟩ (by simpa using le_of_max_le_left hn)
  refine ⟨P, fun T hT => ?_, fun T hT T' hT' hne => ?_, ?_⟩
  · obtain ⟨x, y, z, a, b, c, e⟩ := (hP.1 T hT).2
    exact ⟨x, y, z, a, b, c, by rw [e]; ext; simp⟩
  · refine le_trans (card_le_card fun x hx => ?_) (hP.2 T hT T' hT' hne)
    simpa using hx
  have h3 : 3 ≤ n := le_of_max_le_right hn
  rw [card_univ, Fintype.card_fin] at hc
  rw [Int.ceil_le, div_le_iff₀ (by norm_num)]
  have e : n * (n - 3) ≤ 6 * #P := by unfold yus at hc; omega
  have e' : (n : ℝ) * ((n - 3 : ℕ) : ℝ) ≤ 6 * #P := by exact_mod_cast e
  rw [Nat.cast_sub h3] at e'
  push_cast at e' ⊢; linarith

end LargeN
