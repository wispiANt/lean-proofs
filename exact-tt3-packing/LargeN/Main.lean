module

public import LargeN.Interfaces

@[expose] public section

/-! # The main theorem from Theorems 2.1 and 2.2 -/

open Finset
open scoped Classical

namespace LargeN

/-- Section 2: Theorem 1.1 from Theorems 2.1 and 2.2. -/
theorem main_of_far_near (hF : Far) (hN : Near) :
    ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V), IsTour adj →
      n₀ ≤ #S → ∃ P : Finset (Finset V), IsPack adj S P ∧ yus #S ≤ #P := by
  obtain ⟨δ, hδ, n₁, h₁⟩ := hN (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨n₂, h₂⟩ := hF δ (1 / 8) hδ (by norm_num)
  set N := max (max n₁ n₂) 8 with hNdef
  have hN1 : n₁ ≤ N := by omega
  have hN2 : n₂ ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  -- every tournament has `un ≤ s + c`
  have base : ∀ s : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V),
      IsTour adj → #S = s → ∃ m, Unc adj S m ∧ m ≤ s + N ^ 2 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro V adj S hT hs
    rcases le_or_gt s N with hsN | hsN
    · refine ⟨(#S).choose 2, ⟨∅, ⟨by simp, by simp⟩, by simp⟩, ?_⟩
      rw [hs]
      calc s.choose 2 ≤ s ^ 2 := Nat.choose_le_pow s 2
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hsN 2
        _ ≤ s + N ^ 2 := Nat.le_add_left _ _
    · have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      by_cases hd : DistLT adj S (δ * (#S : ℝ) ^ 2)
      · obtain ⟨E, hES, hE, hk⟩ := h₁ V adj S hT (by omega) hd
        have hlt : #E < s := by
          have : (#E : ℝ) < s := by rw [hs] at hE; linarith
          exact_mod_cast this
        obtain ⟨k, hkU, hkle⟩ := ih _ hlt V adj E hT rfl
        obtain ⟨m, hm, h | h⟩ := hk k hkU
        · have := (L0_bounds (n := #S) (by omega)).2
          exact ⟨m, hm, by omega⟩
        · refine ⟨m, hm, ?_⟩
          have hk' : (k : ℝ) ≤ #E + (N : ℝ) ^ 2 := by exact_mod_cast hkle
          have : (m : ℝ) ≤ s + (N : ℝ) ^ 2 := by rw [hs] at h hE; linarith
          exact_mod_cast this
      · obtain ⟨m, hm, h⟩ := h₂ V adj S hT (by omega) hd
        refine ⟨m, hm, ?_⟩
        have : (m : ℝ) ≤ s + (N : ℝ) ^ 2 := by rw [hs] at h; nlinarith [sq_nonneg (N : ℝ)]
        exact_mod_cast this
  refine ⟨4 * N ^ 2 + 4, fun V adj S hT hn => ?_⟩
  have hNn : N ≤ #S := by nlinarith
  -- it is enough to leave at most `L₀(n)` arcs uncovered
  have fin : ∀ m, Unc adj S m → m + 3 * yus #S ≤ (#S).choose 2 →
      ∃ P : Finset (Finset V), IsPack adj S P ∧ yus #S ≤ #P := fun m ⟨P, hP, h⟩ hm => ⟨P, hP, by omega⟩
  have hL := (L0_bounds (n := #S) (by omega)).1
  have hnR : 4 * (N : ℝ) ^ 2 + 4 ≤ #S := by exact_mod_cast hn
  have small : ∀ m : ℕ, (m : ℝ) ≤ 3 / 4 * #S + (N : ℝ) ^ 2 → m + 3 * yus #S ≤ (#S).choose 2 := by
    intro m hm
    have : (m : ℝ) + 1 ≤ #S := by linarith
    have : m + 1 ≤ #S := by exact_mod_cast this
    omega
  by_cases hd : DistLT adj S (δ * (#S : ℝ) ^ 2)
  · obtain ⟨E, hES, hE, hk⟩ := h₁ V adj S hT (by omega) hd
    obtain ⟨k, hkU, hkle⟩ := base _ V adj E hT rfl
    obtain ⟨m, hm, h | h⟩ := hk k hkU
    · exact fin m hm h
    · have hk' : (k : ℝ) ≤ #E + (N : ℝ) ^ 2 := by exact_mod_cast hkle
      exact fin m hm (small m (by linarith))
  · obtain ⟨m, hm, h⟩ := h₂ V adj S hT (by omega) hd
    exact fin m hm (small m (by nlinarith [sq_nonneg (N : ℝ)]))

end LargeN
