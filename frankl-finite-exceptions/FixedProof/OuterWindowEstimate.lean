module

public import FixedProof.OriginalLayerTail
public import FixedProof.Last.Cutoff

@[expose] public section

open Finset

namespace Last
attribute [local irreducible] avg weight upper lower HH transition

set_option maxHeartbeats 700000 in
/-- Lemma 29 pays the outer part of the covariance calculation in
Lemma 61. The charge inequality reduces the lower tail to an upper
tail at a radius smaller by at most the fixed factor (r-1). -/
theorem outer_window_estimate {r : ℕ} (hr : 3 ≤ r) {A : ℝ} (hA : 1 ≤ A) (N : ℕ) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 < C ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
      ∃ η₀ > 0, ∀ {n m d K t u L y : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
        Cut r n t u d m K h η F → η ≤ η₀ → y ≤ L →
        (r - 1) * y ≤ L → (y : ℝ) * HH h m ≤ A →
        ∀ (z : ℕ → Equiv.Perm (Fin n) → ℝ) {Q : ℝ}, 0 ≤ Q →
          (∀ a, avg n m (fun σ => (z a σ) ^ 2) ≤ Q) →
          let ranks := (range (d + 1)).filter fun a => a + L ≤ K ∨ K + L < a
          let S : ℝ := transition r m d K F δ₀
          (∑ a ∈ ranks, weight n d m a * |avg n m (fun σ =>
            (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * z a σ)|) ≤
            √((2 * C * (y + S) * weight n d m K / (1 + y / S) ^ N) * Q) := by
  obtain ⟨δ₁, δ1, H⟩ := Cut.tails_poly hr
  obtain ⟨C, C0, bound⟩ := H A hA N
  refine ⟨δ₁, C, δ1, C0, ?_⟩
  intro δ₀ δ0 hδ
  obtain ⟨η₀, η0, tails⟩ := bound δ₀ 1 δ0 hδ one_pos le_rfl
  refine ⟨η₀, η0, ?_⟩
  intro n m d K t u L y h η F cut hη hy hy' hyA z Q Q0 variance ranks S
  obtain ⟨_, S1, _, _, _, T⟩ := tails cut hη
  have S0 : 0 ≤ S := by dsimp [S]; positivity
  have denom : 0 < (1 + y / S) ^ N := by positivity
  have w := (le_div_iff₀ denom).2 (T y hyA).2
  have lo := (lower_anti cut.hKd hy').trans (cut.charge y)
  have up := upper_anti (m := m) (F := F) cut.hKd hy
  have outer := outer_direction_pairing (n := n) (m := m) (d := d) (by have := cut.hdm; omega)
    (by have := cut.hdm; omega) F z Q0 variance (L := L) (K := K)
  refine outer.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ Q0))
  calc
    _ ≤ upper m d K F y + upper m d K F y := add_le_add lo up
    _ ≤ _ + _ := add_le_add w w
    _ = _ := by ring

end Last
