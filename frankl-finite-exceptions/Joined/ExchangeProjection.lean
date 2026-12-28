module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- Finite antisymmetric testing under an exchange involution.
Only samples of the positive orientation contribute to the difference. -/
theorem exchange_antisymmetric_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Ω ≃ Ω) (hσ : Function.Involutive σ)
    (bit : Ω → ℤ) (hb : ∀ ω, bit ω = -1 ∨ bit ω = 0 ∨ bit ω = 1)
    (hneg : ∀ ω, bit (σ ω) = -bit ω)
    (F : Ω → ℝ) :
    ∑ ω, F ω * (bit ω : ℝ) =
      ∑ ω ∈ (univ : Finset Ω).filter (fun ω => bit ω = 1), (F ω - F (σ ω)) := by
  let P := (univ : Finset Ω).filter (fun ω => bit ω = 1)
  let N := (univ : Finset Ω).filter (fun ω => bit ω = -1)
  have he : N = P.image σ := by
    ext ω
    simp only [N, P, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨σ ω, by rw [hneg, h]; norm_num, hσ ω⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hneg, hx]
  have hn : ∑ ω ∈ N, F ω = ∑ ω ∈ P, F (σ ω) := by
    rw [he, sum_image (fun _ _ _ _ hh => σ.injective hh)]
  have hf (ω : Ω) : F ω * (bit ω : ℝ) =
      (if bit ω = 1 then F ω else 0) - (if bit ω = -1 then F ω else 0) := by
    rcases hb ω with h | h | h <;> simp [h]
  simp_rw [hf, sum_sub_distrib, ← sum_filter]
  change (∑ ω ∈ P, F ω) - ∑ ω ∈ N, F ω = _
  rw [hn]

/-- If an order exchange improves a test in the positive orientation,
orthogonality of its projection forces the matching coefficient
difference to be nonnegative. -/
theorem coefficient_order_from_exchange {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Ω ≃ Ω) (hσ : Function.Involutive σ)
    (bit : Ω → ℤ) (hb : ∀ ω, bit ω = -1 ∨ bit ω = 0 ∨ bit ω = 1)
    (hneg : ∀ ω, bit (σ ω) = -bit ω) (T Z : Ω → ℝ) (c μ : ℝ)
    (horth : ∑ ω, (T ω - μ - Z ω) * (bit ω : ℝ) = 0)
    (hnonempty : ∃ ω, bit ω = 1)
    (hmon : ∀ ω, bit ω = 1 → T (σ ω) ≤ T ω)
    (hlinear : ∀ ω, bit ω = 1 → Z ω - Z (σ ω) = c) :
    0 ≤ c := by
  let P := (univ : Finset Ω).filter (fun ω => bit ω = 1)
  have ho := exchange_antisymmetric_sum σ hσ bit hb hneg (fun ω => T ω - μ - Z ω)
  rw [horth] at ho
  have hs : 0 = (∑ ω ∈ P, (T ω - T (σ ω))) - (P.card : ℝ) * c := by
    have he (ω : Ω) (hω : ω ∈ P) :
        T ω - μ - Z ω - (T (σ ω) - μ - Z (σ ω)) = T ω - T (σ ω) - c := by
      have h := hlinear ω (mem_filter.mp hω).2
      linarith only [h]
    calc
      _ = ∑ ω ∈ P, (T ω - μ - Z ω - (T (σ ω) - μ - Z (σ ω))) := ho
      _ = ∑ ω ∈ P, (T ω - T (σ ω) - c) := sum_congr rfl he
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hp : (0 : ℝ) < P.card := by
    obtain ⟨ω, hω⟩ := hnonempty
    exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨ω, mem_filter.mpr ⟨mem_univ _, hω⟩⟩)
  have ht : 0 ≤ ∑ ω ∈ P, (T ω - T (σ ω)) :=
    sum_nonneg fun ω hω => sub_nonneg.mpr (hmon ω (mem_filter.mp hω).2)
  exact nonneg_of_mul_nonneg_right (by linarith only [ht, hs]) hp

end WindowRanks
