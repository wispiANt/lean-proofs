module

public import FixedProof.Packets.Lemma49a
public import FixedProof.Packets.Lemma49b

@[expose] public section

/-!
# Lemma 49
-/

open Finset LastTools

namespace Packets

section
variable {H κ Λ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ] {r : ℕ} [NeZero r]

/-- the row is a uniform set of labels -/
theorem row_uniform (hσ : Nonempty (H ⊕ κ × Fin r ≃ Λ)) (S₀ : Finset H) (g : Finset Λ → ℝ) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => g (Mod16.row S₀ σ ω)) = Mod16.sliceMean (S₀.card + Fintype.card κ) g := by
  obtain ⟨σ₀⟩ := hσ
  have h1 := mm_sum (univ : Finset (κ → Fin r)) fun ω (σ : H ⊕ κ × Fin r ≃ Λ) => g (Mod16.row S₀ σ ω)
  have h2 : ∀ ω : κ → Fin r, Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => g (Mod16.row S₀ σ ω)) = Mod16.sliceMean (S₀.card + Fintype.card κ) g := fun ω => by
    rw [sum_design σ₀]; simp only [row_eq]
    have P0 : (Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_mv (fun X => g (X.1.map σ₀.toEmbedding)) (ext S₀ (sel ω)), sliceMean_eq,
      ← Fintype.card_congr (mvL (d := S₀.card + Fintype.card κ) σ₀),
      ← Equiv.sum_comp (mvL σ₀) fun X : Sl Λ (S₀.card + Fintype.card κ) => g X.1]
    change _ / _ * (∑ X : Sl (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ), g (X.1.map σ₀.toEmbedding)) / _ =
      (∑ X : Sl (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ), g (X.1.map σ₀.toEmbedding)) / _
    field_simp
  simp only [h2, sum_const, card_univ, nsmul_eq_mul] at h1
  have W0 : (Fintype.card (κ → Fin r) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : ∀ σ : H ⊕ κ × Fin r ≃ Λ, Mod16.mean (fun ω => g (Mod16.row S₀ σ ω)) = (1 / (Fintype.card (κ → Fin r) : ℝ)) * ∑ ω, g (Mod16.row S₀ σ ω) := fun σ => by
    unfold Mod16.mean; ring
  simp only [h3]; rw [mm_mul, h1]; field_simp
end

/-- **Lemma 49.** -/
theorem lemma49.{u, v, w} (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℝ, 0 < C ∧
    ∀ (H : Type u) [Fintype H] [DecidableEq H] (κ : Type v) [Fintype κ] [DecidableEq κ] (Λ : Type w) [Fintype Λ] [DecidableEq Λ] (S₀ : Finset H),
      (Nonempty (H ⊕ κ × Fin r ≃ Λ) → ∀ g : Finset Λ → ℝ,
        Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => g (Mod16.row S₀ σ ω)) = Mod16.sliceMean (#S₀ + Fintype.card κ) g) ∧
      (∀ g : Finset Λ → ℝ, ∃ h, Mod16.IsProj (#S₀ + Fintype.card κ) g h) ∧
      (∀ g h : Finset Λ → ℝ, Mod16.IsProj (#S₀ + Fintype.card κ) g h →
        Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => Mod16.P₁ (fun ω => g (Mod16.row S₀ σ ω)) ω ^ 2) ≤
          Mod16.sliceMean (#S₀ + Fintype.card κ) (fun X => h X ^ 2) +
            C * ((Fintype.card H + 1) / Fintype.card Λ) * Mod16.sliceMean (#S₀ + Fintype.card κ) fun X => g X ^ 2) ∧
      (∀ g : Finset Λ → ℝ,
        Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean (fun ω => g (Mod16.row S₀ σ ω)) ^ 2) ≤
          Mod16.sliceMean (#S₀ + Fintype.card κ) g ^ 2 +
            C * ((Fintype.card H + 1) / Fintype.card Λ) * Mod16.sliceMean (#S₀ + Fintype.card κ) fun X => g X ^ 2) ∧
      (∀ (c : Λ → ℝ) (γ : ℝ), ∑ x, c x = 0 → ∑ x, c x ^ 2 = 1 → (∀ x, |c x| ≤ γ) →
        Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => Mod16.P₁ (Mod16.flip c S₀ σ) ω ^ 2) ≤
          C * ((Fintype.card H + 1) / Fintype.card Λ + γ ^ 2)) := by
  have : NeZero r := ⟨by omega⟩
  have c0 : 0 < c49 r := by linarith [c49_ge (r := r)]
  refine ⟨max (c49 r) (1000 * r ^ 2), lt_max_of_lt_left c0, ?_⟩
  intro H _ _ κ _ _ Λ _ _ S₀
  have sq0 : ∀ g : Finset Λ → ℝ, 0 ≤ Mod16.sliceMean (#S₀ + Fintype.card κ) fun X => g X ^ 2 := fun g =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have C0 : 0 ≤ max (c49 r) (1000 * r ^ 2) := (lt_max_of_lt_left c0).le
  have em : ∀ F : (H ⊕ κ × Fin r ≃ Λ) → ℝ, IsEmpty (H ⊕ κ × Fin r ≃ Λ) → Mod16.mean F = 0 := fun F _ => by unfold Mod16.mean; simp
  refine ⟨fun h g => row_uniform h S₀ g, exists_proj _, fun g h hg => ?_, fun g => ?_, fun c γ h0 h1 hγ => ?_⟩
  · have g0 := sq0 g
    have hh := sq0 h
    rcases isEmpty_or_nonempty (H ⊕ κ × Fin r ≃ Λ) with he | ⟨⟨σ⟩⟩
    · rw [em _ he]; positivity
    · rw [← Fintype.card_congr σ]
      refine (lemma49a hr S₀ g h hg).trans ?_
      gcongr; exact le_max_left _ _
  · have g0 := sq0 g
    rcases isEmpty_or_nonempty (H ⊕ κ × Fin r ≃ Λ) with he | ⟨⟨σ⟩⟩
    · rw [em _ he]; positivity
    · rw [← Fintype.card_congr σ]
      refine (lemma49a' hr S₀ g).trans ?_
      gcongr; exact le_max_left _ _
  · rcases isEmpty_or_nonempty (H ⊕ κ × Fin r ≃ Λ) with he | ⟨⟨σ⟩⟩
    · rw [em _ he]; positivity
    · rw [← Fintype.card_congr σ]
      refine (lemma49b S₀ (by omega) h0 h1 hγ).trans ?_
      gcongr; exact le_max_right _ _
end Packets
