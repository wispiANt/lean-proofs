module

public import FixedProof.Locate.Design
public import FixedProof.Locate.Bridge
public import Joined.Last.Avg

@[expose] public section

/-!
# The packet comparison averaged over designs

`ρ` is any weight of mean one on the permutations. A design is bad if the variance of the row score is below `c₁` or a shift is large.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ}

/-- `F = 1` and `c(X) ≤ - κ` -/
noncomputable def famA (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (κ : ℝ) (X : Finset (Fin n)) : ℝ := evA κ (Last.ind F X) (Last.lin c X)
/-- `F = 0` and `c(X) ≥ κ` -/
noncomputable def famB (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (κ : ℝ) (X : Finset (Fin n)) : ℝ := evB κ (Last.ind F X) (Last.lin c X)
/-- `|F - H_c| min(|c(X)|, 1)` -/
noncomputable def famD (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  |Last.ind F X - half c X| * min |Last.lin c X| 1

/-- the indicator of a bad design -/
noncomputable def bad (L : Layout r n d h g) (c : Fin n → ℝ) (c₁ κ : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  open Classical in if c₁ ≤ svar L c σ ∧ ∀ i, |shiftR L c i σ| ≤ κ then 0 else 1

/-- the mean over the rows and the words -/
noncomputable def rmean (L : Layout r n d h g) (g' : Finset (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := 𝔼 i, 𝔼 ω, g' (lab L i σ ω)

lemma famD_mem (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (X : Finset (Fin n)) : 0 ≤ famD F c X ∧ famD F c X ≤ 1 := by
  have h1 : 0 ≤ min |Last.lin c X| 1 := le_min (abs_nonneg _) zero_le_one
  have h2 : |Last.ind F X - half c X| ≤ 1 := by unfold Last.ind half; split <;> split <;> norm_num
  exact ⟨mul_nonneg (abs_nonneg _) h1, mul_le_one₀ h2 h1 (min_le_right _ _)⟩

/-- **master inequality.** -/
theorem master {r : ℕ} (hr : 3 ≤ r) {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ 1 ∧ ∀ κ₁ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ → ∃ c0 C : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ {n d h g s : ℕ} (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ) (ρ : Equiv.Perm (Fin n) → ℝ),
      Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → (∀ σ, 0 ≤ ρ σ) → 𝔼 σ, ρ σ = 1 →
      𝔼 σ, ρ σ * rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ ≤
        1 / 2 + C * γ + C * 𝔼 σ, ρ σ * 𝔼 i, (wordSq (fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) + pw (|shiftR L c i σ| + 2 * γ) +
          pw (𝔼 ω, (famA F c κ₂ (lab L i σ ω) + famB F c κ₂ (lab L i σ ω)))) +
        2 * 𝔼 σ, ρ σ * rmean L (famA F c κ₂) σ + 2 * 𝔼 σ, ρ σ * bad L c c₁ (κ₁ / 2) σ := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨κ₂, k0, k1, H⟩ := per_design hr (packetComparison hr) hc₁ hc₁'
  refine ⟨κ₂, k0, k1, fun κ₁ h0 h1 => ?_⟩
  obtain ⟨c0, C, c00, c01, C1, H⟩ := H κ₁ h0 h1
  refine ⟨c0, 2 * C, c00, c01, by linarith, fun {n d h g s} L F c γ ρ hs hf hhs hc γ0 ρ0 ρ1 => ?_⟩
  set W : Equiv.Perm (Fin n) → ℝ := fun σ => 𝔼 i, (wordSq (fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) + pw (|shiftR L c i σ| + 2 * γ) +
          pw (𝔼 ω, (famA F c κ₂ (lab L i σ ω) + famB F c κ₂ (lab L i σ ω)))) with hW
  have W0 : ∀ σ, 0 ≤ W σ := fun σ => ex_nonneg fun i => by
    have a1 := wordSq_nonneg fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)
    have a2 : 0 ≤ pw (|shiftR L c i σ| + 2 * γ) := pw_nonneg (by positivity)
    have a3 : 0 ≤ pw (𝔼 ω, (famA F c κ₂ (lab L i σ ω) + famB F c κ₂ (lab L i σ ω))) :=
      pw_nonneg (ex_nonneg fun ω => add_nonneg (evA_mem _ _ _).1 (evB_mem _ _ _).1)
    linarith
  have A0 : ∀ σ, 0 ≤ rmean L (famA F c κ₂) σ := fun σ => ex_nonneg fun i => ex_nonneg fun ω => (evA_mem _ _ _).1
  have pt : ∀ σ, rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ ≤
      1 / 2 + 2 * C * γ + 2 * C * W σ + 2 * rmean L (famA F c κ₂) σ + 2 * bad L c c₁ (κ₁ / 2) σ := fun σ => by
    have γ1 : 0 ≤ 2 * C * γ := by positivity
    have W1 : 0 ≤ C * W σ := mul_nonneg (by linarith) (W0 σ)
    by_cases hb : c₁ ≤ svar L c σ ∧ ∀ i, |shiftR L c i σ| ≤ κ₁ / 2
    · have eb : bad L c c₁ (κ₁ / 2) σ = 0 := by unfold bad; exact if_pos hb
      have := H (Fin L.k) (pscore L c σ) (fun i => words L F i σ) (fun i => shiftR L c i σ) (2 * γ) (rows_words L hc.mono hs hf hhs σ)
        hb.1 (svar_le L hc.norm σ) (fun p j => pscore_le L hc.le σ p j) (by linarith) hb.2
      simp only [test_words, ← lin_lab] at this
      rw [eb]
      have e : ∀ X, hv (Last.lin c X) = half c X := fun X => rfl
      simp only [e] at this
      change rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ ≤ 1 / 2 + C * (2 * γ) + C * W σ + 2 * rmean L (famA F c κ₂) σ at this
      linarith
    · have eb : bad L c c₁ (κ₁ / 2) σ = 1 := by unfold bad; exact if_neg hb
      have : rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ ≤ 2 := ex_le fun i => ex_le fun ω => by
        have a1 := Last.ind_le_one F (lab L i σ ω)
        have a2 : famB F c κ₁ (lab L i σ ω) ≤ 1 := (evB_mem _ _ _).2
        have a3 := (famD_mem F c (lab L i σ ω)).2
        change Last.ind F (lab L i σ ω) + c0 * (famB F c κ₁ (lab L i σ ω) + famD F c (lab L i σ ω)) ≤ 2
        nlinarith
      rw [eb]; linarith [A0 σ]
  calc _ ≤ 𝔼 σ, ρ σ * (1 / 2 + 2 * C * γ + 2 * C * W σ + 2 * rmean L (famA F c κ₂) σ + 2 * bad L c c₁ (κ₁ / 2) σ) :=
        ex_mono fun σ => mul_le_mul_of_nonneg_left (pt σ) (ρ0 σ)
    _ = _ := by
        have : ∀ σ, ρ σ * (1 / 2 + 2 * C * γ + 2 * C * W σ + 2 * rmean L (famA F c κ₂) σ + 2 * bad L c c₁ (κ₁ / 2) σ) =
            (1 / 2 + 2 * C * γ) * ρ σ + 2 * C * (ρ σ * W σ) + 2 * (ρ σ * rmean L (famA F c κ₂) σ) + 2 * (ρ σ * bad L c c₁ (κ₁ / 2) σ) := fun σ => by ring
        rw [expect_congr rfl fun σ _ => this σ, ex_add, ex_add, ex_add, ex_mul, ex_mul, ex_mul, ex_mul, ρ1, mul_one]

end Locate
