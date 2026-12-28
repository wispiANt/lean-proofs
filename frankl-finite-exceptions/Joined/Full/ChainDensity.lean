module

public import Joined.Tree.DesignatedChainLikelihood
public import Joined.Tree.PoolLikelihood

@[expose] public section

/-! 25.3(b) for a whole chain: the likelihood of the marks, averaged over the orders inside the
cells that the rows of the clip do not separate. -/

open Finset Window LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

section moments
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem expect_card_smul (f : Ω → ℝ) : ∑ x, f x = Fintype.card Ω * 𝔼 x, f x := by
  rw [expect_eq_sum_div_card, card_univ]
  field_simp

/-- Cauchy–Schwarz for a density with second moment `1 + v` and a centred function. -/
theorem density_centred {Λ F : Ω → ℝ} {v V : ℝ} (hΛ : (𝔼 x, Λ x) = 1)
    (hΛ₂ : (𝔼 x, (Λ x)^2) ≤ 1 + v) (hF : (𝔼 x, F x) = 0) (hV : (𝔼 x, (F x)^2) ≤ V) :
    |𝔼 x, Λ x * F x| ≤ Real.sqrt (v * V) := by
  have h₁ : (𝔼 x, Λ x * F x) = 𝔼 x, (Λ x - 1) * F x := by
    simp only [sub_mul, one_mul, expect_sub_distrib, hF, sub_zero]
  have h₂ : (𝔼 x, (Λ x - 1)^2) ≤ v := by
    have : (𝔼 x, (Λ x - 1)^2) = (𝔼 x, (Λ x)^2) - 2 * (𝔼 x, Λ x) + 1 := by
      rw [mul_expect, ← expect_sub_distrib]
      have h1 : (𝔼 _x : Ω, (1 : ℝ)) = 1 := expect_const univ_nonempty _
      rw [← h1, ← expect_add_distrib]
      exact expect_congr rfl fun x _ => by rw [h1]; ring
    rw [this, hΛ]; linarith
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h₃ := sum_mul_sq_le_sq_mul_sq univ (fun x => Λ x - 1) F
  rw [expect_card_smul, expect_card_smul, expect_card_smul] at h₃
  have h₄ : (𝔼 x, (Λ x - 1) * F x)^2 ≤ (𝔼 x, (Λ x - 1)^2) * 𝔼 x, (F x)^2 := by
    have : 0 < (Fintype.card Ω : ℝ)^2 := by positivity
    nlinarith
  rw [h₁]
  refine Real.abs_le_sqrt (h₄.trans ?_)
  have a : 0 ≤ 𝔼 x, (Λ x - 1)^2 := expect_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ 𝔼 x, (F x)^2 := expect_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul h₂ hV b (a.trans h₂)

end moments

theorem second_of_variance {α : Type*} {s : Finset α} {Q : α → ℝ} {v : ℝ}
    (hs : s.Nonempty) (hQ : 0 < 𝔼 x ∈ s, Q x)
    (h : (𝔼 x ∈ s, (Q x / (𝔼 y ∈ s, Q y) - 1)^2) ≤ v - 1) :
    (𝔼 x ∈ s, (Q x)^2) ≤ v * (𝔼 x ∈ s, Q x)^2 := by
  set e := 𝔼 x ∈ s, Q x with he
  have h1 : (𝔼 _x ∈ s, (1 : ℝ)) = 1 := expect_const hs _
  have h₁ : (𝔼 x ∈ s, (Q x / e - 1)^2) = (𝔼 x ∈ s, (Q x)^2) / e^2 - 1 := by
    have : (𝔼 x ∈ s, (Q x / e - 1)^2) =
        𝔼 x ∈ s, ((Q x)^2 / e^2 - 2 / e * Q x + 1) :=
      expect_congr rfl fun x _ => by field_simp; ring
    rw [this, expect_add_distrib, expect_sub_distrib, h1, ← mul_expect, ← he, expect_div]
    field_simp; ring
  rw [h₁] at h
  have h₂ : (𝔼 x ∈ s, (Q x)^2) / e^2 ≤ v := by linarith
  rwa [div_le_iff₀ (by positivity)] at h₂

variable {m : ℕ}

/-- The mean of the product of the weights over `k` labels of a cell. -/
noncomputable def cellMean (w : Fin m → ℝ) (k : ℕ) (U : Row m) : ℝ :=
  smean U k fun X => ∏ x ∈ X, w x

theorem cellMean_eq (w : Fin m → ℝ) (k : ℕ) (U : Row m) :
    cellMean w k U = es U w k / (U.card.choose k : ℝ) := by
  unfold cellMean smean es
  rw [expect_eq_sum_div_card, card_powersetCard]

theorem cellMean_pos {w : Fin m → ℝ} (hw : ∀ x, 0 < w x) {k : ℕ} {U : Row m} (h : k ≤ U.card) :
    0 < cellMean w k U := by
  rw [cellMean_eq]
  have := Nat.choose_pos h
  exact div_pos (es_pos (fun x _ => hw x) h) (by exact_mod_cast this)

/-- The product of the weights of the marks at the positions `M`. -/
def markWeight (w : Fin m → ℝ) (M : Row m) (π : Equiv.Perm (Fin m)) : ℝ := ∏ x ∈ π • M, w x

theorem markWeight_union {w : Fin m → ℝ} {M M' : Row m} (h : Disjoint M M')
    (π : Equiv.Perm (Fin m)) :
    markWeight w (M ∪ M') π = markWeight w M π * markWeight w M' π := by
  unfold markWeight
  rw [smul_finset_union, prod_union]
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hx
  obtain ⟨y', hy', he⟩ := mem_smul_finset.mp hx'
  exact disjoint_left.mp h hy ((MulAction.injective π he) ▸ hy')

theorem smul_eq_of_fix {A M : Row m} (hM : M ⊆ A) {ρ : Equiv.Perm (Fin m)}
    (hρ : ∀ x ∈ A, ρ x = x) : ρ • M = M := by
  ext x
  rw [mem_smul_finset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Equiv.Perm.smul_def, hρ y (hM hy)]; exact hy
  · intro hx
    exact ⟨x, hx, by rw [Equiv.Perm.smul_def, hρ x (hM hx)]⟩

theorem smul_compl' (A : Row m) (π : Equiv.Perm (Fin m)) : π • Aᶜ = (π • A)ᶜ := by
  ext x
  rw [mem_compl, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_compl]

theorem smul_compl_of_fix {A : Row m} {ρ : Equiv.Perm (Fin m)}
    (hρ : ∀ x ∈ A, ρ x = x) : ρ • Aᶜ = Aᶜ := by
  rw [smul_compl', smul_eq_of_fix subset_rfl hρ]

theorem markWeight_mean {A M : Row m} (hM : M ⊆ Aᶜ) (w : Fin m → ℝ)
    {f : Equiv.Perm (Fin m) → ℝ}
    (hf : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ A, ρ x = x) → f (π * ρ) = f π) :
    (𝔼 π, markWeight w M π * f π) = 𝔼 π, cellMean w M.card (π • Aᶜ) * f π :=
  designated_chain_cell_likelihood A M hM w f hf

/-- Two disjoint cells `I₁`, `I₃` with marks in each. -/
theorem markWeight_mean_two {I₁ I₃ T₁ T₃ : Row m} (h₁₃ : Disjoint I₁ I₃)
    (h₁ : T₁ ⊆ I₁) (h₃ : T₃ ⊆ I₃) (w : Fin m → ℝ) {f : Equiv.Perm (Fin m) → ℝ}
    (hf₁ : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ I₁ᶜ, ρ x = x) → f (π * ρ) = f π)
    (hf₃ : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ I₃ᶜ, ρ x = x) → f (π * ρ) = f π) :
    (𝔼 π, markWeight w (T₁ ∪ T₃) π * f π) =
      𝔼 π : Equiv.Perm (Fin m),
        (cellMean w T₁.card (π • I₁) * cellMean w T₃.card (π • I₃)) * f π := by
  have hd : Disjoint T₁ T₃ := h₁₃.mono h₁ h₃
  have hs₃ : I₃ ⊆ I₁ᶜ := fun x hx => mem_compl.mpr fun h => disjoint_left.mp h₁₃ h hx
  have hs₁ : I₁ ⊆ I₃ᶜ := fun x hx => mem_compl.mpr fun h => disjoint_left.mp h₁₃ hx h
  have e₁ := markWeight_mean (A := I₁ᶜ) (M := T₁) (by rwa [compl_compl]) w
    (f := fun π => markWeight w T₃ π * f π) (fun π ρ hρ => by
      simp only [hf₁ π ρ hρ, markWeight, mul_smul, smul_eq_of_fix (h₃.trans hs₃) hρ])
  have e₂ := markWeight_mean (A := I₃ᶜ) (M := T₃) (by rwa [compl_compl]) w
    (f := fun π : Equiv.Perm (Fin m) => cellMean w T₁.card (π • I₁) * f π) (fun π ρ hρ => by
      simp only [hf₃ π ρ hρ, mul_smul, smul_eq_of_fix hs₁ hρ])
  rw [compl_compl] at e₁ e₂
  calc
    _ = 𝔼 π, markWeight w T₁ π * (markWeight w T₃ π * f π) :=
      expect_congr rfl fun π _ => by rw [markWeight_union hd]; ring
    _ = 𝔼 π, markWeight w T₃ π * (cellMean w T₁.card (π • I₁) * f π) :=
      e₁.trans (expect_congr rfl fun π _ => by ring)
    _ = _ := e₂.trans (expect_congr rfl fun π _ => by ring)

/-- The law of two cells: the middle one is uniform, the first uniform in its complement. -/
theorem two_cell_law {I₁ I₂ : Row m} (h : I₁ ⊆ I₂ᶜ) (F : Row m → Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), F (π • I₂) (π • I₁)) =
      𝔼 D ∈ slice m I₂.card, 𝔼 X ∈ Dᶜ.powersetCard I₁.card, F D X := by
  have e := private_fresh_order_disintegration I₂ I₁ (mem_powersetCard.mpr ⟨h, rfl⟩)
    (fun π X => F (π • I₂) X) (fun π ρ hρ X => by
      simp only [mul_smul, smul_eq_of_fix subset_rfl hρ])
  refine e.trans ?_
  have := uniform_permuted_row (A := I₂) (k := I₂.card) (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩)
    (fun D => 𝔼 X ∈ Dᶜ.powersetCard I₁.card, F D X)
  rw [← this]
  exact expect_congr rfl fun π _ => by rw [smul_compl']

end WindowFull
