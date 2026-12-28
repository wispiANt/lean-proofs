module

public import Joined.TrialBlockScale
public import Joined.TrialShiftedOrder

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators NNReal

namespace Window.Pairs
section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 2000000

theorem collect_rate (n b L K s η R T U V W N x y : ℝ)
    (hs : 0 < s) (he : 0 < η) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (hW : 0 ≤ W) (hN : 0 ≤ N)
    (hn : (η*s)^2 ≤ n) (hb : (η*s)^2 ≤ b)
    (hx : x ≤ 2*L/(η*s)) (hy : y ≤ 2*L/(η*s)) :
    (U*V*(W*y) + 4*(R*T*(L*(2/Real.sqrt b)) + U*V*x)*W)/s +
      K*(2*L/s)^2*(R*T) + 4*(200/(n+b)*R*T)*N ≤
    (8*L*W/η + 4*K*L^2 + 800*N/η^2)/s^2*(R*T) + (10*L*W/η)/s^2*(U*V) := by
  have hs' : η*s ≤ Real.sqrt b := (Real.le_sqrt (by positivity)
    (le_trans (sq_nonneg _) hb)).mpr hb
  have hnb : (η*s)^2 ≤ n+b := by linarith [sq_nonneg (η*s)]
  calc
    _ ≤ (U*V*(W*(2*L/(η*s))) +
        4*(R*T*(L*(2/(η*s))) + U*V*(2*L/(η*s)))*W)/s +
        K*(2*L/s)^2*(R*T) + 4*(200/(η*s)^2*R*T)*N := by
          gcongr
    _ = _ := by field_simp; ring

/-- Uniform in the row count. Only lower bounds on the two inside
blocks and the unused outside block enter the constants. -/
theorem trial_shifted_order_rate {α β Λ : Type*} [MeasurableSpace Λ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (p : α) (hp : p ∈ A)
    (h' : Disjoint B D) (q : α) (hq : q ∉ A ∪ C)
    (hs : (A.card : ℝ) + ↑(C.card+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (hab : (A.card : ℝ) ≤ 6 * ↑(C.card+1 : ℕ)) (hba : (↑(C.card+1 : ℕ) : ℝ) ≤ 6 * A.card)
    (hb : 0 < B.card) (hd : 0 < D.card)
    (hroom : A.card - 1 + 2 * (C.card + 1) ≤ Fintype.card α)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hbound : ∀ x, |c x| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (hg4 : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4)
    (r : β) (hr : r ∉ B ∪ D) (d : β → ℝ) (hd0 : ∑ x : β, d x = 0)
    (hdL : ∀ x, |d x| ≤ L) (s : ℝ) (hs0 : 0 < s)
    (η : ℝ) (hη : 0 < η)
    (hA : (η*s)^2 ≤ A.card) (hC : (η*s)^2 ≤ ↑(C.card+1 : ℕ))
    (hD : (η*s)^2 ≤ (Fintype.card β : ℝ) - (B ∪ D).card)
    (μ : Measure Λ) (σ : Λ → ℂ) (hσ : Integrable σ μ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P Q : Finset α × Finset β → Λ → ℂ)
    (hP : ∀ a, AEStronglyMeasurable (P a) μ) (hQ : ∀ b, AEStronglyMeasurable (Q b) μ)
    (hPn : ∀ a ξ, ‖P a ξ‖ ≤ 1) (hQn : ∀ b ξ, ‖Q b ξ‖ ≤ 1)
    (F F' : (Finset α × Finset β) → (Finset α × Finset β) → ℝ → ℝ) (K : ℝ≥0)
    (hder : ∀ X Y t, HasDerivAt (F X Y) (F' X Y t) t)
    (hlip : ∀ X Y, LipschitzWith K (F' X Y))
    (hval : ∀ X Y, F X Y 0 = (∫ ξ, σ ξ * (P X ξ * Q Y ξ) ∂μ).re)
    (hgrad : ∀ X Y, F' X Y 0 = (∫ ξ, ρ ξ * (P X ξ * Q Y ξ) ∂μ).re) :
    let X (π : Equiv.Perm α) (τ : Equiv.Perm β) := (A.map π.toEmbedding, B.map τ.toEmbedding)
    let Y (t : α) (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      ((insert t C).map π.toEmbedding, D.map τ.toEmbedding)
    let E (t : α) (δ : Equiv.Perm α → Equiv.Perm β → ℝ) :=
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        f (X π τ).1 (X π τ).2 * g (Y t π τ).1 (Y t π τ).2 * F (X π τ) (Y t π τ) (δ π τ)
    let W := ∫ ξ, ‖ρ ξ‖ ∂μ
    let C₀ := 8*L*W/η + 4*(K : ℝ)*L^2 + 800*(∫ ξ, ‖σ ξ‖ ∂μ)/η^2
    let C₁ := 10*L*W/η
    |E p (fun π τ => (d (τ r) - c (π p)) / s) - E q (fun _ _ => 0)| ≤
      C₀ / s^2 * (R*T) + C₁ / s^2 * (U*V) := by
  intro X Y E W C₀ C₁
  have hα : 2 ≤ Fintype.card α := by
    have := disjoint_left.mp h hp
    have hqp : q ≠ p := fun he => hq (mem_union_left _ (he.symm ▸ hp))
    have htwo := card_le_univ ({p,q} : Finset α)
    simpa [Ne.symm hqp] using htwo
  have hβ : 2 ≤ Fintype.card β := by
    have hbd := card_le_univ (B ∪ D)
    rw [card_union_of_disjoint h'] at hbd
    omega
  have hi := trial_block_score_scale A.card ((Fintype.card α : ℝ) - A.card)
    (by positivity) (sub_nonneg.mpr (by exact_mod_cast card_le_univ A)) hα
    (by ring) c L η s hL hη hs0 hbound hA
  have ho := trial_block_score_scale ((Fintype.card β : ℝ) - (B ∪ D).card) (B ∪ D).card
    ((sq_nonneg _).trans hD) (by positivity) hβ (by ring) d L η s hL hη hs0 hdL hD
  dsimp only at ho
  rw [mul_comm ((Fintype.card β : ℝ) - (B ∪ D).card) (↑(B ∪ D).card : ℝ)] at ho
  have ht := trial_shifted_order_comparison A C B D h p hp h' q hq hs hab hba hb hd
    hroom f g c hc L R T U V hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs0
    μ σ hσ ρ hρ P Q hP hQ hPn hQn F F' K hder hlip hval hgrad
  exact ht.trans (collect_rate _ _ L K s η R T U V W _ _ _ hs0 hη hR hT hU hV hL
    (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    hA hC hi ho)

end
end Window.Pairs
