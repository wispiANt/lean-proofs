module

public import Joined.TrialEntering
public import Joined.TrialJointOrder

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

theorem trial_owned_order_label {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : Disjoint A B) (p : α) (hp : p ∈ A)
    (f : Finset α → Finset α → α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π p)) =
      𝔼 π : Equiv.Perm α, 𝔼 x ∈ A.map π.toEmbedding,
        f (A.map π.toEmbedding) (B.map π.toEmbedding) x := by
  have ht := trial_marked_order A B h p hp (fun X Y x => f X (Y.erase x) x)
  have he (π : Equiv.Perm α) : π p ∉ B.map π.toEmbedding := by
    simpa using disjoint_left.mp h hp
  simp only [map_insert, Equiv.toEmbedding_apply, erase_insert (he _)] at ht
  rw [ht, trial_disjoint_order A B h (fun X Y => 𝔼 x ∈ X, f X Y x)]
  refine expect_congr rfl fun X _ => ?_
  rw [expect_comm X]
  refine expect_congr rfl fun Y hy => expect_congr rfl fun x hx => ?_
  have hn : x ∉ Y := fun hm => (mem_sdiff.mp ((mem_powersetCard.mp hy).1 hm)).2 hx
  rw [erase_insert hn]

private theorem owned_mean_square {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (c : α → ℝ) (hc : ∑ x : α, c x = 0) :
    let m := Fintype.card α
    let k := A.card
    (𝔼 π : Equiv.Perm α, (𝔼 x ∈ A.map π.toEmbedding, c x)^2) =
      ((k : ℝ)*(m-k)/(m*(m-1))) * (∑ x : α, c x ^ 2) / (k : ℝ)^2 := by
  intro m k
  rw [trial_permutation_slice A (fun X => (𝔼 x ∈ X, c x)^2)]
  have he : smean univ A.card (fun X => (𝔼 x ∈ X, c x)^2) =
      smean univ A.card (fun X => ((k : ℝ)^2)⁻¹ * (∑ x ∈ X, c x)^2) := by
    refine smean_congr fun X _ hx => ?_
    rw [expect_eq_sum_div_card, hx, div_pow, div_eq_mul_inv, mul_comm]
  change smean univ A.card (fun X => (𝔼 x ∈ X, c x)^2) = _
  rw [he, smean_mul_left, smean_sq (card_le_card (subset_univ _)) hc, card_univ]
  exact (div_eq_inv_mul _ _).symm

theorem trial_owned_pair_score {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint B D) (p : β) (hp : p ∈ B) (c : β → ℝ) (hc : ∑ x : β, c x = 0)
    (f g : Finset α → Finset β → ℝ) (H : Equiv.Perm α → Finset β → Finset β → ℝ)
    (R T L : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hH : ∀ π U V, |H π U V| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 U ∈ powersetCard B.card (univ : Finset β), f X U ^ 4) ≤ R ^ 4)
    (hg : (𝔼 Y ∈ powersetCard C.card (univ : Finset α),
      𝔼 V ∈ powersetCard D.card (univ : Finset β), g Y V ^ 4) ≤ T ^ 4) :
    let m : ℝ := Fintype.card β
    let k : ℝ := B.card
    |𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      f (A.map π.toEmbedding) (B.map τ.toEmbedding) *
      g (C.map π.toEmbedding) (D.map τ.toEmbedding) *
      (H π (B.map τ.toEmbedding) (D.map τ.toEmbedding) * c (τ p))| ≤
      R * T * (L * Real.sqrt (k * (m-k) / (m * (m-1)) *
        (∑ x : β, c x ^ 2) / k^2)) := by
  intro m k
  let Ω := (univ : Finset (Equiv.Perm α)) ×ˢ (univ : Finset (Equiv.Perm β))
  let F (w : Equiv.Perm α × Equiv.Perm β) :=
    f (A.map w.1.toEmbedding) (B.map w.2.toEmbedding)
  let G (w : Equiv.Perm α × Equiv.Perm β) :=
    g (C.map w.1.toEmbedding) (D.map w.2.toEmbedding)
  let Z (τ : Equiv.Perm β) :=
    𝔼 x ∈ B.map τ.toEmbedding, c x
  let W (w : Equiv.Perm α × Equiv.Perm β) :=
    H w.1 (B.map w.2.toEmbedding) (D.map w.2.toEmbedding) * Z w.2
  let V := k * (m-k) / (m * (m-1)) * (∑ x : β, c x ^ 2) / k^2
  have hv : (𝔼 τ : Equiv.Perm β, Z τ ^ 2) = V :=
    owned_mean_square B c hc
  have hV : 0 ≤ V := hv ▸ expect_nonneg fun _ _ => sq_nonneg _
  have hW : (𝔼 w ∈ Ω, W w ^ 2) ≤ (L * Real.sqrt V) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV, ← hv, mul_expect]
    unfold Ω
    rw [expect_product]
    refine expect_le univ_nonempty fun π _ => expect_le_expect fun τ _ => ?_
    dsimp only [W]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hH π (B.map τ.toEmbedding) (D.map τ.toEmbedding)) 2
  have hF : (𝔼 w ∈ Ω, F w ^ 4) ≤ R ^ 4 := by
    unfold Ω
    rw [expect_product]
    exact (trial_permuted_product_slice A B (fun X U => f X U ^ 4)).trans_le hf
  have hG : (𝔼 w ∈ Ω, G w ^ 4) ≤ T ^ 4 := by
    unfold Ω
    rw [expect_product]
    exact (trial_permuted_product_slice C D (fun Y V => g Y V ^ 4)).trans_le hg
  refine le_trans (le_of_eq ?_) (trial_linear_score_holder Ω F G W R T _
    hR hT (by positivity) hF hG hW)
  congr 1
  unfold Ω
  rw [expect_product]
  refine expect_congr rfl fun π _ => ?_
  rw [trial_owned_order_label B D h p hp (fun U V x =>
    f (A.map π.toEmbedding) U * g (C.map π.toEmbedding) V * (H π U V * c x))]
  simp only [F, G, W, Z, ← mul_expect]

end Window.Pairs
