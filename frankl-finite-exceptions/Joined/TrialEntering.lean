module

public import Joined.TrialPermutationTestNorm
public import Joined.TrialScoreCorrection
public import Joined.TrialUnusedOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- The unused outside position in the overlapping trial. The multiplier
can see the entire inside order, including its shared label. -/
theorem trial_entering_pair_score {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (p : β) (hp : p ∉ B ∪ D) (c : β → ℝ) (hc : ∑ x : β, c x = 0)
    (f g : Finset α → Finset β → ℝ) (H : Equiv.Perm α → Finset β → Finset β → ℝ)
    (R T L : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hH : ∀ π U V, |H π U V| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 U ∈ powersetCard B.card (univ : Finset β), f X U ^ 4) ≤ R ^ 4)
    (hg : (𝔼 Y ∈ powersetCard C.card (univ : Finset α),
      𝔼 V ∈ powersetCard D.card (univ : Finset β), g Y V ^ 4) ≤ T ^ 4) :
    let m : ℝ := Fintype.card β
    let k : ℝ := (B ∪ D).card
    |𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      f (A.map π.toEmbedding) (B.map τ.toEmbedding) *
      g (C.map π.toEmbedding) (D.map τ.toEmbedding) *
      (H π (B.map τ.toEmbedding) (D.map τ.toEmbedding) * c (τ p))| ≤
      R * T * (L * Real.sqrt (k * (m-k) / (m * (m-1)) *
        (∑ x : β, c x ^ 2) / (m-k)^2)) := by
  intro m k
  let Ω := (univ : Finset (Equiv.Perm α)) ×ˢ (univ : Finset (Equiv.Perm β))
  let F (w : Equiv.Perm α × Equiv.Perm β) :=
    f (A.map w.1.toEmbedding) (B.map w.2.toEmbedding)
  let G (w : Equiv.Perm α × Equiv.Perm β) :=
    g (C.map w.1.toEmbedding) (D.map w.2.toEmbedding)
  let Z (τ : Equiv.Perm β) :=
    𝔼 x ∈ univ \ (B.map τ.toEmbedding ∪ D.map τ.toEmbedding), c x
  let W (w : Equiv.Perm α × Equiv.Perm β) :=
    H w.1 (B.map w.2.toEmbedding) (D.map w.2.toEmbedding) * Z w.2
  let V := k * (m-k) / (m * (m-1)) * (∑ x : β, c x ^ 2) / (m-k)^2
  have hv : (𝔼 τ : Equiv.Perm β, Z τ ^ 2) = V :=
    trial_unused_order_mean_square B D (card_lt_univ_of_notMem hp) c hc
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
  rw [trial_unused_order_label B D p hp (fun U V x =>
    f (A.map π.toEmbedding) U * g (C.map π.toEmbedding) V * (H π U V * c x))]
  simp only [F, G, W, Z, ← mul_expect]

end Window.Pairs
