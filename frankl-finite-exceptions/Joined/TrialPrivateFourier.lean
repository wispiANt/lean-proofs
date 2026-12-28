module

public import Joined.TrialPrivateCoupling
public import Joined.TrialPrivateDisjoint
public import Joined.TrialShiftedOrder

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators NNReal

namespace Window.Pairs
section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 2000000

/-- Private continuation on a disjoint pair. The old weight is
evaluated by reversing the two marked changes in the new row. -/
theorem trial_private_fourier_step {α β Λ : Type*} [MeasurableSpace Λ] [Fintype α] [Fintype β]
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
    (μ : Measure Λ) (σ : Λ → ℂ) (hσ : Integrable σ μ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P Q : Finset α × Finset β → Λ → ℂ)
    (hP : ∀ a, AEStronglyMeasurable (P a) μ) (hQ : ∀ b, AEStronglyMeasurable (Q b) μ)
    (hPn : ∀ a ξ, ‖P a ξ‖ ≤ 1) (hQn : ∀ b ξ, ‖Q b ξ‖ ≤ 1)
    (F F' : (Finset α × Finset β) → (Finset α × Finset β) → ℝ → ℝ) (K : ℝ≥0)
    (hder : ∀ X Y t, HasDerivAt (F X Y) (F' X Y t) t)
    (hlip : ∀ X Y, LipschitzWith K (F' X Y))
    (hval : ∀ X Y, F X Y 0 = (∫ ξ, σ ξ * (P X ξ * Q Y ξ) ∂μ).re)
    (hgrad : ∀ X Y, F' X Y 0 = (∫ ξ, ρ ξ * (P X ξ * Q Y ξ) ∂μ).re) :
    let n : ℝ := A.card
    let m : ℝ := Fintype.card β
    let k : ℝ := (B ∪ D).card
    let X (π : Equiv.Perm α) (τ : Equiv.Perm β) := (A.map π.toEmbedding, B.map τ.toEmbedding)
    let Y (t : α) (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      ((insert t C).map π.toEmbedding, D.map τ.toEmbedding)
    let E (t : α) (δ : Equiv.Perm α → Equiv.Perm β → ℝ) :=
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        f (X π τ).1 (X π τ).2 * g (Y t π τ).1 (Y t π τ).2 * F (X π τ) (Y t π τ) (δ π τ)
    let W := ∫ ξ, ‖ρ ξ‖ ∂μ
    let I := 4 * (R * T * (L * (2 / Real.sqrt (↑(C.card+1 : ℕ)))) +
      U * V * Real.sqrt ((n * (Fintype.card α - n) / (Fintype.card α * (Fintype.card α - 1))) *
        (∑ x : α, c x ^ 2) / n^2)) * W
    let J := U * V * (W * Real.sqrt (k * (m-k) / (m * (m-1)) *
      (∑ x : β, d x ^ 2) / (m-k)^2))
    let old := A.erase p
    let prior := insert r B
    |(𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      𝔼 x ∈ univ \ old.map π.toEmbedding, 𝔼 y ∈ prior.map τ.toEmbedding,
        f (insert x (old.map π.toEmbedding)) ((prior.map τ.toEmbedding).erase y) *
          g ((insert q C).map π.toEmbedding) (D.map τ.toEmbedding) *
          F (insert x (old.map π.toEmbedding), (prior.map τ.toEmbedding).erase y)
            (Y q π τ) ((d y - c x) / s)) - E q (fun _ _ => 0)| ≤
      (J + I) / s + (K : ℝ) * (2 * L / s)^2 * (R * T) +
        4 * (200 / (n + ↑(C.card+1 : ℕ)) * R * T) * (∫ ξ, ‖σ ξ‖ ∂μ) := by
  intro n m k X Y E W I J old prior
  refine trial_private_order_step A C B D h h' p q hp hq r hr
    (fun x y u v a b => f x u * g y v * F (x,u) (y,v) ((d b - c a) / s)) _ _ ?_
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with ht | ht
  · subst t
    exact trial_shifted_order_comparison A C B D h _ hp h' _ hq hs hab hba hb hd
      hroom f g c hc L R T U V hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs0
      μ σ hσ ρ hρ P Q hP hQ hPn hQn F F' K hder hlip hval hgrad
  · subst q
    have hq' : t ∉ A ∧ t ∉ C := by simpa only [mem_union, not_or] using hq
    have hw : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
    have hG (x y) : |F' x y 0| ≤ W := by
      rw [hgrad]
      refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le hρ.norm ?_)
      exact ae_of_all _ fun ξ => by
        rw [norm_mul, norm_mul]
        apply mul_le_of_le_one_right (norm_nonneg _)
        exact (mul_le_of_le_one_right (norm_nonneg _) (hQn _ _)).trans (hPn _ _)
    have hdj : Disjoint A (insert t C) := disjoint_insert_right.mpr ⟨hq'.1,h⟩
    have he := trial_disjoint_private_shift A (insert t C) B D hdj p hp f g c hc
      L R T U V hR hT hU hV hbound hf (by rw [card_insert_of_notMem hq'.2]; exact hg)
      hf4 (by rw [card_insert_of_notMem hq'.2]; exact hg4) r hr d hd0 hdL s hs0
      W hw F F' K hder hlip hG
    refine he.trans (le_trans ?_ (le_add_of_nonneg_right ?_))
    · refine add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hs0.le) le_rfl
      let v := Real.sqrt (n * (Fintype.card α - n) /
        (Fintype.card α * (Fintype.card α - 1)) * (∑ x : α, c x ^ 2) / n^2)
      change U*V*(W*v) ≤ 4*(R*T*(L*(2/Real.sqrt (↑(C.card+1 : ℕ)))) + U*V*v)*W
      have hv : 0 ≤ v := Real.sqrt_nonneg _
      rw [show U*V*(W*v) = U*V*v*W by ring]
      apply mul_le_mul_of_nonneg_right _ hw
      have hpos : 0 ≤ R*T*(L*(2/Real.sqrt (↑(C.card+1 : ℕ)))) := by positivity
      linarith only [hpos, show 0 ≤ U*V*v by positivity]
    · have hσ' : 0 ≤ ∫ ξ, ‖σ ξ‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      dsimp only [n]
      positivity

end
end Window.Pairs
