module

public import Joined.TrialEntering
public import Joined.TrialMarkedFourier
public import Joined.TrialOrderBase

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators NNReal

namespace Window.Pairs
section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 2000000

/-- One-step comparison on independent relabelings. The first argument
of the trial weight is shifted by the entering minus shared score,
divided by s. The private tests stay at their original row sizes. -/
theorem trial_shifted_order_comparison {α β Λ : Type*} [MeasurableSpace Λ] [Fintype α] [Fintype β]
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
    |E p (fun π τ => (d (τ r) - c (π p)) / s) - E q (fun _ _ => 0)| ≤
      (J + I) / s + (K : ℝ) * (2 * L / s)^2 * (R * T) +
        4 * (200 / (n + ↑(C.card+1 : ℕ)) * R * T) * (∫ ξ, ‖σ ξ‖ ∂μ) := by
  intro n m k X Y E W I J
  have hn : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
  have hG (x y) : |F' x y 0| ≤ W := by
    rw [hgrad]
    refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le hρ.norm ?_)
    exact ae_of_all _ fun ξ => by
      rw [norm_mul, norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact (mul_le_of_le_one_right (norm_nonneg _) (hQn _ _)).trans (hPn _ _)
  have hcard := card_insert_of_notMem (disjoint_left.mp h hp)
  let Z := (univ : Finset (Equiv.Perm α)) ×ˢ (univ : Finset (Equiv.Perm β))
  let test (w : Equiv.Perm α × Equiv.Perm β) :=
    f (X w.1 w.2).1 (X w.1 w.2).2 * g (Y p w.1 w.2).1 (Y p w.1 w.2).2
  let grad (w : Equiv.Perm α × Equiv.Perm β) := F' (X w.1 w.2) (Y p w.1 w.2) 0
  let step (w : Equiv.Perm α × Equiv.Perm β) := (d (w.2 r) - c (w.1 p)) / s
  have hJ : |𝔼 w ∈ Z, test w * (grad w * d (w.2 r))| ≤ J := by
    unfold Z
    rw [expect_product]
    exact trial_entering_pair_score A (insert p C) B D r hr d hd0 f g
      (fun π u v => F' (A.map π.toEmbedding,u) ((insert p C).map π.toEmbedding,v) 0)
      U V W hU hV hn (fun _ _ _ => hG _ _) hf4 (by rw [hcard]; exact hg4)
  have hI : |𝔼 w ∈ Z, test w * (grad w * c (w.1 p))| ≤ I := by
    have hm := trial_marked_fourier_score A C B D h p hp hroom f g c hc L R T U V
      hL hR hT hU hV hbound hf hg hf4 hg4 μ ρ hρ P Q hP hQ hPn hQn
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hm)
    unfold Z
    rw [expect_product]
    simp only [trial_order_expect_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, test, grad, hgrad, X, Y]
    congr 1
    refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    ring
  have hlinear : |𝔼 w ∈ Z, test w * grad w * step w| ≤ (J + I) / s := by
    have he : (𝔼 w ∈ Z, test w * grad w * step w) =
        ((𝔼 w ∈ Z, test w * (grad w * d (w.2 r))) -
          (𝔼 w ∈ Z, test w * (grad w * c (w.1 p)))) / s := by
      rw [← expect_sub_distrib, expect_div]
      refine expect_congr rfl fun w _ => ?_
      unfold step
      ring
    rw [he, abs_div, abs_of_pos hs0]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hJ hI)) hs0.le
  have htest : (𝔼 w ∈ Z, |test w|) ≤ R * T := by
    unfold Z
    rw [expect_product]
    exact trial_permuted_pair_product_L1 A (insert p C) B D f g R T hR hT hf
      (by rw [hcard]; exact hg)
  have hstep (w) (_ : w ∈ Z) : |step w| ≤ 2 * L / s := by
    unfold step
    rw [abs_div, abs_of_pos hs0, two_mul]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hdL _) (hbound _))) hs0.le
  have ht := trial_weighted_overlap_taylor Z Z (fun _ => 0) step test
    (fun w => F (X w.1 w.2) (Y p w.1 w.2))
    (fun w => F' (X w.1 w.2) (Y p w.1 w.2)) K (2*L) s 0 ((J+I)/s) (R*T)
    (fun _ => hder _ _) (fun _ => hlip _ _) hstep (by rw [sub_self, abs_zero])
    hlinear htest
  simp only [Z, expect_product, zero_add] at ht
  have hu := trial_order_fourier_base A C B D h h' p q hp hq hs hab hba hb hd
    f g R T hR hT hf hg μ σ hσ P Q hP hQ hPn hQn
  refine (abs_sub_le _ (E p (fun _ _ => 0)) _).trans (add_le_add ht ?_)
  simp only [E, X, Y, hval]
  exact hu

end
end Window.Pairs
