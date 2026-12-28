module

public import Joined.TrialOwnedOrder

@[expose] public section

open Finset
open scoped BigOperators NNReal

namespace Window.Pairs
set_option maxHeartbeats 1500000

/-- Reverse the score change of a private move on its disjoint branch. -/
theorem trial_disjoint_private_shift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (p : α) (hp : p ∈ A)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hbound : ∀ x, |c x| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (hg : (𝔼 X ∈ powersetCard C.card (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (hg4 : (𝔼 X ∈ powersetCard C.card (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4)
    (r : β) (hr : r ∉ B ∪ D) (d : β → ℝ) (hd0 : ∑ x : β, d x = 0)
    (hdL : ∀ x, |d x| ≤ L) (s : ℝ) (hs0 : 0 < s)
    (W : ℝ) (hW : 0 ≤ W)
    (F F' : (Finset α × Finset β) → (Finset α × Finset β) → ℝ → ℝ) (K : ℝ≥0)
    (hder : ∀ X Y t, HasDerivAt (F X Y) (F' X Y t) t)
    (hlip : ∀ X Y, LipschitzWith K (F' X Y))
    (hgrad : ∀ X Y, |F' X Y 0| ≤ W) :
    let n : ℝ := A.card
    let m : ℝ := Fintype.card β
    let k : ℝ := (B ∪ D).card
    let X (π : Equiv.Perm α) (τ : Equiv.Perm β) := (A.map π.toEmbedding, B.map τ.toEmbedding)
    let Y (π : Equiv.Perm α) (τ : Equiv.Perm β) := (C.map π.toEmbedding, D.map τ.toEmbedding)
    let E (δ : Equiv.Perm α → Equiv.Perm β → ℝ) :=
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        f (X π τ).1 (X π τ).2 * g (Y π τ).1 (Y π τ).2 * F (X π τ) (Y π τ) (δ π τ)
    let I := U * V * (W * Real.sqrt (n * (Fintype.card α - n) /
      (Fintype.card α * (Fintype.card α - 1)) * (∑ x : α, c x ^ 2) / n^2))
    let J := U * V * (W * Real.sqrt (k * (m-k) / (m * (m-1)) *
      (∑ x : β, d x ^ 2) / (m-k)^2))
    |E (fun π τ => (d (τ r) - c (π p)) / s) - E (fun _ _ => 0)| ≤
      (J + I) / s + (K : ℝ) * (2 * L / s)^2 * (R * T) := by
  intro n m k X Y E I J
  let Z := (univ : Finset (Equiv.Perm α)) ×ˢ (univ : Finset (Equiv.Perm β))
  let test (w : Equiv.Perm α × Equiv.Perm β) :=
    f (X w.1 w.2).1 (X w.1 w.2).2 * g (Y w.1 w.2).1 (Y w.1 w.2).2
  let grad (w : Equiv.Perm α × Equiv.Perm β) := F' (X w.1 w.2) (Y w.1 w.2) 0
  let step (w : Equiv.Perm α × Equiv.Perm β) := (d (w.2 r) - c (w.1 p)) / s
  have hJ : |𝔼 w ∈ Z, test w * (grad w * d (w.2 r))| ≤ J := by
    unfold Z
    rw [expect_product]
    exact trial_entering_pair_score A C B D r hr d hd0 f g
      (fun π u v => F' (A.map π.toEmbedding,u) (C.map π.toEmbedding,v) 0)
      U V W hU hV hW (fun _ _ _ => hgrad _ _) hf4 hg4
  have hI : |𝔼 w ∈ Z, test w * (grad w * c (w.1 p))| ≤ I := by
    unfold Z
    rw [expect_product, expect_comm]
    exact trial_owned_pair_score B D A C h p hp c hc (fun u x => f x u)
      (fun v y => g y v) (fun τ x y => F' (x,B.map τ.toEmbedding) (y,D.map τ.toEmbedding) 0)
      U V W hU hV hW (fun _ _ _ => hgrad _ _) (by rw [expect_comm]; exact hf4)
      (by rw [expect_comm]; exact hg4)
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
    exact trial_permuted_pair_product_L1 A C B D f g R T hR hT hf
      hg
  have hstep (w) (_ : w ∈ Z) : |step w| ≤ 2 * L / s := by
    unfold step
    rw [abs_div, abs_of_pos hs0, two_mul]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hdL _) (hbound _))) hs0.le
  have ht := trial_weighted_overlap_taylor Z Z (fun _ => 0) step test
    (fun w => F (X w.1 w.2) (Y w.1 w.2))
    (fun w => F' (X w.1 w.2) (Y w.1 w.2)) K (2*L) s 0 ((J+I)/s) (R*T)
    (fun _ => hder _ _) (fun _ => hlip _ _) hstep (by rw [sub_self, abs_zero])
    hlinear htest
  simp only [Z, expect_product, zero_add] at ht
  exact ht

end Window.Pairs
