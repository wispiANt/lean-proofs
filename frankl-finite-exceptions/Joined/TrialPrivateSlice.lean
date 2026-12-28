module

public import Joined.TrialAllowedStep
public import Joined.TrialDisjointProduct
public import Joined.TrialOldWeight

@[expose] public section

open Finset
open scoped NNReal BigOperators

namespace Window.Pairs
set_option maxHeartbeats 2000000

/-- Consecutive disjoint slice expectations along a private path.
The first average uses the old score and the privately continued test.
The second uses the new score and the remaining continuation. -/
theorem trial_private_slice_step (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β)
    (_h : Disjoint A C) (p : α) (_hp : p ∈ A)
    (_h' : Disjoint B D) (q : α) (_hq : q ∉ A ∪ C)
    (_hs : (A.card : ℝ) + ↑(C.card+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab : (A.card : ℝ) ≤ 6 * ↑(C.card+1 : ℕ)) (_hba : (↑(C.card+1 : ℕ) : ℝ) ≤ 6 * A.card)
    (_hb : 0 < B.card) (_hd : 0 < D.card)
    (_hroom : A.card - 1 + 2 * (C.card + 1) ≤ Fintype.card α)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (_hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hbound : ∀ x, |c x| ≤ L)
    (_hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (_hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (_hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (_hg4 : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4)
    (r : β) (_hr : r ∉ B ∪ D) (d : β → ℝ) (_hd0 : ∑ x : β, d x = 0)
    (_hdL : ∀ x, |d x| ≤ L) (s : ℝ) (_hs1 : 1 ≤ s)
    (η : ℝ) (_hη : 0 < η)
    (_hA : (η*s)^2 ≤ A.card) (_hC : (η*s)^2 ≤ ↑(C.card+1 : ℕ))
    (_hD : (η*s)^2 ≤ (Fintype.card β : ℝ) - (B ∪ D).card)
    (b : Finset α × Finset β → ℝ × ℝ) (u : ℝ × ℝ) (_hu : ‖u‖ = 1) (mixed : Bool),
    let Δ (w : ℝ × ℝ) := s * (weight w.1 w.2 - weight w.1 (w.2-1/s))
    let W (w : ℝ × ℝ) := if mixed then Δ w - Δ (w-(0,1/s)) else Δ w
    let score (X : Finset α) (U : Finset β) :=
      ((∑ x ∈ X, c x) + ∑ y ∈ U, d y) / s
    let E (a e : ℕ) (test : Finset α → Finset β → ℝ) :=
      𝔼 X ∈ powersetCard a (univ : Finset α),
        𝔼 Y ∈ powersetCard (C.card+1) (univ \ X),
          𝔼 S ∈ powersetCard e (univ : Finset β),
            𝔼 T ∈ powersetCard D.card (univ \ S),
              test X S * g Y T * W (score X S • u + b (Y,T))
    let prior (X : Finset α) (S : Finset β) :=
      𝔼 x ∈ univ \ X, 𝔼 y ∈ S, f (insert x X) (S.erase y)
    let δ : ℝ := if mixed then 1/s else 1
    |E (A.card-1) (B.card+1) prior - E A.card B.card f| ≤
      δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V)) := by
  obtain ⟨H,h₀⟩ := trial_allowed_one_step M decay
  refine ⟨H, ?_⟩
  intro weight v hweight
  obtain ⟨hH, h⟩ := h₀ weight v hweight
  refine ⟨hH, ?_⟩
  intro α β _ _ _ _ A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD b u hu mixed
    Δ W score E prior δ
  have hm := (h A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V
    hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD
    (fun z => score z.1 z.2 • u) b u hu mixed).2
  have hq' : q ∉ A ∧ q ∉ C := by simpa only [mem_union, not_or] using hq
  have hr' : r ∉ B ∧ r ∉ D := by simpa only [mem_union, not_or] using hr
  have hi : Disjoint A (insert q C) := disjoint_insert_right.mpr ⟨hq'.1,hdj⟩
  have ho : Disjoint (insert r B) D := disjoint_insert_left.mpr ⟨hr'.2,hdj'⟩
  let F (test : Finset α → Finset β → ℝ) (X Y : Finset α) (S T : Finset β) :=
    test X S * g Y T * W (score X S • u + b (Y,T))
  have e₀ := trial_disjoint_product_order (A.erase p) (insert q C) (insert r B) D
    (hi.mono_left (erase_subset _ _)) ho (F prior)
  have e₁ := trial_disjoint_product_order A (insert q C) B D hi hdj' (F f)
  rw [card_erase_of_mem hp, card_insert_of_notMem hq'.2, card_insert_of_notMem hr'.1] at e₀
  rw [card_insert_of_notMem hq'.2] at e₁
  refine le_trans (le_of_eq ?_) hm
  congr 1
  refine congrArg₂ (· - ·) (e₀.symm.trans ?_) (e₁.symm.trans ?_)
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    exact (trial_private_old_weight ((A.erase p).map π.toEmbedding)
      ((insert r B).map τ.toEmbedding) f c d s
      (g ((insert q C).map π.toEmbedding) (D.map τ.toEmbedding)) u
      (b ((insert q C).map π.toEmbedding,D.map τ.toEmbedding)) W).symm
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    simp only [F, W, Δ, zero_smul, add_zero]

end Window.Pairs
