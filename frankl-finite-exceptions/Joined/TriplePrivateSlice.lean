module

public import Joined.TrialDisjointProduct
public import Joined.TrialOldWeight
public import Joined.TripleOrderStep

@[expose] public section

open Finset
open scoped NNReal BigOperators

namespace Window.Pairs
set_option maxHeartbeats 2000000

theorem triple_private_slice_step (v₁ v₂ : ℝ≥0) (M : ℝ) (hM : 0 ≤ M) :
    ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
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
    (b : Finset α × Finset β → ℝ × ℝ) (u : ℝ × ℝ),
    let W (w : ℝ × ℝ) := M * Real.exp (-((v₁ : ℝ)*w.1^2 + (v₂ : ℝ)*w.2^2)/2)
    let Z := 2 * (u.1^2 * (v₁ : ℝ) + u.2^2 * (v₂ : ℝ))
    let H := M*(1+Z)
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
    |E (A.card-1) (B.card+1) prior - E A.card B.card f| ≤
      ((8*L*H/η + 4*(M*Z)*L^2 + 800*M/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V)) := by
  intro α β _ _ _ _ A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD b u
    W Z H score E prior
  have hm := (triple_order_step v₁ v₂ M hM A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V
    hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD
    (fun z => score z.1 z.2 • u) b u).2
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
    simp only [F, W, zero_smul, add_zero]

end Window.Pairs
