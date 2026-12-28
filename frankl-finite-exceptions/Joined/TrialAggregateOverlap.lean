module

public import Joined.TrialAggregateDisjoint
public import Joined.TrialRankWeight

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_aggregate_overlap (M decay : ℝ) :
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
    (z : ℤ) {Ω : Type*} (O : Finset Ω) (ho : O.Nonempty)
    (σ : Ω → Equiv.Perm α) (ρ : Ω → Equiv.Perm β),
    let W := trialRankWeight c d s weight z
    let earlier (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      f (A.map π.toEmbedding) (B.map τ.toEmbedding) *
        g ((insert p C).map π.toEmbedding) (D.map τ.toEmbedding) *
        W ((A.erase p).map π.toEmbedding) ((insert p C).map π.toEmbedding)
          ((insert r B).map τ.toEmbedding) (D.map τ.toEmbedding)
    |(𝔼 o : Equiv.Perm α × Equiv.Perm β, 𝔼 w ∈ O, earlier (o.1 * σ w) (o.2 * ρ w)) -
      trialCentral A (insert q C) B D f g W| ≤
      (8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
      (10*L*H/η) / s^2 * (U*V) := by
  obtain ⟨H,hh⟩ := trial_allowed_one_step M decay
  refine ⟨H,?_⟩
  intro weight v hw
  obtain ⟨hH,h⟩ := hh weight v hw
  refine ⟨hH,?_⟩
  intro α β _ _ _ _ A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD z Ω O ho σ ρ W earlier
  let a (t : Finset α × Finset β) := (trialPartScore c d s t.1 t.2,
    (z : ℝ)/s-trialPartScore c d s t.1 t.2)
  let b (t : Finset α × Finset β) := (-trialPartScore c d s t.1 t.2,-trialPartScore c d s t.1 t.2)
  have hu : ‖((1,-1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hstep := (h A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD a b (1,-1) hu false).1
  have hdq : Disjoint A (insert q C) :=
    disjoint_insert_right.mpr ⟨fun he => hq (mem_union_left _ he),hdj⟩
  rw [trial_reorder_aggregate O ho σ ρ earlier]
  unfold trialCentral LastTools.smean
  rw [← trial_disjoint_product_order A (insert q C) B D hdq hdj'
    (fun X Y U V => f X U * g Y V * W X Y U V)]
  simp only [Bool.false_eq_true,↓reduceIte,one_mul] at hstep
  refine le_trans (le_of_eq ?_) hstep
  apply congrArg abs
  refine congrArg₂ (· - ·) ?_ ?_
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    unfold earlier
    refine congrArg (fun x : ℝ => f _ _ * g _ _ * x) ?_
    rw [map_erase]
    apply Eq.symm
    apply trial_rank_eval
    rw [map_insert]
    apply trial_shift_at_boundary
    · simpa using hp
    · simpa using (show r ∉ B from fun he => hr (mem_union_left _ he))
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    refine congrArg (fun x : ℝ => f _ _ * g _ _ * x) ?_
    exact (trial_rank_eval c d s weight z _ _ _ _ _ _ 0 (add_zero _).symm).symm

end Window.Pairs
