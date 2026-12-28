module

public import Joined.TrialAggregateDisjoint
public import Joined.TrialRankWeight
public import Joined.TripleOrderStep
public import Joined.TripleProductLine

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_aggregate_overlap (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β)
    (hdj : Disjoint A C) (p : α) (hp : p ∈ A)
    (hdj' : Disjoint B D) (q : α) (hq : q ∉ A ∪ C)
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
    (hdL : ∀ x, |d x| ≤ L) (s : ℝ) (hs1 : 1 ≤ s)
    (η : ℝ) (hη : 0 < η)
    (hA : (η*s)^2 ≤ A.card) (hC : (η*s)^2 ≤ ↑(C.card+1 : ℕ))
    (hD : (η*s)^2 ≤ (Fintype.card β : ℝ) - (B ∪ D).card)
    {Ω : Type*} (O : Finset Ω) (ho : O.Nonempty)
    (σ : Ω → Equiv.Perm α) (ρ : Ω → Equiv.Perm β) :
    let Z := 2 * (u.1^2 * (p₁ : ℝ) + u.2^2 * (p₂ : ℝ))
    let H := N*(1+Z)
    let W := fun X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore c d s X U) (trialPartScore c d s Y V)
    let earlier (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      f (A.map π.toEmbedding) (B.map τ.toEmbedding) *
        g ((insert p C).map π.toEmbedding) (D.map τ.toEmbedding) *
        W ((A.erase p).map π.toEmbedding) ((insert p C).map π.toEmbedding)
          ((insert r B).map τ.toEmbedding) (D.map τ.toEmbedding)
    |(𝔼 o : Equiv.Perm α × Equiv.Perm β, 𝔼 w ∈ O, earlier (o.1 * σ w) (o.2 * ρ w)) -
      trialCentral A (insert q C) B D f g W| ≤
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2) / s^2 * (R*T) +
      (10*L*H/η) / s^2 * (U*V) := by
  intro Z H W earlier
  let a (t : Finset α × Finset β) := trialPartScore c d s t.1 t.2 • u
  let b (t : Finset α × Finset β) := trialPartScore c d s t.1 t.2 • v
  have hstep := (triple_order_step p₁ p₂ N hN A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD a b u).1
  have hdq : Disjoint A (insert q C) :=
    disjoint_insert_right.mpr ⟨fun he => hq (mem_union_left _ he),hdj⟩
  rw [trial_reorder_aggregate O ho σ ρ earlier]
  unfold trialCentral LastTools.smean
  rw [← trial_disjoint_product_order A (insert q C) B D hdq hdj'
    (fun X Y U V => f X U * g Y V * W X Y U V)]
  refine le_trans (le_of_eq ?_) hstep
  apply congrArg abs
  refine congrArg₂ (· - ·) ?_ ?_
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    unfold earlier
    refine congrArg (fun x : ℝ => f _ _ * g _ _ * x) ?_
    rw [map_erase]
    unfold W
    simp only [map_insert]
    rw [trial_shift_at_boundary c d s (A.map π.toEmbedding) (B.map τ.toEmbedding) (π.toEmbedding p) (τ.toEmbedding r)
      (by simpa using hp) (by simpa using (show r ∉ B from fun he => hr (mem_union_left _ he)))]
    simp only [a,b,tripleProductWeight,map_insert,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Equiv.coe_toEmbedding]
    push_cast
    congr 2
    ring
  · refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    simp [W,a,b,tripleProductWeight]

end Window.Pairs
