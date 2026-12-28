module

public import Joined.Tree.ActualPrivateAgreement
public import Joined.Tree.ConditionalSubframe

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- One completed-order law given the unordered central row. -/
def privateTrialOrders {m N : ℕ} (k l : ℕ) (b : Bool) (U : Row m) (V : Row N) : Finset (OrderPair m N) :=
  ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • privateTrialCentral m k b = U)) ×ˢ
  ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • privateTrialCentral N l b = V))

theorem private_trial_order_completion {m N : ℕ} (k l : ℕ) (b : Bool) (p : OrderPair m N)
    (f : OrderPair m N → ℝ) :
    (𝔼 r ∈ privateTrialFixers m N k l b, f (p*r)) =
      𝔼 q ∈ privateTrialOrders k l b (p.1 • privateTrialCentral m k b) (p.2 • privateTrialCentral N l b), f q := by
  let C := privateTrialCentral m k b
  let D := privateTrialCentral N l b
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun r => r • C = C)
  let T := (univ : Finset (Equiv.Perm (Fin N))).filter (fun r => r • D = D)
  let P := (univ : Finset (Equiv.Perm (Fin m))).filter (fun r => r • C = p.1 • C)
  let Q := (univ : Finset (Equiv.Perm (Fin N))).filter (fun r => r • D = p.2 • D)
  change (𝔼 r ∈ S ×ˢ T, f (p*r)) = 𝔼 r ∈ P ×ˢ Q, f r
  rw [expect_product,expect_product]
  change (𝔼 r ∈ S, 𝔼 s ∈ T, f (p.1*r,p.2*s)) = 𝔼 r ∈ P, 𝔼 s ∈ Q, f (r,s)
  calc
    _ = 𝔼 r ∈ S, 𝔼 s ∈ Q, f (p.1*r,s) := expect_congr rfl fun r _ =>
      conditional_frame_order D (p.2 • D) p.2 rfl (fun s => f (p.1*r,s))
    _ = _ := conditional_frame_order C (p.1 • C) p.1 rfl (fun r => 𝔼 s ∈ Q, f (r,s))

theorem private_trial_order_nonempty {m N : ℕ} (k l : ℕ) (b : Bool) (U : Row m) (V : Row N)
    (hU : U ∈ slice m k) (hV : V ∈ slice N l) (hi : 2*k ≤ m) (ho : 2*l ≤ N) :
    (privateTrialOrders k l b U V).Nonempty := by
  have hcard (m k : ℕ) (hm : 2*k ≤ m) : (privateTrialCentral m k b).card = k :=
    orderInterval_card _ (show (if b then k else 0)+k ≤ m by split <;> omega)
  obtain ⟨p,hp⟩ := relabel_row ((hcard m k hi).trans (mem_powersetCard.mp hU).2.symm)
  obtain ⟨q,hq⟩ := relabel_row ((hcard N l ho).trans (mem_powersetCard.mp hV).2.symm)
  exact ⟨(p,q),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨mem_univ _,hq⟩⟩⟩

/-- The right and left central positions are exactly complementary
halves of the full positional frame. -/
theorem private_trial_central_complement (m k : ℕ) :
    privateTrialCentral m k true =
      orderInterval (Function.Embedding.refl (Fin m)) 0 (2*k) \ privateTrialCentral m k false := by
  ext x
  simp only [privateTrialCentral,ite_true,Bool.false_eq_true,ite_false,orderInterval,mem_sdiff,mem_map,
    mem_filter,mem_univ,true_and,Function.Embedding.refl_apply,zero_le,zero_add,exists_eq_right]
  omega

theorem private_trial_central_card (m k : ℕ) (b : Bool) (hm : 2*k ≤ m) :
    (privateTrialCentral m k b).card = k := by
  exact orderInterval_card _ (show (if b then k else 0)+k ≤ m by split <;> omega)

theorem private_trial_central_subset_left (m k : ℕ) :
    privateTrialCentral m k false ⊆ orderInterval (Function.Embedding.refl (Fin m)) 0 (2*k) := by
  intro x hx
  simp only [privateTrialCentral,Bool.false_eq_true,ite_false,orderInterval,mem_map,mem_filter,
    mem_univ,true_and,Function.Embedding.refl_apply,zero_le,zero_add,exists_eq_right] at hx ⊢
  omega

set_option maxHeartbeats 550000 in
/-- The conditional law of the two privately completed orders:
each half is chosen uniformly within the aggregate and the
completions depend only on their own unordered central sets. -/
theorem conditional_private_trial_law {m N k l : ℕ}
    (U : Row m) (V : Row N) (hu : U ∈ slice m (2*k)) (hv : V ∈ slice N (2*l))
    (hi : 2*k ≤ m) (ho : 2*l ≤ N) (F : OrderPair m N → OrderPair m N → ℝ) :
    let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*k)
    let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*l)
    let S := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U)) ×ˢ
      ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • O = V))
    (𝔼 p ∈ S, 𝔼 r ∈ privateTrialFixers m N k l false, 𝔼 s ∈ privateTrialFixers m N k l true, F (p*r) (p*s)) =
      𝔼 X ∈ U.powersetCard k, 𝔼 Y ∈ V.powersetCard l,
        𝔼 p ∈ privateTrialOrders k l false X Y,
          𝔼 q ∈ privateTrialOrders k l true (U \ X) (V \ Y), F p q := by
  intro I O S
  let C := privateTrialCentral m k false
  let D := privateTrialCentral N l false
  let f (X : Row m) (Y : Row N) := 𝔼 p ∈ privateTrialOrders k l false X Y,
    𝔼 q ∈ privateTrialOrders k l true (U \ X) (V \ Y), F p q
  have hdis {n : ℕ} (π : Equiv.Perm (Fin n)) (B C : Row n) :
      π • (B \ C) = (π • B) \ (π • C) := by
    simp only [← image_smul]
    exact Finset.image_sdiff B C π.injective
  have hiC : C ∈ I.powersetCard k :=
    mem_powersetCard.mpr ⟨private_trial_central_subset_left m k,private_trial_central_card m k false hi⟩
  have hoC : D ∈ O.powersetCard l :=
    mem_powersetCard.mpr ⟨private_trial_central_subset_left N l,private_trial_central_card N l false ho⟩
  have hiU : I.card = U.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hu).2.symm
  have hoV : O.card = V.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hv).2.symm
  calc
    _ = 𝔼 p ∈ S, f (p.1 • C) (p.2 • D) := by
      refine expect_congr rfl fun p hp => ?_
      obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
      have hp₁' : p.1 • I = U := (mem_filter.mp hp₁).2
      have hp₂' : p.2 • O = V := (mem_filter.mp hp₂).2
      simp_rw [private_trial_order_completion]
      simp only [private_trial_central_complement m k,private_trial_central_complement N l,
        hdis,show orderInterval _ 0 (2*k) = I from rfl,
        show orderInterval _ 0 (2*l) = O from rfl,hp₁',hp₂',f,C,D]
      exact private_trial_order_completion k l false p
        (fun a => 𝔼 q ∈ privateTrialOrders k l true (U \ (p.1 • C)) (V \ (p.2 • D)), F a q)
    _ = _ := by
      dsimp only [S]
      rw [expect_product]
      calc
        _ = 𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U),
            𝔼 Y ∈ V.powersetCard l, f (p • C) Y := expect_congr rfl fun p _ =>
              conditional_subframe_order O V D hoC hoV (f (p • C))
        _ = _ := conditional_subframe_order I U C hiC hiU (fun X => 𝔼 Y ∈ V.powersetCard l, f X Y)

end WindowTree
