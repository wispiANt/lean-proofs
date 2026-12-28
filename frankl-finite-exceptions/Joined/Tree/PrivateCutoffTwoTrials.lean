module

public import Joined.Tree.PrivateCutoffConditionalLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A fiber of all choices for one independently completed trial of
the specified central union. -/
def centralPrivateTrialFiber {m N n : ℕ} (A : CompletedOrderData m N n) (U : Row m) (V : Row N) :
    Finset (OrderPair m N × (OrderPair m N × OrderPair m N)) :=
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
  let S := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • O = V))
  S ×ˢ (privateTrialFixers m N A.K A.g false ×ˢ privateTrialFixers m N A.K A.g true)

/-- The cutoff sum read from one fully specified private trial. -/
noncomputable def centralPrivateTrialSum {m N n : ℕ} (A : CompletedOrderData m N n)
    (p : OrderPair m N × (OrderPair m N × OrderPair m N)) : ℤ :=
  privateTrialCutoff A false (p.1*p.2.1)+privateTrialCutoff A true (p.1*p.2.2)

theorem central_private_trial_fiber_nonempty {m N n : ℕ} (A : CompletedOrderData m N n) (U : Row m) (V : Row N)
    (hU : U ∈ slice m (2*A.K)) (hV : V ∈ slice N (2*A.g)) (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    (centralPrivateTrialFiber A U V).Nonempty := by
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
  have hi : I.card = U.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hU).2.symm
  have ho : O.card = V.card := (orderInterval_card _ (by omega)).trans (mem_powersetCard.mp hV).2.symm
  obtain ⟨p,hp⟩ := relabel_row hi
  obtain ⟨q,hq⟩ := relabel_row ho
  exact ⟨((p,q),(1,1),(1,1)),mem_product.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨mem_univ _,hq⟩⟩,mem_product.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩,
     mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩⟩⟩⟩

theorem central_private_trial_fiber_law {m N n : ℕ} (A : CompletedOrderData m N n)
    (U : Row m) (V : Row N) (hu : U ∈ slice m (2*A.K)) (hv : V ∈ slice N (2*A.g))
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M)
    (F : ℤ → ℝ) :
    (𝔼 p ∈ centralPrivateTrialFiber A U V, F (centralPrivateTrialSum A p)) =
      centralCutoffSumAverage A U V F := by
  simp only [centralPrivateTrialFiber,centralPrivateTrialSum,expect_product]
  simpa only [expect_product] using conditional_private_cutoff_sum_law A U V hu hv hroomI hroomO hclip F

set_option maxHeartbeats 550000 in
/-- The disagreement probability is the conditional mean of two
independent draws from the same actual union fiber. -/
theorem actual_private_two_trials_law {m N n : ℕ} (A : CompletedOrderData m N n)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) (F : ℤ → ℤ → ℝ) :
    let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
    let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
    let R := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = I)) ×ˢ
      ((univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = O))
    let S := privateTrialFixers m N A.K A.g false
    let T := privateTrialFixers m N A.K A.g true
    (𝔼 p : OrderPair m N, 𝔼 r ∈ R, 𝔼 s ∈ S, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
      F (centralPrivateTrialSum A (p,s,t)) (centralPrivateTrialSum A (p*r,s',t'))) =
      𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g),
        𝔼 p ∈ centralPrivateTrialFiber A U V, 𝔼 q ∈ centralPrivateTrialFiber A U V,
          F (centralPrivateTrialSum A p) (centralPrivateTrialSum A q) := by
  intro I O R S T
  have hi : I ∈ slice m (2*A.K) := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have ho : O ∈ slice N (2*A.g) := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  rw [private_two_part_frame_pair_disintegration I O hi ho
    (fun p q => 𝔼 s ∈ S, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
      F (centralPrivateTrialSum A (p,s,t)) (centralPrivateTrialSum A (q,s',t')))]
  simp only [centralPrivateTrialFiber]
  refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_
  let Q := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • O = V))
  change (𝔼 p ∈ Q, 𝔼 q ∈ Q, 𝔼 s ∈ S, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
    F (centralPrivateTrialSum A (p,s,t)) (centralPrivateTrialSum A (q,s',t'))) =
      𝔼 p ∈ Q ×ˢ (S ×ˢ T), 𝔼 q ∈ Q ×ˢ (S ×ˢ T),
        F (centralPrivateTrialSum A p) (centralPrivateTrialSum A q)
  simp only [expect_product]
  refine expect_congr rfl fun p _ => ?_
  calc
    _ = 𝔼 s ∈ S, 𝔼 q ∈ Q, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
        F (centralPrivateTrialSum A (p,s,t)) (centralPrivateTrialSum A (q,s',t')) := expect_comm ..
    _ = _ := expect_congr rfl fun s _ => expect_comm ..

theorem actual_private_disagreement_fiber {m N n : ℕ} (A : CompletedOrderData m N n)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    privateDisagreementProbability A =
      𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g),
        𝔼 p ∈ centralPrivateTrialFiber A U V, 𝔼 q ∈ centralPrivateTrialFiber A U V,
          cutoffMismatch (centralPrivateTrialSum A p) (centralPrivateTrialSum A q) := by
  exact actual_private_two_trials_law A hI hO cutoffMismatch

end WindowTree
