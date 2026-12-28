module

public import Joined.Tree.ActualPrivateOrderLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Index the exact private read in order, first within its central
half and then within its fresh reserve. -/
private def privateReadEmbedding (m k M : ℕ) (h : 2*k+4*M ≤ m)
    (b : Bool) : Fin (k+M) ↪ Fin m where
  toFun x := ⟨if x.val < k then (if b then 2*k-1-x.val else x.val)
      else (if b then 2*k+M else 2*k)+(x.val-k),by
    have hz := x.isLt
    split <;> split <;> omega⟩
  inj' := by
    intro x y he
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    have hv := congrArg Fin.val he
    dsimp only at hv
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv <;>
      split at hv <;> split at hv <;> omega

private theorem order_interval_refl_membership {m : ℕ} (x : Fin m) (a b : ℕ) :
    x ∈ orderInterval (Function.Embedding.refl (Fin m)) a b ↔ a ≤ x.val ∧ x.val < a+b := by
  simp only [orderInterval,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.refl_apply,exists_eq_right]

set_option maxHeartbeats 430000 in
theorem private_trial_read_relabel (m k M : ℕ) (h : 2*k+4*M ≤ m) (b : Bool) :
    ∃ θ : Equiv.Perm (Fin m), ∀ u ≤ k+M, θ •
      orderInterval (Function.Embedding.refl (Fin m)) 0 u = privateTrialRead m k M u b := by
  let e := Fin.castLEEmb (show k+M ≤ m by omega)
  let f := privateReadEmbedding m k M h b
  obtain ⟨θ,hθ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  refine ⟨θ,?_⟩
  intro u hu
  ext x
  rw [← image_smul]
  simp only [mem_image,order_interval_refl_membership,zero_le,zero_add,true_and]
  have he : (∃ y : Fin m, y.val < u ∧ θ • y = x) ↔
      ∃ z : Fin (k+M), z.val < u ∧ f z = x := by
    constructor
    · rintro ⟨y,hy,hyx⟩
      let z : Fin (k+M) := ⟨y.val,by omega⟩
      exact ⟨z,hy,(hθ z).symm.trans hyx⟩
    · rintro ⟨z,hz,hzx⟩
      exact ⟨e z,hz,(hθ z).trans hzx⟩
  rw [he]
  cases b
  · simp only [privateTrialRead,Bool.false_eq_true,ite_false,privatePositionBlock,
      mem_union,order_interval_refl_membership,zero_le,zero_add,true_and]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hv := z.isLt
      change (if z.val < k then z.val else 2*k+(z.val-k)) < min k u ∨
        2*k ≤ (if z.val < k then z.val else 2*k+(z.val-k)) ∧
          (if z.val < k then z.val else 2*k+(z.val-k)) < 2*k+(u-k)
      split <;> omega
    · rintro hx
      let v := if x.val < min k u then x.val else k+(x.val-2*k)
      have hvl : v < u := by dsimp only [v]; split <;> omega
      refine ⟨⟨v,by omega⟩,hvl,Fin.ext ?_⟩
      change (if v < k then v else 2*k+(v-k)) = x.val
      dsimp only [v]
      split <;> split <;> omega
  · simp only [privateTrialRead,ite_true,privateSuffixPositionBlock,privatePositionBlock,
      mem_union,order_interval_refl_membership]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hv := z.isLt
      change (2*k-min k u ≤ (if z.val < k then 2*k-1-z.val else 2*k+M+(z.val-k)) ∧
          (if z.val < k then 2*k-1-z.val else 2*k+M+(z.val-k)) < 2*k-min k u+min k u) ∨
        (2*k+M ≤ (if z.val < k then 2*k-1-z.val else 2*k+M+(z.val-k)) ∧
          (if z.val < k then 2*k-1-z.val else 2*k+M+(z.val-k)) < 2*k+M+(u-k))
      split <;> omega
    · rintro hx
      let v := if x.val < 2*k then 2*k-1-x.val else k+(x.val-(2*k+M))
      have hvl : v < u := by dsimp only [v]; split <;> omega
      refine ⟨⟨v,by omega⟩,hvl,Fin.ext ?_⟩
      change (if v < k then 2*k-1-v else 2*k+M+(v-k)) = x.val
      dsimp only [v]
      split <;> split <;> omega

theorem private_trial_read_at_center (m k M : ℕ) (b : Bool) :
    privateTrialRead m k M k b = privateTrialCentral m k b := by
  cases b <;> simp [privateTrialRead,privateTrialCentral,privateSuffixPositionBlock,privatePositionBlock,
    show 2*k-k = k by omega,orderInterval] <;> intro x hx <;> simp only [mem_filter,mem_univ,true_and] at hx <;> omega

set_option maxHeartbeats 470000 in
/-- Relabeling the positions of a private order gives the ordinary
single-row cutoff and preserves its unordered central row. -/
theorem private_trial_cutoff_relabel {m N n : ℕ} (A : CompletedOrderData m N n) (b : Bool)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    ∃ θ : OrderPair m N, ∀ p : OrderPair m N,
      privateTrialCutoff A b p = A.clippedCutoff 1 (p*θ) ∧
      (p*θ).1 • privateTrialCentral m A.K false = p.1 • privateTrialCentral m A.K b ∧
      (p*θ).2 • privateTrialCentral N A.g false = p.2 • privateTrialCentral N A.g b := by
  obtain ⟨σ,hσ⟩ := private_trial_read_relabel m A.K A.M hroomI b
  obtain ⟨τ,hτ⟩ := private_trial_read_relabel N A.g A.M hroomO b
  refine ⟨(σ,τ),fun p => ⟨?_,?_,?_⟩⟩
  · simp only [privateTrialCutoff,CompletedOrderData.clippedCutoff,CompletedOrderData.lo,
      CompletedOrderData.hi,CompletedOrderData.pool,chainPool,Nat.cast_one,one_mul,neg_mul,neg_one_mul]
    have hcongr (lo hi : ℤ) (F G : ℤ → Prop) (h : ∀ z ∈ Ioc lo hi, F z ↔ G z) :
        lastPassing lo hi F = lastPassing lo hi G := by
      classical
      have he : (Ioc lo hi).filter F = (Ioc lo hi).filter G := by
        ext z
        simp only [mem_filter]
        exact and_congr_right (h z)
      simp only [lastPassing,he]
    apply hcongr
    intro z hz
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hz
    have hk : ((A.K : ℤ)+z).toNat ≤ A.K+A.M := by omega
    have hg : ((A.g : ℤ)-z).toNat ≤ A.g+A.M := by omega
    have hpre {a n : ℕ} (p : Equiv.Perm (Fin a)) (s : Fin a ↪ Fin n) (j : ℕ) :
        orderPrefix (p.toEmbedding.trans s) j =
          (p • orderInterval (Function.Embedding.refl (Fin a)) 0 j).map s := by
      rw [← interval_using_permutation]
      simp only [orderPrefix,orderInterval,map_map,zero_le,true_and,zero_add]
    rw [hpre,hpre]
    simp only [Prod.fst_mul,Prod.snd_mul,mul_smul,hσ _ hk,hτ _ hg]
  · simp only [Prod.fst_mul,mul_smul,privateTrialCentral,Bool.false_eq_true,ite_false,hσ A.K (Nat.le_add_right _ _)]
    rw [private_trial_read_at_center,privateTrialCentral]
  · simp only [Prod.snd_mul,mul_smul,privateTrialCentral,Bool.false_eq_true,ite_false,hτ A.g (Nat.le_add_right _ _)]
    rw [private_trial_read_at_center,privateTrialCentral]

/-- Each private completion has the ordinary cutoff marginal. -/
theorem private_trial_cutoff_marginal {m N n : ℕ} (A : CompletedOrderData m N n) (b : Bool)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) (F : ℤ → ℝ) :
    (𝔼 p : OrderPair m N, F (privateTrialCutoff A b p)) = 𝔼 p : OrderPair m N, F (A.clippedCutoff 1 p) := by
  obtain ⟨θ,hθ⟩ := private_trial_cutoff_relabel A b hroomI hroomO hclip
  exact Fintype.expect_equiv (Equiv.mulRight θ) _ _ (fun p => congrArg F (hθ p).1)


end WindowTree
