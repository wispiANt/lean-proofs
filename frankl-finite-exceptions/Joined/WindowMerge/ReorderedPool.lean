module

public import Joined.WindowMerge.ChronologicalSharedPool

@[expose] public section

open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

private theorem indexed_equiv {S I : Type*} [Fintype S] [Fintype I] {K n : ℕ}
    (a : ℕ → S) (ha : Set.InjOn a (Finset.range n : Set ℕ))
    (hS : Fintype.card (Fin K ⊕ I) = Fintype.card S) (hK : n ≤ K) :
    ∃ E : (Fin K ⊕ I) ≃ S, ∀ i (hi : i < n), E (.inl ⟨i,hi.trans_le hK⟩) = a i := by
  classical
  let e := Fintype.equivOfCardEq hS
  let f (i : Fin n) := e (.inl (i.castLE hK))
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg (Fin.val (n := K)) (Sum.inl.inj (e.injective hij)))
  have hg : Function.Injective (fun i : Fin n => a i.val) := fun i j he =>
    Fin.ext (ha (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) he)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f _ hf hg
  exact ⟨e.trans p,fun i hi => hp ⟨i,hi⟩⟩

set_option maxHeartbeats 600000 in
theorem reordered_pool_expectation {P S T I O Λ : Type*} {K : ℕ}
    [Fintype P] [Fintype S] [Fintype T] [Fintype I] [Fintype O] [Fintype Λ]
    [DecidableEq P] [DecidableEq I] [DecidableEq O] [DecidableEq Λ]
    (j : S ⊕ T ≃ P) (v : Λ → ℝ) (F : Finset Λ → ℝ)
    (a : ℕ → S) (b : ℕ → T) (l t : ℝ)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hS : Fintype.card (Fin K ⊕ I) = Fintype.card S)
    (hT : Fintype.card (Fin K ⊕ O) = Fintype.card T) (hK : ⌊l+l⌋₊ ≤ K) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      (𝔼 e : P ≃ Λ, F (Finset.univ.image (e ∘ j ∘ Sum.inl)) *
        ∏ i ∈ Finset.range n.val, (1+t/l*(v (e (j (.inl (a i))))-v (e (j (.inr (b i)))))))) =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t F := by
  classical
  obtain ⟨A,hA⟩ := indexed_equiv a ha hS hK
  obtain ⟨B,hB⟩ := indexed_equiv b hb hT hK
  let E := (A.sumCongr B).trans j
  let U := Equiv.equivCongr E.symm (Equiv.refl Λ)
  have hU (e : P ≃ Λ) : U e = E.trans e := by
    ext i
    simp [U,Equiv.equivCongr_apply_apply]
  have href (e : P ≃ Λ) : referencePool (U e) = Finset.univ.image (e ∘ j ∘ Sum.inl) := by
    rw [hU]
    ext x
    simp only [referencePool,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply,E,
      Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨A i,h⟩,fun ⟨i,h⟩ => ⟨A.symm i,by rw [A.apply_symm_apply]; exact h⟩⟩
  rw [← poisson_pool_joint_expectation,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_congr U,Finset.sum_div,Finset.mul_sum]
  refine Fintype.sum_equiv U _ _ fun e => ?_
  have hprod : (∏ i ∈ Finset.range n.val, (1+t/l*poolSlot v i (U e))) =
      ∏ i ∈ Finset.range n.val, (1+t/l*(v (e (j (.inl (a i))))-v (e (j (.inr (b i)))))) := by
    apply Finset.prod_congr rfl
    intro i hi
    have h := (Finset.mem_range.mp hi).trans_le (Nat.le_of_lt_succ n.isLt)
    rw [poolSlot,dite_eq_left (h.trans_le hK),hU]
    simp only [E,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,hA i h,hB i h]
  rw [href,hprod]
  ring
end
end WindowMerge
