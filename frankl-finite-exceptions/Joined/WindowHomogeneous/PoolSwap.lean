module

public import Joined.WindowHomogeneous.PoolCalc

@[expose] public section

/-! The pool law read on the complement, and its independence of the names of the positions. -/

open WindowMerge
open scoped BigOperators
namespace WindowHomogeneous

theorem exists_extend {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (s : Finset A)
    (f : A → B) (hf : Set.InjOn f s) (h : Fintype.card A = Fintype.card B) :
    ∃ e : A ≃ B, ∀ x ∈ s, e x = f x := by
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset B))
    (by rw [h,Finset.card_univ]) (s := s) (f := f) (Finset.subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x),hg⟩

theorem prefix_equiv {K K' : ℕ} {J J' : Type*} [Fintype J] [Fintype J'] [DecidableEq J]
    [DecidableEq J']
      (h : Fintype.card (Fin K ⊕ J) = Fintype.card (Fin K' ⊕ J')) (n : ℕ) (hn : n ≤ K)
      (hn' : n ≤ K') : ∃ e : Fin K ⊕ J ≃ Fin K' ⊕ J', ∀ j (hj : j < n),
      e (.inl ⟨j,hj.trans_le hn⟩) = .inl ⟨j,hj.trans_le hn'⟩ := by
  rcases Nat.eq_zero_or_pos n with h₀ | h₀
  · exact ⟨Fintype.equivOfCardEq h,fun j hj => absurd hj (by omega)⟩
  let f : Fin K ⊕ J → Fin K' ⊕ J' := fun x => .inl (Sum.elim (fun k : Fin K => if hk : k.val < n then
    ⟨k,hk.trans_le hn'⟩ else ⟨0,h₀.trans_le hn'⟩) (fun _ : J => ⟨0,h₀.trans_le hn'⟩) x)
  let S : Finset (Fin K ⊕ J) := Finset.univ.filter fun x => ∃ k : Fin K, k.val < n ∧ x = .inl k
  obtain ⟨e,he⟩ := exists_extend S f (by
    intro x hx y hy hxy
    obtain ⟨k,hk,rfl⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨m,hm,rfl⟩ := (Finset.mem_filter.mp hy).2
    simp only [f,Sum.elim_inl,hk,hm,dite_true,Sum.inl.injEq,Fin.mk.injEq] at hxy
    exact congrArg _ (Fin.ext hxy)) h
  refine ⟨e,fun j hj => ?_⟩
  rw [he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,_⟩,hj,rfl⟩)]
  simp only [f,Sum.elim_inl,hj,dite_true]

section
variable {K K' : ℕ} {I O I' O' Λ : Type*} [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
  [DecidableEq I] [DecidableEq O] [DecidableEq I'] [DecidableEq O'] [Fintype Λ] [DecidableEq Λ]

theorem poolExpect_reindex (e : PoolPositions K I O ≃ PoolPositions K' I' O')
    (f g : Finset Λ → ℝ) (u : (PoolPositions K I O ≃ Λ) → ℝ) (w : (PoolPositions K' I' O' ≃ Λ) → ℝ)
    (h : ∀ p : PoolPositions K' I' O' ≃ Λ,
      f (referencePool (e.trans p))*u (e.trans p) = g (referencePool p)*w p) :
    poolExpect (K := K) (I := I) (O := O) f u = poolExpect (K := K') (I := I') (O := O') g w := by
  let E : (PoolPositions K' I' O' ≃ Λ) ≃ (PoolPositions K I O ≃ Λ) :=
    ⟨fun p => e.trans p,fun p => e.symm.trans p,fun p => by ext; simp,fun p => by ext; simp⟩
  change (∑ p, f (referencePool p)*u p)/_ = (∑ p, g (referencePool p)*w p)/_
  rw [← E.sum_comp,Fintype.card_congr E]
  congr 1
  exact Finset.sum_congr rfl fun p _ => h p

/-- Other names for the positions, with the same first pairs. -/
theorem tilted_reindex (v : Λ → ℝ) (l t : ℝ) (f : Finset Λ → ℝ) (hK : ⌊l+l⌋₊ ≤ K)
    (hK' : ⌊l+l⌋₊ ≤ K') (hI : Fintype.card (Fin K ⊕ I) = Fintype.card (Fin K' ⊕ I'))
    (hO : Fintype.card (Fin K ⊕ O) = Fintype.card (Fin K' ⊕ O')) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t f =
      tiltedPoolExpect (K := K') (I := I') (O := O') v l t f := by
  classical
  obtain ⟨e₁,h₁⟩ := prefix_equiv hI _ hK hK'
  obtain ⟨e₂,h₂⟩ := prefix_equiv hO _ hK hK'
  let e : PoolPositions K I O ≃ PoolPositions K' I' O' := Equiv.sumCongr e₁ e₂
  have hr (p : PoolPositions K' I' O' ≃ Λ) : referencePool (e.trans p) = referencePool p := by
    ext a
    simp only [referencePool,Finset.mem_image,Finset.mem_univ,true_and,Equiv.trans_apply]
    exact (e₁.surjective.exists (p := fun j => p (Sum.inl j) = a)).symm
  have hs (p : PoolPositions K' I' O' ≃ Λ) (j : ℕ) (hj : j < ⌊l+l⌋₊) :
      poolSlot v j (e.trans p) = poolSlot v j p := by
    simp only [poolSlot,hj.trans_le hK,hj.trans_le hK',dite_true,Equiv.trans_apply]
    change v (p (.inl (e₁ _)))-v (p (.inr (e₂ _))) = _
    rw [h₁ j hj,h₂ j hj]
  have hn (n : ℕ) (hn : n ≤ ⌊l+l⌋₊) :
      poolExpect (K := K) (I := I) (O := O) f (∏ j ∈ Finset.range n, (1+(t/l) • poolSlot v j)) =
      poolExpect (K := K') (I := I') (O := O') f
        (∏ j ∈ Finset.range n, (1+(t/l) • poolSlot v j)) := by
    refine poolExpect_reindex e _ _ _ _ fun p => ?_
    rw [hr]
    simp only [Finset.prod_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [hs p j ((Finset.mem_range.mp hj).trans_le hn)]
  have h₀ := hn 0 (Nat.zero_le _)
  simp only [Finset.range_zero,Finset.prod_empty] at h₀
  unfold tiltedPoolExpect
  simp only
  rw [h₀]
  congr 1
  exact Finset.sum_congr rfl fun n h => by
    rw [hn n (Nat.le_of_lt_succ (Finset.mem_range.mp h))]

/-- The complement of the pool at `t` is the pool of the other side at `-t`. -/
theorem tilted_swap (v : Λ → ℝ) (l t : ℝ) (f : Finset Λ → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t (fun S => f Sᶜ) =
      tiltedPoolExpect (K := K) (I := O) (O := I) v l (-t) f := by
  classical
  let e : PoolPositions K I O ≃ PoolPositions K O I := Equiv.sumComm _ _
  have hr (p : PoolPositions K O I ≃ Λ) : (referencePool (e.trans p))ᶜ = referencePool p := by
    ext a
    simp only [referencePool,Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and,
      Equiv.trans_apply]
    change ¬(∃ j, p (.inr j) = a) ↔ ∃ j, p (.inl j) = a
    obtain ⟨b,rfl⟩ := p.surjective a
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rcases b with b | b <;> simp
  have hs (p : PoolPositions K O I ≃ Λ) (j : ℕ) :
      poolSlot v j (e.trans p) = -poolSlot v j p := by
    unfold poolSlot
    split_ifs
    · change v (p (.inr _))-v (p (.inl _)) = _
      ring
    · simp
  have hn (n : ℕ) :
      poolExpect (K := K) (I := I) (O := O) (fun S => f Sᶜ)
        (∏ j ∈ Finset.range n, (1+(t/l) • poolSlot v j)) =
      poolExpect (K := K) (I := O) (O := I) f
        (∏ j ∈ Finset.range n, (1+(-t/l) • poolSlot v j)) := by
    refine poolExpect_reindex e _ _ _ _ fun p => ?_
    rw [hr]
    simp only [Finset.prod_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,hs,smul_eq_mul]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by ring
  have h₀ := hn 0
  simp only [Finset.range_zero,Finset.prod_empty] at h₀
  unfold tiltedPoolExpect
  simp only [hn,h₀]

end
end WindowHomogeneous
