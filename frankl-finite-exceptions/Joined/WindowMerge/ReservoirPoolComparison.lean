module

public import Joined.WindowMerge.ReservoirReindex

@[expose] public section

open scoped BigOperators

set_option synthInstance.maxSize 256

namespace WindowMerge

noncomputable section

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

abbrev ReservoirOutside (K₁ K₂ : ℕ) (O₁ O₂ Z : Type*) :=
  (Fin K₁ ⊕ O₁) ⊕ ((Fin K₂ ⊕ O₂) ⊕ Z)

def sharedReservoirPoolTest (v : Λ → ℝ) (l t u : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z) : ℝ :=
  ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
    jointOrderedAverage (reservoirMergeTest F G)
      (∏ j ∈ Finset.range n.val,
        (1+(t/l) • (fun e => v (e (.inl (a j)))-v (e (.inr (.inr (o j)))))+
          (u/l) • (fun e => v (e (.inr (.inl (b j))))-v (e (.inr (.inr (o j)))))))

/-- The signed one-count law and the separately tilted law differ only by
their three Poisson truncation errors. -/
theorem reservoir_pool_expectation_compare
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (v : Λ → ℝ) (l l₁ l₂ t u : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hclip : |t| + |u| ≤ l/18) (hclip₁ : |t| + |u| ≤ l₁/18) (hclip₂ : |t| + |u| ≤ l₂/18)
    (hK₁ : ⌊l₁+l₁⌋₊ ≤ K₁) (hK₂ : ⌊l₂+l₂⌋₊ ≤ K₂)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hF : ∀ T, |F T| ≤ 1) (hG : ∀ T, |G T| ≤ 1) (hv : ∀ i j, |v i-v j| ≤ 1) :
    |sharedReservoirPoolTest v l t u F G a b o -
      separatePoolTest (K₁ := K₁) (K₂ := K₂) (I₁ := I₁) (I₂ := I₂)
        (O₁ := O₁) (O₂ := O₂) (Z := Z) v l₁ l₂ t u F G| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  let C := ReservoirOutside K₁ K₂ O₁ O₂ Z
  let ap (j : ℕ) : Fin K₁ ⊕ I₁ := .inl (Fin.ofNat K₁ j)
  let bp (j : ℕ) : Fin K₂ ⊕ I₂ := .inl (Fin.ofNat K₂ j)
  let oa (j : ℕ) : C := .inl (.inl (Fin.ofNat K₁ j))
  let ob (j : ℕ) : C := .inr (.inl (.inl (Fin.ofNat K₂ j)))
  have hFin {K M : ℕ} [NeZero K] (hM : M ≤ K) :
      Set.InjOn (Fin.ofNat K) (Finset.range M : Set ℕ) := by
    intro i hi j hj h
    have hi' : i < K := (Finset.mem_range.mp hi).trans_le hM
    have hj' : j < K := (Finset.mem_range.mp hj).trans_le hM
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using congrArg Fin.val h
  have hpos : ∀ e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ,
      |reservoirMergeTest F G e| ≤ 1 := by
    intro e
    rw [reservoirMergeTest, abs_mul]
    simpa only [one_mul] using mul_le_mul (hF _) (hG _) (abs_nonneg _) zero_le_one
  have hinv (π σ τ) (e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ) :
      reservoirMergeTest F G ((jointRowPermutation π σ τ).trans e) =
        reservoirMergeTest F G e := by
    unfold reservoirMergeTest
    congr 1
    · congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change (∃ i, e (Sum.inl (π i)) = x) ↔ (∃ i, e (Sum.inl i) = x)
      exact ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
    · congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change (∃ i, e (Sum.inr (Sum.inl (σ i))) = x) ↔ (∃ i, e (Sum.inr (Sum.inl i)) = x)
      exact ⟨fun ⟨i, h⟩ => ⟨σ i, h⟩, fun ⟨i, h⟩ => ⟨σ.symm i, by simpa using h⟩⟩
  have hs := joint_ordered_reset_experiments_compare_signed v (reservoirMergeTest F G) hv hpos hinv
    a ap b bp o oa ob l l₁ l₂ t u hl hl₁ hl₂ hclip hclip₁ hclip₂ ha hb ho
    (Sum.inl_injective.comp_injOn (hFin hK₁))
    (Sum.inl_injective.comp_injOn (hFin hK₂))
    ((Sum.inl_injective.comp Sum.inl_injective).comp_injOn (hFin hK₁))
    ((Sum.inr_injective.comp (Sum.inl_injective.comp Sum.inl_injective)).comp_injOn (hFin hK₂))
    (fun _ _ _ _ => Sum.inl_ne_inr)
  rw [← separate_pool_test_reindex]
  unfold sharedReservoirPoolTest
  convert hs using 5
  rename_i n _ m _
  apply congrArg (fun w => (resetCountMass l₁ n * resetCountMass l₂ m) *
    jointOrderedAverage (reservoirMergeTest F G) w)
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < K₁ := (Finset.mem_range.mp hj).trans_le ((Nat.le_of_lt_succ n.isLt).trans hK₁)
    ext e
    simp [separateLeftGap, orderedPoolGap, hj', ap, oa, reservoirMergeReindex,
      Fin.ofNat, Nat.mod_eq_of_lt hj']
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < K₂ := (Finset.mem_range.mp hj).trans_le ((Nat.le_of_lt_succ m.isLt).trans hK₂)
    ext e
    simp [separateRightGap, orderedPoolGap, hj', bp, ob, reservoirMergeReindex,
      Fin.ofNat, Nat.mod_eq_of_lt hj']

end
end WindowMerge
