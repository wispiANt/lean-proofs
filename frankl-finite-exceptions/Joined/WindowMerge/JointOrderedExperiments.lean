module

public import Joined.WindowMerge.JointCoefficientTable
public import Joined.WindowMerge.SeparateResetExpectation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem injective_partner_sum {O : Type*} (S T : Finset ℕ) (f g : ℕ → O)
    (hf : Set.InjOn f (S : Set ℕ)) (hg : Set.InjOn g (T : Set ℕ))
    (hfg : ∀ i ∈ S, ∀ j ∈ T, f i ≠ g j) :
    Function.Injective (Sum.elim (fun i : S => f i.val) (fun j : T => g j.val)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Subtype.ext (hf i.2 j.2 h))
  · exact (hfg i i.2 j j.2 h).elim
  · exact (hfg j j.2 i i.2 h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (hg i.2 j.2 h))

/-- The shared-triple and separate-pair tilt factors use exactly
the same bounded ordered coefficients. The two separate outside
segments are disjoint, while the shared outside segment is read
at two disjoint sets of marked slots. -/
theorem joint_ordered_reset_experiments_compare_signed {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (hv : ∀ i j, |v i-v j| ≤ 1) (hF : ∀ p, |F p| ≤ 1)
    (hinv : ∀ a b o p, F ((jointRowPermutation a b o).trans p) = F p)
    (a a' : ℕ → A) (b b' : ℕ → B) (o o₁ o₂ : ℕ → O)
    (l l₁ l₂ t u : ℝ) (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hclip : |t| + |u| ≤ l/18)
    (hclip₁ : |t| + |u| ≤ l₁/18) (hclip₂ : |t| + |u| ≤ l₂/18)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ha' : Set.InjOn a' (Finset.range ⌊l₁+l₁⌋₊ : Set ℕ))
    (hb' : Set.InjOn b' (Finset.range ⌊l₂+l₂⌋₊ : Set ℕ))
    (ho₁ : Set.InjOn o₁ (Finset.range ⌊l₁+l₁⌋₊ : Set ℕ))
    (ho₂ : Set.InjOn o₂ (Finset.range ⌊l₂+l₂⌋₊ : Set ℕ))
    (ho₁₂ : ∀ i ∈ Finset.range ⌊l₁+l₁⌋₊, ∀ j ∈ Finset.range ⌊l₂+l₂⌋₊, o₁ i ≠ o₂ j) :
    let E := jointOrderedAverage F
    let f (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inl (a i)))-v (p (.inr (.inr (o i))))
    let g (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inr (.inl (b i))))-v (p (.inr (.inr (o i))))
    let f' (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inl (a' i)))-v (p (.inr (.inr (o₁ i))))
    let g' (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inr (.inl (b' i))))-v (p (.inr (.inr (o₂ i))))
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+(t/l) • f i+(u/l) • g i))) -
    (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E ((∏ i ∈ Finset.range n.val, (1+(t/l₁) • f' i))*
        (∏ i ∈ Finset.range m.val, (1+(u/l₂) • g' i))))| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  intro E f g f' g'
  let M := max ⌊l+l⌋₊ (max ⌊l₁+l₁⌋₊ ⌊l₂+l₂⌋₊)
  refine joint_reset_experiments_compare_signed (jointOrderedExpect F) (jointOrderedExpect F) f g f' g' M l l₁ l₂ t u hl hl₁ hl₂ hclip hclip₁ hclip₂
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
    (jointMarkedCoefficientTable v F) (joint_marked_coefficient_table_bounded v F hv hF) ?_ ?_
  · intro n hn S hS T hT
    have hSn := hS.trans (Finset.range_subset_range.2 hn)
    have hTn := hT.trans (Finset.sdiff_subset.trans (Finset.range_subset_range.2 hn))
    refine joint_ordered_monomial_coefficient v F hinv S T a b o o
      (ha.mono hSn) (hb.mono hTn) (injective_partner_sum S T o o (ho.mono hSn) (ho.mono hTn) ?_)
    intro i hi j hj h
    have h' := ho (hSn hi) (hTn hj) h
    subst j
    exact (Finset.mem_sdiff.mp (hT hj)).2 hi
  · intro S hS T hT
    exact joint_ordered_monomial_coefficient v F hinv S T a' b' o₁ o₂
      (ha'.mono hS) (hb'.mono hT) (injective_partner_sum S T o₁ o₂ (ho₁.mono hS) (ho₂.mono hT)
        (fun i hi j hj => ho₁₂ i (hS hi) j (hT hj)))

theorem joint_ordered_reset_experiments_compare {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (hv : ∀ i j, |v i-v j| ≤ 1) (hF : ∀ p, |F p| ≤ 1)
    (hinv : ∀ a b o p, F ((jointRowPermutation a b o).trans p) = F p)
    (a a' : ℕ → A) (b b' : ℕ → B) (o o₁ o₂ : ℕ → O)
    (l l₁ l₂ t u : ℝ) (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hclip : t+u ≤ l/18)
    (hclip₁ : t+u ≤ l₁/18) (hclip₂ : t+u ≤ l₂/18)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ha' : Set.InjOn a' (Finset.range ⌊l₁+l₁⌋₊ : Set ℕ))
    (hb' : Set.InjOn b' (Finset.range ⌊l₂+l₂⌋₊ : Set ℕ))
    (ho₁ : Set.InjOn o₁ (Finset.range ⌊l₁+l₁⌋₊ : Set ℕ))
    (ho₂ : Set.InjOn o₂ (Finset.range ⌊l₂+l₂⌋₊ : Set ℕ))
    (ho₁₂ : ∀ i ∈ Finset.range ⌊l₁+l₁⌋₊, ∀ j ∈ Finset.range ⌊l₂+l₂⌋₊, o₁ i ≠ o₂ j) :
    let E := jointOrderedAverage F
    let f (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inl (a i)))-v (p (.inr (.inr (o i))))
    let g (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inr (.inl (b i))))-v (p (.inr (.inr (o i))))
    let f' (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inl (a' i)))-v (p (.inr (.inr (o₁ i))))
    let g' (i : ℕ) (p : JointRowPositions A B O ≃ Λ) :=
      v (p (.inr (.inl (b' i))))-v (p (.inr (.inr (o₂ i))))
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+(t/l) • f i+(u/l) • g i))) -
    (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E ((∏ i ∈ Finset.range n.val, (1+(t/l₁) • f' i))*
        (∏ i ∈ Finset.range m.val, (1+(u/l₂) • g' i))))| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  rw [← abs_of_nonneg ht, ← abs_of_nonneg hu] at hclip hclip₁ hclip₂
  exact joint_ordered_reset_experiments_compare_signed v F hv hF hinv
    a a' b b' o o₁ o₂ l l₁ l₂ t u hl hl₁ hl₂ hclip hclip₁ hclip₂
    ha hb ho ha' hb' ho₁ ho₂ ho₁₂


end
end WindowMerge
