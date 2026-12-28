module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Joined.WindowMerge.JointOrderCoefficients

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Distinct position assignments for one monomial, with the
outside partners disjoint across the two kinds of marks. -/
structure JointMarkedLayout (A B O : Type*) (j k : ℕ) where
  left : Fin j ↪ A
  right : Fin k ↪ B
  outside : (Fin j ⊕ Fin k) ↪ O

/-- The uniformly ordered reference and a row observable give a
linear functional on tilt weights. -/
def jointOrderedAverage {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (F g : (JointRowPositions A B O ≃ Λ) → ℝ) : ℝ :=
  (∑ p, F p*g p)/(Fintype.card (JointRowPositions A B O ≃ Λ):ℝ)

def jointOrderedExpect {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (F : (JointRowPositions A B O ≃ Λ) → ℝ) :
    ((JointRowPositions A B O ≃ Λ) → ℝ) →ₗ[ℝ] ℝ where
  toFun := jointOrderedAverage F
  map_add' g h := by simp only [jointOrderedAverage,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' c g := by
    simp only [jointOrderedAverage,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (F _) c,← Finset.mul_sum,mul_div_assoc]

open scoped Classical in
def jointMarkedCoefficientTable {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ) (j k : ℕ) : ℝ :=
  if h : Nonempty (JointMarkedLayout A B O j k) then
    let e := Classical.choice h
    jointOrderedCoefficient v F e.left e.right e.outside
  else 0

theorem joint_marked_coefficient_bounded {A B O Λ S T : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ] [Fintype S] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (a : S → A) (b : T → B) (o : S ⊕ T → O)
    (hv : ∀ i j, |v i-v j| ≤ 1) (hF : ∀ p, |F p| ≤ 1) :
    |jointOrderedCoefficient v F a b o| ≤ 1 := by
  let P := JointRowPositions A B O ≃ Λ
  unfold jointOrderedCoefficient
  rw [abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card P:ℝ) from Nat.cast_nonneg _)]
  by_cases h : (Fintype.card P:ℝ) = 0
  · rw [h,div_zero]
    exact zero_le_one
  · apply (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))).2
    rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p : P, (1:ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul,abs_mul,Finset.abs_prod,Finset.abs_prod]
        exact mul_le_one₀ (mul_le_one₀ (hF p)
          (Finset.prod_nonneg fun i _ => abs_nonneg _) (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hv _ _)))
          (Finset.prod_nonneg fun i _ => abs_nonneg _)
          (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hv _ _))
      _ = _ := by simp

theorem joint_marked_coefficient_table_bounded {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (hv : ∀ i j, |v i-v j| ≤ 1) (hF : ∀ p, |F p| ≤ 1) (j k : ℕ) :
    |jointMarkedCoefficientTable v F j k| ≤ 1 := by
  unfold jointMarkedCoefficientTable
  split
  · exact joint_marked_coefficient_bounded v F _ _ _ hv hF
  · simp

/-- The actual monomial uses only its degrees. The two partner
lists may come from the same marked pool or two disjoint pools. -/
theorem joint_ordered_monomial_coefficient {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (hF : ∀ a b o p, F ((jointRowPermutation a b o).trans p) = F p)
    (S T : Finset ℕ) (a : ℕ → A) (b : ℕ → B) (o₁ o₂ : ℕ → O)
    (ha : Set.InjOn a (S : Set ℕ)) (hb : Set.InjOn b (T : Set ℕ))
    (ho : Function.Injective (Sum.elim (fun i : S => o₁ i.val) (fun i : T => o₂ i.val))) :
    jointOrderedAverage F
      ((∏ i ∈ S, (fun p : JointRowPositions A B O ≃ Λ => v (p (.inl (a i)))-v (p (.inr (.inr (o₁ i)))))) *
       (∏ i ∈ T, (fun p : JointRowPositions A B O ≃ Λ => v (p (.inr (.inl (b i))))-v (p (.inr (.inr (o₂ i))))))) =
      jointMarkedCoefficientTable v F S.card T.card := by
  classical
  let e₁ := S.equivFin.symm
  let e₂ := T.equivFin.symm
  let e : JointMarkedLayout A B O S.card T.card :=
    ⟨⟨fun i => a (e₁ i),fun i j h => e₁.injective (Subtype.ext (ha (e₁ i).2 (e₁ j).2 h))⟩,
      ⟨fun i => b (e₂ i),fun i j h => e₂.injective (Subtype.ext (hb (e₂ i).2 (e₂ j).2 h))⟩,
      ⟨fun i => Sum.elim (fun i : S => o₁ i.val) (fun i : T => o₂ i.val) ((e₁.sumCongr e₂) i),
        ho.comp (e₁.sumCongr e₂).injective⟩⟩
  have he : Nonempty (JointMarkedLayout A B O S.card T.card) := ⟨e⟩
  unfold jointMarkedCoefficientTable
  rw [dif_pos he]
  let q := Classical.choice he
  change _ = jointOrderedCoefficient v F q.left q.right q.outside
  refine Eq.trans ?_ (joint_ordered_coefficient_exchange v F hF e.left q.left e.right q.right e.outside q.outside
    e.left.injective q.left.injective e.right.injective q.right.injective e.outside.injective q.outside.injective)
  · unfold jointOrderedCoefficient
    change ((∑ p : JointRowPositions A B O ≃ Λ, F p *
        (((∏ i ∈ S, (fun p : JointRowPositions A B O ≃ Λ => v (p (.inl (a i)))-v (p (.inr (.inr (o₁ i)))))) *
          (∏ i ∈ T, (fun p : JointRowPositions A B O ≃ Λ => v (p (.inr (.inl (b i))))-v (p (.inr (.inr (o₂ i))))))) p)) /
        (Fintype.card (JointRowPositions A B O ≃ Λ):ℝ)) = _
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    let f (i : ℕ) := v (p (.inl (a i)))-v (p (.inr (.inr (o₁ i))))
    let g (i : ℕ) := v (p (.inr (.inl (b i))))-v (p (.inr (.inr (o₂ i))))
    have hf : (∏ i : Fin S.card, f (e₁ i)) = ∏ i ∈ S, f i :=
      (Equiv.prod_comp e₁ (fun i : S => f i)).trans (Finset.prod_coe_sort _ f)
    have hg : (∏ i : Fin T.card, g (e₂ i)) = ∏ i ∈ T, g i :=
      (Equiv.prod_comp e₂ (fun i : T => g i)).trans (Finset.prod_coe_sort _ g)
    simp only [Pi.mul_apply,Finset.prod_apply,mul_assoc]
    change F p*((∏ i ∈ S, f i)*(∏ i ∈ T, g i)) =
      F p*((∏ i : Fin S.card, f (e₁ i))*(∏ i : Fin T.card, g (e₂ i)))
    rw [hf,hg]

end
end WindowMerge
