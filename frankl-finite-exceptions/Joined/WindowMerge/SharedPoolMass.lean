module

public import Joined.WindowMerge.ReservoirPoolComparison

@[expose] public section

open scoped BigOperators

set_option synthInstance.maxSize 256

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

noncomputable section

private theorem ordered_swap_cancel {P Λ : Type*} [Fintype P] [Fintype Λ] [DecidableEq P] [DecidableEq Λ]
    (e : Equiv.Perm P) (F G : (P ≃ Λ) → ℝ)
    (hF : ∀ p, F (e.trans p) = F p) (hG : ∀ p, G (e.trans p) = -G p) :
    (𝔼 p : P ≃ Λ, F p * G p) = 0 := by
  have h : (𝔼 p : P ≃ Λ, F p * G p) = 𝔼 p : P ≃ Λ, -(F p * G p) := by
    apply Fintype.expect_equiv (Equiv.equivCongr e (Equiv.refl Λ))
    intro p
    have he : e.trans (e.symm.trans p) = p := by ext x; simp
    have hf := hF (e.symm.trans p)
    have hg := hG (e.symm.trans p)
    rw [he] at hf hg
    change _ = -(F (e.symm.trans p) * G (e.symm.trans p))
    rw [← hf, ← mul_neg, ← hg]
  rw [Finset.expect_neg_distrib] at h
  linarith only [h]

/-- The shared-triple density has total mass one for a fixed number of
marked triples. Disjoint earlier triples are unaffected by swapping
either child position with the outside position of the final triple. -/
theorem shared_order_density_mass {A B O Λ : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    [Nonempty (JointRowPositions A B O ≃ Λ)]
    (v : Λ → ℝ) (c d : ℝ) (N : ℕ) (a : ℕ → A) (b : ℕ → B) (o : ℕ → O)
    (ha : Set.InjOn a (Finset.range N : Set ℕ))
    (hb : Set.InjOn b (Finset.range N : Set ℕ))
    (ho : Set.InjOn o (Finset.range N : Set ℕ)) :
    let P := JointRowPositions A B O
    (𝔼 p : P ≃ Λ, ∏ j ∈ Finset.range N,
      (1+c*(v (p.toFun (.inl (a j)))-v (p.toFun (.inr (.inr (o j)))))+
        d*(v (p.toFun (.inr (.inl (b j))))-v (p.toFun (.inr (.inr (o j))))))) = 1 := by
  intro P
  let Apos (j : ℕ) : P := .inl (a j)
  let Bpos (j : ℕ) : P := .inr (.inl (b j))
  let Opos (j : ℕ) : P := .inr (.inr (o j))
  let L (j : ℕ) (p : P ≃ Λ) := v (p (Apos j))-v (p (Opos j))
  let R (j : ℕ) (p : P ≃ Λ) := v (p (Bpos j))-v (p (Opos j))
  let W (n : ℕ) (p : P ≃ Λ) := ∏ j ∈ Finset.range n, (1+c*L j p+d*R j p)
  change (𝔼 p, W N p) = 1
  induction N with
  | zero => simp [W]
  | succ N ih =>
    let e₁ : Equiv.Perm P := Equiv.swap (Apos N) (Opos N)
    let e₂ : Equiv.Perm P := Equiv.swap (Bpos N) (Opos N)
    have hsub := Finset.range_subset_range.mpr (Nat.le_succ N)
    have hN : N ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hdist (j : ℕ) (hj : j ∈ Finset.range N) :
        Apos j ≠ Apos N ∧ Bpos j ≠ Bpos N ∧ Opos j ≠ Opos N := by
      have hjn : j ≠ N := (Finset.mem_range.mp hj).ne
      exact ⟨fun h => hjn (ha (hsub hj) hN (Sum.inl_injective h)),
        fun h => hjn (hb (hsub hj) hN (Sum.inl_injective (Sum.inr_injective h))),
        fun h => hjn (ho (hsub hj) hN (Sum.inr_injective (Sum.inr_injective h)))⟩
    have hWleft (p : P ≃ Λ) : W N (e₁.trans p) = W N p := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨hA, _, hO⟩ := hdist j hj
      have h₁ : e₁ (Apos j) = Apos j := Equiv.swap_apply_of_ne_of_ne hA Sum.inl_ne_inr
      have h₂ : e₁ (Bpos j) = Bpos j :=
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => Sum.inl_ne_inr (Sum.inr_injective h))
      have h₃ : e₁ (Opos j) = Opos j := Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hO
      simp only [L, R, Equiv.trans_apply, h₁, h₂, h₃]
    have hWright (p : P ≃ Λ) : W N (e₂.trans p) = W N p := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨_, hB, hO⟩ := hdist j hj
      have h₁ : e₂ (Apos j) = Apos j := Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
      have h₂ : e₂ (Bpos j) = Bpos j :=
        Equiv.swap_apply_of_ne_of_ne hB (fun h => Sum.inl_ne_inr (Sum.inr_injective h))
      have h₃ : e₂ (Opos j) = Opos j :=
        Equiv.swap_apply_of_ne_of_ne (fun h => Sum.inr_ne_inl (Sum.inr_injective h)) hO
      simp only [L, R, Equiv.trans_apply, h₁, h₂, h₃]
    have hleft : (𝔼 p : P ≃ Λ, W N p*L N p) = 0 :=
      ordered_swap_cancel e₁ (W N) (L N) hWleft fun p => by simp [L, e₁, neg_sub]
    have hright : (𝔼 p : P ≃ Λ, W N p*R N p) = 0 :=
      ordered_swap_cancel e₂ (W N) (R N) hWright fun p => by simp [R, e₂, neg_sub]
    have he (p : P ≃ Λ) :
        W (N+1) p = W N p + c*(W N p*L N p) + d*(W N p*R N p) := by
      unfold W
      rw [Finset.prod_range_succ]
      ring
    simp_rw [he, Finset.expect_add_distrib, ← Finset.mul_expect, hleft, hright, mul_zero, add_zero]
    exact ih (ha.mono hsub) (hb.mono hsub) (ho.mono hsub)

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

/-- A shared reset-count experiment integrates every bounded joint test
to a probability. This uses normalization at every fixed count. -/
theorem shared_reservoir_pool_test_range
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (v : Λ → ℝ) (l t u : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hc : |t| + |u| ≤ l)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hF : ∀ T, F T ∈ Set.Icc (0:ℝ) 1) (hG : ∀ T, G T ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i j, |v i-v j| ≤ 1) :
    sharedReservoirPoolTest v l t u F G a b o ∈ Set.Icc (0:ℝ) 1 := by
  let P := ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z
  let W (n : Fin (⌊l+l⌋₊+1)) (e : P ≃ Λ) :=
     ∏ j ∈ Finset.range n.val,
        (1+(t/l)*(v (e (.inl (a j)))-v (e (.inr (.inr (o j)))))+
          (u/l)*(v (e (.inr (.inl (b j))))-v (e (.inr (.inr (o j))))))
  have : Nonempty (P ≃ Λ) :=
    ⟨reservoirMergeReindex.trans (Classical.choice (inferInstance :
      Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)))⟩
  have hW₀ (n : Fin (⌊l+l⌋₊+1)) (e : P ≃ Λ) : 0 ≤ W n e := by
    apply Finset.prod_nonneg
    intro j _
    have h₁ := mul_le_mul_of_nonneg_left (hv (e (.inl (a j))) (e (.inr (.inr (o j))))) (abs_nonneg (t/l))
    have h₂ := mul_le_mul_of_nonneg_left (hv (e (.inr (.inl (b j)))) (e (.inr (.inr (o j))))) (abs_nonneg (u/l))
    rw [← abs_mul, mul_one] at h₁ h₂
    have hr : |t/l| + |u/l| ≤ 1 := by
      rw [abs_div, abs_div, abs_of_pos hl, ← add_div, div_le_one hl]
      exact hc
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1, hr]
  have hW₁ (n : Fin (⌊l+l⌋₊+1)) : (𝔼 e : P ≃ Λ, W n e) = 1 := by
    have hn := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
    exact shared_order_density_mass v (t/l) (u/l) n.val a b o (ha.mono hn) (hb.mono hn) (ho.mono hn)
  have htest (e : P ≃ Λ) : reservoirMergeTest F G e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hF _).1 (hG _).1, (mul_le_of_le_one_left (hG _).1 (hF _).2).trans (hG _).2⟩
  have heq : sharedReservoirPoolTest v l t u F G a b o =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
        (𝔼 e : P ≃ Λ, reservoirMergeTest F G e * W n e) := by
    simp only [sharedReservoirPoolTest, jointOrderedAverage, Fintype.expect_eq_sum_div_card,
      Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, W]
    rfl
  rw [heq]
  constructor
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (reset_count_mass_nonneg l hl.le n)
      (Finset.expect_nonneg fun e _ => mul_nonneg (htest e).1 (hW₀ n e))
  · calc
      _ ≤ ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n * (𝔼 e : P ≃ Λ, W n e) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
          (Finset.expect_le_expect fun e _ => mul_le_of_le_one_left (hW₀ n e) (htest e).2)
          (reset_count_mass_nonneg l hl.le n)
      _ = 1 := by simp only [hW₁, mul_one, reset_count_mass_sum]

end
end WindowMerge
