module

public import Joined.Tree.PoolNegativeAssociation
public import Joined.Tree.PrivateSingleCutoffDisintegration

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- A label swap which straddles the central set can only shift a
nested test row to the right or leave it unchanged. -/
theorem swap_nested_row_shift {n : ℕ} (C R : Row n) (x y : Fin n)
    (hxy : x ≠ y) (hx : x ∈ C) (hy : y ∉ C) (hR : R ⊆ C ∨ C ⊆ R) :
    (Equiv.swap x y) • R = R ∨ ∃ hx' : x ∈ R, ∃ hy' : y ∉ R,
      (Equiv.swap x y) • R = rightShift R x y := by
  have hmem (a : Fin n) : a ∈ (Equiv.swap x y) • R ↔ Equiv.swap x y a ∈ R := by
    rw [← Finset.inv_smul_mem_iff]
    rfl
  have havoid : y ∈ R → x ∈ R := by
    intro h
    rcases hR with hR | hR
    · exact (hy (hR h)).elim
    · exact hR hx
  by_cases h : x ∈ R ∧ y ∉ R
  · right
    refine ⟨h.1,h.2,?_⟩
    ext a
    rw [hmem]
    by_cases ha : a = x
    · subst a
      simp only [Equiv.swap_apply_left, h.2,rightShift,mem_insert,mem_erase,hxy,false_or,ne_eq,not_true_eq_false,false_and]
    by_cases hb : a = y
    · subst a
      simp [rightShift,h.1]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    simp [rightShift,hb,ha]
  · left
    have he : x ∈ R ↔ y ∈ R := ⟨fun hx' => by by_contra! hy'; exact h ⟨hx',hy'⟩,havoid⟩
    ext a
    rw [hmem]
    by_cases ha : a = x
    · subst a
      rw [Equiv.swap_apply_left,he]
    by_cases hb : a = y
    · subst a
      rw [Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Relabel the conditional cutoffs by a right shift of the
inside or outside central row. The same relabeling works at
every position in its nested chain. -/
theorem private_central_cutoff_right_shift {m N n : ℕ} (A : CompletedOrderData m N n)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) (U : Row m) (V : Row N)
    (p : OrderPair m N) (hp : p ∈ privateTrialOrders A.K A.g false U V) :
    (∀ x ∈ U, ∀ y ∉ U, x < y →
      A.clippedCutoff 1 p ≤ A.clippedCutoff 1 ((Equiv.swap x y*p.1,p.2) : OrderPair m N)) ∧
    (∀ x ∈ V, ∀ y ∉ V, x < y →
      A.clippedCutoff 1 p ≤ A.clippedCutoff 1 ((p.1,Equiv.swap x y*p.2) : OrderPair m N)) := by
  let test (X : Row m) (Y : Row N) := clippedPartition A.family (univ.map A.inside)
    1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (X.map A.inside ∪ Y.map A.outside)
  have hshift := actual_clipped_test_shift_in_parts (K := A.K) (g := A.g) (M := A.M) (L := A.L)
    A.inside A.outside (univ.map A.inside) (univ.map A.outside) hσ hτ subset_rfl subset_rfl hd hsep A.family hF
  let X (p : OrderPair m N) (z : ℤ) := p.1 • orderInterval (Function.Embedding.refl (Fin m)) 0 ((A.K : ℤ)+z).toNat
  let Y (p : OrderPair m N) (z : ℤ) := p.2 • orderInterval (Function.Embedding.refl (Fin N)) 0 ((A.g : ℤ)-z).toNat
  have hpre {a b : ℕ} (p : Equiv.Perm (Fin a)) (σ : Fin a ↪ Fin b) (k : ℕ) :
      orderPrefix (p.toEmbedding.trans σ) k =
        (p • orderInterval (Function.Embedding.refl (Fin a)) 0 k).map σ := by
    rw [← interval_using_permutation]
    simp only [orderInterval,orderPrefix,map_map,zero_le,true_and,zero_add]
  have he (p : OrderPair m N) :
      A.clippedCutoff 1 p = lastPassing (-(A.M : ℤ)) A.L (fun z => test (X p z) (Y p z)) := by
    simp only [CompletedOrderData.clippedCutoff,CompletedOrderData.lo,CompletedOrderData.hi,
      CompletedOrderData.pool,chainPool,Nat.cast_one,neg_one_mul,one_mul,hpre,test,X,Y]
  have hmono (P Q : ℤ → Prop) (h : ∀ z, P z → Q z) :
      lastPassing (-(A.M : ℤ)) A.L P ≤ lastPassing (-(A.M : ℤ)) A.L Q := by
    classical
    unfold lastPassing
    apply le_max'
    have hp := max'_mem (insert (-(A.M : ℤ)) ((Ioc (-(A.M : ℤ)) (A.L : ℤ)).filter P)) ⟨_,mem_insert_self _ _⟩
    rcases mem_insert.mp hp with ht | ht
    · exact mem_insert.mpr (Or.inl ht)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp ht).1,h _ (mem_filter.mp ht).2⟩))
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have hU : p.1 • privateTrialCentral m A.K false = U := (mem_filter.mp h₁).2
  have hV : p.2 • privateTrialCentral N A.g false = V := (mem_filter.mp h₂).2
  have hnest {u : ℕ} (π : Equiv.Perm (Fin u)) (k l : ℕ) (h : k ≤ l) :
      π • orderInterval (Function.Embedding.refl (Fin u)) 0 k ⊆
        π • orderInterval (Function.Embedding.refl (Fin u)) 0 l := by
    rw [← image_smul,← image_smul]
    apply image_subset_image
    intro x hx
    simp only [orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add] at hx ⊢
    omega
  constructor
  · intro x hx y hy hxy
    rw [he,he]
    apply hmono
    intro z ht
    have hsub : X p z ⊆ U ∨ U ⊆ X p z := by
      rw [← hU]
      exact (le_total (((A.K : ℤ)+z).toNat) A.K).imp (hnest p.1 _ _) (hnest p.1 _ _)
    change test ((Equiv.swap x y*p.1) • _) (Y p z)
    rw [mul_smul]
    change test ((Equiv.swap x y) • X p z) (Y p z)
    rcases swap_nested_row_shift U (X p z) x y hxy.ne hx hy hsub with hh | ⟨hx',hy',hh⟩
    · rwa [hh]
    · rw [hh]
      exact hshift.1 _ _ x hx' y hy' hxy ht
  · intro x hx y hy hxy
    rw [he,he]
    apply hmono
    intro z ht
    have hsub : Y p z ⊆ V ∨ V ⊆ Y p z := by
      rw [← hV]
      exact (le_total (((A.g : ℤ)-z).toNat) A.g).imp (hnest p.2 _ _) (hnest p.2 _ _)
    change test (X p z) ((Equiv.swap x y*p.2) • _)
    rw [mul_smul]
    change test (X p z) ((Equiv.swap x y) • Y p z)
    rcases swap_nested_row_shift V (Y p z) x y hxy.ne hx hy hsub with hh | ⟨hx',hy',hh⟩
    · rwa [hh]
    · rw [hh]
      exact hshift.2 _ _ x hx' y hy' hxy ht

private theorem rejection_expectation_relabel {α : Type*} [Fintype α] (j : ℕ)
    (S T : Finset α) (e : Equiv.Perm α) (F : α → ℤ)
    (hmap : ∀ p, p ∈ S ↔ e p ∈ T) (hF : ∀ p ∈ S, F p ≤ F (e p)) :
    (𝔼 p ∈ T, if F p < -(j : ℤ) then (1 : ℝ) else 0) ≤
      𝔼 p ∈ S, if F p < -(j : ℤ) then (1 : ℝ) else 0 := by
  have hrel : (𝔼 p ∈ S, if F (e p) < -(j : ℤ) then (1 : ℝ) else 0) =
      𝔼 p ∈ T, if F p < -(j : ℤ) then (1 : ℝ) else 0 := by
    refine expect_nbij e (fun p hp => (hmap p).mp hp) (fun _ _ => rfl)
      (fun _ _ _ _ hh => e.injective hh) (fun p hp => ⟨e.symm p,(hmap _).mpr (by rwa [e.apply_symm_apply]),
        e.apply_symm_apply _⟩)
  rw [← hrel]
  refine expect_le_expect fun p hp => ?_
  by_cases h : F (e p) < -(j : ℤ)
  · simp only [h,(hF p hp).trans_lt h,ite_true,le_refl]
  · simp only [h,ite_false]; split <;> norm_num

set_option maxHeartbeats 1020000 in
/-- Rejection of an independently continued row is decreasing in
the positions of either of its central label sets. -/
theorem private_rejection_part_increasing_neg {m N n : ℕ} (A : CompletedOrderData m N n) (j : ℕ)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) :
    PartIncreasing A.K A.g (fun U : RowPair m N => -actualPrivateRejection A j U.1 U.2) := by
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  have hswap {m : ℕ} (U : Row m) (x y : Fin m) (hx : x ∈ U) (hy : y ∉ U) (hxy : x ≠ y) :
      (Equiv.swap x y) • U = rightShift U x y := by
    rcases swap_nested_row_shift U U x y hxy hx hy (Or.inl Subset.rfl) with h | ⟨_,_,h⟩
    · have he : y ∈ (Equiv.swap x y) • U := by
        rw [← image_smul]
        exact mem_image.mpr ⟨x,hx,Equiv.swap_apply_left _ _⟩
      exact (hy (h ▸ he)).elim
    · exact h
  constructor
  · intro W _ x hx y hy hxy
    let U := W.1
    let V := W.2
    let e : Equiv.Perm (OrderPair m N) := Equiv.prodCongr (Equiv.mulLeft (Equiv.swap x y)) (Equiv.refl _)
    have hh (p : OrderPair m N) : p ∈ privateTrialOrders A.K A.g false U V ↔
        e p ∈ privateTrialOrders A.K A.g false (rightShift U x y) V := by
      simp only [privateTrialOrders,mem_product,mem_filter,mem_univ,true_and]
      change p.1 • privateTrialCentral m A.K false = U ∧ p.2 • privateTrialCentral N A.g false = V ↔
        (Equiv.swap x y*p.1) • privateTrialCentral m A.K false = rightShift U x y ∧
          p.2 • privateTrialCentral N A.g false = V
      rw [← hswap U x y hx hy hxy.ne,mul_smul]
      exact and_congr (smul_left_cancel_iff (Equiv.swap x y)).symm Iff.rfl
    change -actualPrivateRejection A j U V ≤ -actualPrivateRejection A j (rightShift U x y) V
    unfold actualPrivateRejection
    have hstep (p : OrderPair m N) (hp : p ∈ privateTrialOrders A.K A.g false U V) :
        A.clippedCutoff 1 p ≤ A.clippedCutoff 1 (e p) := by
      change A.clippedCutoff 1 p ≤ A.clippedCutoff 1 ((Equiv.swap x y*p.1,p.2) : OrderPair m N)
      exact (private_central_cutoff_right_shift A hσ hτ hd hsep hF U V p hp).1 x hx y hy hxy
    have hh' := rejection_expectation_relabel j (privateTrialOrders A.K A.g false U V) (privateTrialOrders A.K A.g false (rightShift U x y) V)
      e (A.clippedCutoff 1) hh hstep
    exact neg_le_neg hh'
  · intro W _ x hx y hy hxy
    let U := W.1
    let V := W.2
    let e : Equiv.Perm (OrderPair m N) := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (Equiv.swap x y))
    have hh (p : OrderPair m N) : p ∈ privateTrialOrders A.K A.g false U V ↔
        e p ∈ privateTrialOrders A.K A.g false U (rightShift V x y) := by
      simp only [privateTrialOrders,mem_product,mem_filter,mem_univ,true_and]
      change p.1 • privateTrialCentral m A.K false = U ∧ p.2 • privateTrialCentral N A.g false = V ↔
        p.1 • privateTrialCentral m A.K false = U ∧
          (Equiv.swap x y*p.2) • privateTrialCentral N A.g false = rightShift V x y
      rw [← hswap V x y hx hy hxy.ne,mul_smul]
      exact and_congr Iff.rfl (smul_left_cancel_iff (Equiv.swap x y)).symm
    change -actualPrivateRejection A j U V ≤ -actualPrivateRejection A j U (rightShift V x y)
    unfold actualPrivateRejection
    have hstep (p : OrderPair m N) (hp : p ∈ privateTrialOrders A.K A.g false U V) :
        A.clippedCutoff 1 p ≤ A.clippedCutoff 1 (e p) := by
      change A.clippedCutoff 1 p ≤ A.clippedCutoff 1 ((p.1,Equiv.swap x y*p.2) : OrderPair m N)
      exact (private_central_cutoff_right_shift A hσ hτ hd hsep hF U V p hp).2 x hx y hy hxy
    have hh' := rejection_expectation_relabel j (privateTrialOrders A.K A.g false U V) (privateTrialOrders A.K A.g false U (rightShift V x y))
      e (A.clippedCutoff 1) hh hstep
    exact neg_le_neg hh'

/-- Two disjoint central rows with independent private
continuations have negatively correlated rejection tests. -/
theorem private_disjoint_rejection_product {m N n : ℕ} (A : CompletedOrderData m N n) (j : ℕ)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hF : Shifted A.family)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    let f (U : RowPair m N) := actualPrivateRejection A j U.1 U.2
    expectation (disjointRowPairs m N A.K A.g A.K A.g) (fun P => f P.1*f P.2) ≤
      (expectation (productSlice m N A.K A.g) f)^2 := by
  intro f
  have hf := private_rejection_part_increasing_neg A j hσ hτ hd hsep hF
  have h := disjoint_product_correlation_same (by omega : A.K+A.K ≤ m) (by omega : A.g+A.g ≤ N)
    (fun U => -f U) (fun U => -f U) hf hf
  have he : expectation (productSlice m N A.K A.g) (fun U => -f U) =
      -expectation (productSlice m N A.K A.g) f := by
    unfold expectation
    rw [sum_neg_distrib,neg_div]
  simpa only [neg_mul_neg,he,← sq,neg_sq] using h


end WindowTree
