module

public import Joined.Tree.PrivateCompletionTransfer

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- One of the two ordered central halves of a product-slice trial. -/
def privateTrialCentral (m k : ℕ) (right : Bool) : Row m :=
  orderInterval (Function.Embedding.refl (Fin m)) (if right then k else 0) k

/-- Positions read by a private trial at one rank, including the
deterministically chosen locations subsequently reshuffled. -/
def privateTrialRead (m k M count : ℕ) (right : Bool) : Row m :=
  if right then privateSuffixPositionBlock m (2*k) (2*k+M) k count
  else privatePositionBlock m 0 (2*k) k count

/-- Every read stays in its central half except for at most the
maximum offset in the fresh part. -/
theorem private_trial_read_geometry {m k M u : ℕ} (b : Bool)
    (hK : M ≤ k) (hroom : 2*k+4*M ≤ m) (hu : k-M ≤ u ∧ u ≤ k+M) :
    (privateTrialRead m k M u b).card = u ∧
      (privateTrialRead m k M u b \ privateTrialCentral m k b).card+
        (privateTrialCentral m k b \ privateTrialRead m k M u b).card ≤ M := by
  let E := Function.Embedding.refl (Fin m)
  have hm : u-k ≤ M := by omega
  have hn : k ≤ m := by omega
  have hm₁ : 2*k+(u-k) ≤ m := by omega
  have hm₂ : 2*k+M+(u-k) ≤ m := by omega
  have hread (s t j : ℕ) (hs : s+min k u ≤ t) (ht : t+(u-k) ≤ m)
      (hsj : j ≤ s ∧ s+min k u ≤ j+k) :
      (privatePositionBlock m s t k u \ orderInterval E j k).card ≤ u-k := by
    have hsub : orderInterval E s (min k u) ⊆ orderInterval E j k := by
      intro x hx
      simp only [orderInterval,mem_map,mem_filter,mem_univ,true_and] at hx ⊢
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨a,⟨by omega,by omega⟩,rfl⟩
    refine (card_le_card (show privatePositionBlock m s t k u \ orderInterval E j k ⊆
      orderInterval E t (u-k) from ?_)).trans (orderInterval_card E ht).le
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hx₁).elim (fun hl => (hx₂ (hsub hl)).elim) id
  have hfinish (X C : Row m) (hx : X.card = u) (hc : C.card = k)
      (hXC : (X \ C).card ≤ u-k) : X.card = u ∧ (X \ C).card+(C \ X).card ≤ M := by
    have h₁ := card_sdiff_add_card_inter X C
    have h₂ := card_sdiff_add_card_inter C X
    rw [inter_comm C X,hc] at h₂
    rw [hx] at h₁
    exact ⟨hx,by omega⟩
  cases b
  · simp only [privateTrialRead,privateTrialCentral,Bool.false_eq_true,ite_false]
    exact hfinish _ _ (mem_powersetCard.mp (private_block_read_distance (m := m) 0 (2*k) k u 0
      (by omega) hm₁ (by omega) (by omega)).1).2
      (orderInterval_card E (by omega)) (hread 0 (2*k) 0 (by omega) hm₁ (by omega))
  · simp only [privateTrialRead,privateTrialCentral,ite_true,privateSuffixPositionBlock]
    have hs : 2*k-min k u+min k u = 2*k := by omega
    exact hfinish _ _ (mem_powersetCard.mp (private_suffix_read_distance (m := m) (2*k) (2*k+M) k u (2*k)
      (by omega) (by omega) (by omega) hm₂ (by omega) (by omega)).1).2
      (orderInterval_card E (by omega)) (hread (2*k-min k u) (2*k+M) k (by omega) hm₂ (by omega))

/-- Uniform completions fixing the unordered central sets of the two
parts of one row. The choices on the parts are independent. -/
def privateTrialFixers (m N k l : ℕ) (b : Bool) : Finset (OrderPair m N) :=
  ((univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • privateTrialCentral m k b = privateTrialCentral m k b)) ×ˢ
  ((univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • privateTrialCentral N l b = privateTrialCentral N l b))

theorem private_trial_fixers_nonempty (m N k l : ℕ) (b : Bool) :
    (privateTrialFixers m N k l b).Nonempty := by
  exact ⟨(1,1),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩,
    mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩⟩

/-- The private cutoff of either row uses its own completed order. -/
noncomputable def privateTrialCutoff {m N n : ℕ} (A : CompletedOrderData m N n)
    (b : Bool) (p : OrderPair m N) : ℤ :=
  lastPassing (-(A.M : ℤ)) A.L (fun z =>
    clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
      (((p.1 • privateTrialRead m A.K A.M ((A.K : ℤ)+z).toNat b).map A.inside) ∪
       ((p.2 • privateTrialRead N A.g A.M ((A.g : ℤ)-z).toNat b).map A.outside)))

theorem reserved_sum_eq_private_trial_cutoffs {m N n : ℕ} (A : CompletedOrderData m N n)
    (p : OrderPair m N) :
    reservedCutoffSum A p = privateTrialCutoff A false p+privateTrialCutoff A true p := by
  rfl

set_option maxHeartbeats 500000 in
theorem actual_private_completion_cost {m N n : ℕ} (A : CompletedOrderData m N n)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hF : Shifted A.family)
    (hclip : A.L ≤ A.M) (hK : A.M < A.K) (hg : A.M < A.g) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N)
    (c d : ℝ) (hc : 0 < c) (hd' : 0 < d)
    (hδ : c*m ≤ (m : ℝ)-(A.K+A.M : ℕ)) (hε : d*N ≤ (N : ℝ)-(A.g+A.M : ℕ))
    (b : Bool) (ρ : OrderPair m N) (hρ : ρ ∈ privateTrialFixers m N A.K A.g b) :
    (𝔼 p : OrderPair m N, cutoffMismatch (privateTrialCutoff A b p) (privateTrialCutoff A b (p*ρ))) ≤
      2*(A.M : ℝ)^2*(2*Real.sqrt 2/(c*Real.sqrt (A.K-A.M : ℕ))+2*Real.sqrt 2/(d*Real.sqrt (A.g-A.M : ℕ))) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hρ
  let δ (X : Row m) (Y : Row N) :=
    clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
      (X.map A.inside ∪ Y.map A.outside)
  let X (z : ℤ) := privateTrialRead m A.K A.M ((A.K : ℤ)+z).toNat b
  let Y (z : ℤ) := privateTrialRead N A.g A.M ((A.g : ℤ)-z).toNat b
  have hs := actual_clipped_test_shift_in_parts (K := A.K) (g := A.g) (M := A.M) (L := A.L)
    A.inside A.outside (univ.map A.inside) (univ.map A.outside) hσ hτ subset_rfl subset_rfl hd hsep A.family hF
  exact private_reshuffle_cutoff_bound A.K A.g A.M A.L X Y
    (privateTrialCentral m A.K b) (privateTrialCentral N A.g b) ρ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    hclip hK hg hm hN (by omega) (by omega) c d hc hd' hδ hε
    (fun z hz => private_trial_read_geometry b hK.le hroomI (by have := mem_Ioc.mp hz; omega))
    (fun z hz => private_trial_read_geometry b hg.le hroomO (by have := mem_Ioc.mp hz; omega)) δ hs.1 hs.2

end WindowTree
