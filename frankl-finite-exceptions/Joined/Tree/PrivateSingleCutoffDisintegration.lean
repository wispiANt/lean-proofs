module

public import Joined.Tree.ActualPrivateRejectionEnergy

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The ordinary single-row cutoff is the mixture of its exact
private conditional laws over its true unordered central row. -/
theorem actual_private_single_cutoff_disintegration {m N n : ℕ} (A : CompletedOrderData m N n)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) (F : ℤ → ℝ) :
    (𝔼 p : OrderPair m N, F (A.clippedCutoff 1 p)) =
      𝔼 U ∈ slice m A.K, 𝔼 V ∈ slice N A.g,
        𝔼 p ∈ privateTrialOrders A.K A.g false U V, F (A.clippedCutoff 1 p) := by
  let I := privateTrialCentral m A.K false
  let O := privateTrialCentral N A.g false
  let R := privateTrialFixers m N A.K A.g false
  have hi : I ∈ slice m A.K := mem_powersetCard.mpr ⟨subset_univ _,private_trial_central_card m A.K false hI⟩
  have ho : O ∈ slice N A.g := mem_powersetCard.mpr ⟨subset_univ _,private_trial_central_card N A.g false hO⟩
  have h := private_two_part_frame_pair_disintegration I O hi ho
    (fun p _ => F (A.clippedCutoff 1 p))
  change (𝔼 p : OrderPair m N, 𝔼 _ ∈ R, F (A.clippedCutoff 1 p)) =
      𝔼 U ∈ slice m A.K, 𝔼 V ∈ slice N A.g,
        𝔼 p ∈ privateTrialOrders A.K A.g false U V,
          𝔼 _ ∈ privateTrialOrders A.K A.g false U V, F (A.clippedCutoff 1 p) at h
  rw [expect_congr rfl (fun p _ => expect_const (private_trial_fixers_nonempty m N A.K A.g false) (F (A.clippedCutoff 1 p)))] at h
  exact h.trans (expect_congr rfl fun U hU => expect_congr rfl fun V hV => expect_congr rfl fun p _ =>
    expect_const (private_trial_order_nonempty A.K A.g false U V hU hV hI hO) _)

/-- The conditional rejection probability has the original precise
rank density as its mean. -/
theorem actual_private_rejection_mean {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q j : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g) (hI : 2*v.K+4*M ≤ v.m) (hO : 2*v.g+4*M ≤ v.N)
    (hclip : L ≤ M) (hj : j < M) :
    let A := clippedOrderData v hm D L M J q
    (𝔼 U ∈ slice v.m v.K, 𝔼 V ∈ slice v.N v.g, actualPrivateRejection A j U V) = v.reject D j := by
  intro A
  have h := actual_private_single_cutoff_disintegration A (by change 2*v.K ≤ v.m; omega)
    (by change 2*v.g ≤ v.N; omega) (fun z => if z < -(j : ℤ) then (1 : ℝ) else 0)
  change (𝔼 p : OrderPair v.m v.N, if A.clippedCutoff 1 p < -(j : ℤ) then (1 : ℝ) else 0) = _ at h
  change _ = (𝔼 U ∈ slice v.m v.K, 𝔼 V ∈ slice v.N v.g, actualPrivateRejection A j U V) at h
  rw [← h]
  let P (p : OrderPair v.m v.N) := A.pool 1 p (-(j : ℤ)) ∈ D
  have he (p : OrderPair v.m v.N) :
      A.clippedCutoff 1 p < -(j : ℤ) ↔ ¬ P p :=
    lt_iff_not_ge.trans (not_congr (actual_single_cutoff_survival v hm hK D hD hshift M L J q hM hg
      (by omega) (by omega) p (-(j : ℤ)) (mem_Ioc.mpr ⟨by omega,by omega⟩)))
  have hbin (p : OrderPair v.m v.N) : (if ¬P p then (1 : ℝ) else 0) = 1-(if P p then 1 else 0) := by
    by_cases hP : P p <;> norm_num [hP]
  have hAc : (𝔼 p : OrderPair v.m v.N, if P p then (1 : ℝ) else 0) = v.p D (-(j : ℤ)) := by
    simpa only [P,A,clippedOrderData,CompletedOrderData.pool,CompletedOrderData.inside,CompletedOrderData.outside,
      CompletedOrderData.K,CompletedOrderData.g,one_mul] using
      uniform_order_rank_acceptance v hm hK D (-(j : ℤ)) (by omega) (by omega) (by omega) (by omega)
  calc
    _ = 𝔼 p : OrderPair v.m v.N, (1-(if P p then (1 : ℝ) else 0)) :=
      expect_congr rfl fun p _ => (if_congr (he p) rfl rfl).trans (hbin p)
    _ = _ := by
      rw [expect_sub_distrib,Fintype.expect_const,hAc]
      have hN := (rank_nonempty_of_bounds hm hK (show 0 ≤ (v.K : ℤ)-(j : ℤ) by omega)
        (show (v.K : ℤ)-(j : ℤ) ≤ v.m by omega) (show 0 ≤ (v.g : ℤ)-(-(j : ℤ)) by omega)
        (show (v.g : ℤ)-(-(j : ℤ)) ≤ v.N by omega)).card_pos
      have hc := card_sdiff_add_card_eq_card (s := v.rank (-(j : ℤ)) ∩ D) (t := v.rank (-(j : ℤ))) inter_subset_left
      rw [show v.rank (-(j : ℤ)) \ (v.rank (-(j : ℤ)) ∩ D) = v.rank (-(j : ℤ)) \ D by ext X; simp] at hc
      have hc' : (((v.rank (-(j : ℤ)) \ D).card : ℕ) : ℝ) +
        (v.rank (-(j : ℤ)) ∩ D).card = (v.rank (-(j : ℤ))).card := by exact_mod_cast hc
      unfold Split.p Split.reject
      have hn : ((v.rank (-(j : ℤ))).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp
      linarith only [hc']


/-- The positive tail of the actual clipped cutoff is bounded by
the original acceptance probability one step above the threshold. -/
theorem actual_clipped_cutoff_positive_tail {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q j : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g)
    (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N) :
    let A := clippedOrderData v hm D L M J q
    (𝔼 p : OrderPair v.m v.N, if (j : ℤ) < A.clippedCutoff 1 p then (1 : ℝ) else 0) ≤ v.p D ((j+1 : ℕ) : ℤ) := by
  intro A
  by_cases hj : j+1 ≤ L
  · let z := ((j+1 : ℕ) : ℤ)
    let F (p : OrderPair v.m v.N) := if A.pool 1 p z ∈ D then (1 : ℝ) else 0
    have he (p : OrderPair v.m v.N) :
        (if (j : ℤ) < A.clippedCutoff 1 p then (1 : ℝ) else 0) = F p := by
      apply if_congr _ rfl rfl
      have hh := actual_single_cutoff_survival v hm hK D hD hshift M L J q hM hg hI hO p z
        (mem_Ioc.mpr ⟨by dsimp only [z]; omega,by dsimp only [z]; omega⟩)
      exact (show (j : ℤ) < A.clippedCutoff 1 p ↔ z ≤ A.clippedCutoff 1 p by dsimp only [z]; omega).trans hh
    rw [expect_congr rfl fun p _ => he p]
    have haa : (𝔼 p : OrderPair v.m v.N, F p) = v.p D z := by
      simpa only [F,A,clippedOrderData,CompletedOrderData.pool,CompletedOrderData.inside,CompletedOrderData.outside,
        CompletedOrderData.K,CompletedOrderData.g,one_mul] using
        (uniform_order_rank_acceptance v hm hK D z (by dsimp only [z]; omega) (by dsimp only [z]; omega)
          (by dsimp only [z]; omega) (by dsimp only [z]; omega))
    exact haa.le
  · have he (p : OrderPair v.m v.N) : ¬ (j : ℤ) < A.clippedCutoff 1 p := by
      have hlo : A.lo 1 ≤ A.hi 1 := by
        change -(1 : ℤ)*(M : ℤ) ≤ (1 : ℤ)*(L : ℤ)
        omega
      have hu := (lastPassing_bounds hlo (fun z => clippedPartition A.family (univ.map A.inside)
        1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (A.pool 1 p z))).2
      change A.clippedCutoff 1 p ≤ A.hi 1 at hu
      have hhi : A.hi 1 = (L : ℤ) := by simp [CompletedOrderData.hi,A,clippedOrderData]
      rw [hhi] at hu
      omega
    simp only [he,ite_false,Fintype.expect_const]
    unfold Split.p
    positivity

end WindowTree
