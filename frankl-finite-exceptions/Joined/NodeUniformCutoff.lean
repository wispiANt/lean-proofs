module

public import Joined.NodeTrialMoment
public import Joined.TrialReadCutoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_uniform_cutoff {m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map φ ⊆ I) (hout : Disjoint (univ.map ψ) I)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hc : NodeScore I c) (hD : Shifted D) (A : Row m) (B : Row N)
    (ha : A.card = K) (hb : B.card = g) (hk : M ≤ K) (hg : L ≤ g)
    (hK : K+L ≤ m) (hG : g+M ≤ N) :
    let E := modifiedRows I c K h₀ δ ε P D
    let R := trialRead A B true m N
    let p i := 𝔼 Z ∈ productSlice m N ((K:ℤ)+i).toNat ((g:ℤ)-i).toNat,
      nodeDeviation E i (embedParts φ ψ Z)
    ∃ T : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) → ℤ,
      (∀ x, T x ∈ Icc (-(M:ℤ)) L ∧ ∀ i ∈ Ioc (-(M:ℤ)) L,
        i ≤ T x ↔ embedParts φ ψ (R x i) ∈ E) ∧
      ∀ k : ℕ, 0 < k → (𝔼 x, ((T x).natAbs:ℝ)^k) =
        ∑ i ∈ Ioc (-(M:ℤ)) L, p i * nodeStep k i := by
  classical
  intro E R p
  have hf := node_trial_test φ ψ I ∅ hin (by simpa) (by simp) c K L M h₀ δ ε P D hc hD A B
  have hfit : TrialReadFits A B (-(M:ℤ)) L m N := by
    simp only [TrialReadFits,ha,hb,Fintype.card_fin];omega
  choose T ht he using trial_read_cutoff A B true (-(M:ℤ)) L m N (by omega) hfit _ hf
  have h (x) (i) (hi : i ∈ Ioc (-(M:ℤ)) L) : i ≤ T x ↔ embedParts φ ψ (R x i) ∈ E := by
    simpa only [nodeTrial,decide_eq_true_eq,(mem_Ioc.mp hi).1.ne',false_or,union_empty,
      embedParts,R,E] using (he x i (Ioc_subset_Icc_self hi)).symm
  refine ⟨T,fun x => ⟨ht x,h x⟩,?_⟩
  intro k hk'
  have hm := trial_read_law A B true _ _ _ _ (by omega) (by omega) hfit _ T ht
    (fun i => (i.natAbs:ℝ)^k) he
  rw [hm,trialCutoffAverage]
  simp only [Int.natAbs_zero,Nat.cast_zero,zero_pow hk'.ne',zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ioc.mp hi).1.ne'
  have hh (X : Row m) (Y : Row N) :
      ((if nodeTrial φ ψ ∅ M E i X Y then (1:ℝ) else 0) - baseline i) =
        (if i ≤ 0 then (-1:ℝ) else 1)*nodeDeviation E i (X.map φ ∪ Y.map ψ) := by
    simp only [nodeTrial,decide_eq_true_eq,hi',false_or,union_empty,nodeDeviation,baseline]
    split_ifs <;> norm_num
  have eq : p i = trialAtRank A B i (fun X Y => nodeDeviation E i (X.map φ ∪ Y.map ψ)) := by
    simp only [p,productSlice,expect_product,trialAtRank,ha,hb]
    rfl
  rw [eq]
  change trialAtRank A B i (fun X Y => (if nodeTrial φ ψ ∅ M E i X Y then (1:ℝ) else 0) - baseline i) * _ = _
  simp only [trialAtRank,hh,LastTools.smean_mul_left,nodeStep]
  split
  · rw [abs_of_nonpos (sub_nonpos.mpr (by gcongr;omega))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr;omega))]
    ring

end Window.Pairs
