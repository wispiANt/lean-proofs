module

public import Joined.ActualRoundingTraversalFailure
public import Joined.RoundingFieldBudget

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Uniform drift and square envelopes control relative changes along
either traversal. Relabelling only moves the exceptional set by a
bijection of the uniformly sampled orders. -/
theorem rounding_traversal_envelopes {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (W : ℕ) (hK : b.K+W ≤ b.m)
    (hB : ∀ o u, |f.cutoff o u| ≤ (W : ℤ))
    (V : Row a.n → ℝ) (B Γ : ChainOrders b → ℝ) (d q : ℝ)
    (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hBn : Real.sqrt (𝔼 o : ChainOrders b, (B o)^2) ≤ d)
    (hΓn : Real.sqrt (𝔼 o : ChainOrders b, (Γ o)^2) ≤ q)
    (hEnv : ∀ i : ℤ, -(W : ℤ) < i → i ≤ W → ∀ p : ChainOrders b,
      |finiteHistoryAverage (fun _ => 1)
        (fun o => V ((chainOfOrders o).row (i-1))-V ((chainOfOrders o).row i))
        (backwardChainHistory i) p| ≤ B p ∧
      finiteHistoryAverage (fun _ => 1)
        (fun o => (V ((chainOfOrders o).row (i-1))-V ((chainOfOrders o).row i))^2)
        (backwardChainHistory i) p ≤ Γ p)
    (u : Fin f.count) (σ : ChainOrders b) (noisy : Bool) (η : ℝ) (hη : 0 < η) :
    let re (o : ChainOrders b) : ChainOrders b := (o.1.trans σ.1,o.2.trans σ.2)
    let t (o : ChainOrders b) := f.cutoff o u
    let s (o : ChainOrders b) := f.cutoff (re o) u
    let U (o : ChainOrders b) := if noisy then re o else o
    let r (o : ChainOrders b) := f.cutoff (U o) u
    (𝔼 o : ChainOrders b,
      if (η+η^(1/4 : ℝ))*(1+|((s o-t o : ℤ) : ℝ)|) <
        |V ((chainOfOrders (U o)).row (r o))-V ((chainOfOrders (U o)).row (max (t o) (s o)))|
      then (1 : ℝ) else 0) ≤ (d/η)^2+(q/η)^2+4*Real.sqrt η := by
  classical
  intro re t s U r
  let h (i : ℕ) := backwardChainHistory (b := b) ((W : ℤ)-i)
  let A (i : ℕ) (o : ChainOrders b) := V ((chainOfOrders o).row ((W : ℤ)-i))
  let good (i : ℕ) (H : (Fin b.m → Option (Fin b.m)) × (Fin b.N → Option (Fin b.N))) :=
      (∀ o, h i o = H → |finiteHistoryAverage (fun _ => 1)
        (fun p => A (i+1) (U p)-A i (U p)) (h i) o| ≤ η) ∧
      (∀ o, h i o = H → finiteHistoryAverage (fun _ => 1)
        (fun p => (A (i+1) (U p)-A i (U p))^2) (h i) o ≤ η)
  have hGood (o : ChainOrders b) (hB' : B (U o) ≤ η) (hQ' : Γ (U o) ≤ η) :
      ∀ i < 2*W, good i (h i o) := by
    intro i hi
    have hLo : -(W : ℤ) < (W : ℤ)-i := by omega
    have hHi : (W : ℤ)-i ≤ W := by omega
    have hIndex : (W : ℤ)-(↑(i+1) : ℤ) = (W : ℤ)-i-1 := by omega
    have hE := hEnv ((W : ℤ)-i) hLo hHi (U o)
    have hMean (g : ChainOrders b → ℝ) :
        finiteHistoryAverage (fun _ => 1) (fun p => g (U p)) (h i) o =
          finiteHistoryAverage (fun _ => 1) g (h i) (U o) := by
      cases noisy
      · rfl
      · exact backward_history_relabel_average _ o σ g
    have hCong (g : ChainOrders b → ℝ) (p : ChainOrders b) (hp : h i p = h i o) :
        finiteHistoryAverage (fun _ => 1) g (h i) p =
          finiteHistoryAverage (fun _ => 1) g (h i) o := by
      rw [finite_history_unweighted_expect,finite_history_unweighted_expect]
      apply expect_congr
      · ext z
        simp only [mem_filter,hp]
      · intro z _
        rfl
    constructor <;> intro p hp
    · rw [hCong _ _ hp,hMean (fun q => A (i+1) q-A i q)]
      exact (show _ ≤ B (U o) from by simpa only [A,h,hIndex] using hE.1).trans hB'
    · rw [hCong _ _ hp,hMean (fun q => (A (i+1) q-A i q)^2)]
      exact (show _ ≤ Γ (U o) from by simpa only [A,h,hIndex] using hE.2).trans hQ'
  have H := actual_rounding_traversal_failure f hf hm W hK hB u σ noisy V η hη good
    (fun i _ o hg => hg.1 o rfl) (fun i _ o hg => hg.2 o rfl)
  dsimp only at H
  let P (o : ChainOrders b) :=
    (η+η^(1/4 : ℝ))*(1+|((s o-t o : ℤ) : ℝ)|) <
      |V ((chainOfOrders (U o)).row (r o))-V ((chainOfOrders (U o)).row (max (t o) (s o)))|
  have hP (o : ChainOrders b) (hp : P o) :
      let T := backwardCutoffTime W (max (t o) (s o))
      let Q := backwardCutoffTime W (min (t o) (s o))
      (η+η^(1/4 : ℝ))*((Q-T : ℕ) : ℝ) < |A Q (U o)-A T (U o)| := by
    intro T Q
    have ht := abs_le.mp (hB o u)
    have hs := abs_le.mp (hB (re o) u)
    have hT : (W : ℤ)-(T : ℤ) = max (t o) (s o) := by
      unfold T backwardCutoffTime t s
      omega
    have hQ : (W : ℤ)-(Q : ℤ) = min (t o) (s o) := by
      unfold Q backwardCutoffTime t s
      omega
    have hDiff : ((Q-T : ℕ) : ℤ) = |s o-t o| := by
      rcases le_total (s o) (t o) with h₁ | h₁
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
        rw [max_eq_left h₁] at hT
        rw [min_eq_right h₁] at hQ
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
        rw [max_eq_right h₁] at hT
        rw [min_eq_left h₁] at hQ
        omega
    have hDiff' : ((Q-T : ℕ) : ℝ) = |((s o-t o : ℤ) : ℝ)| := by exact_mod_cast hDiff
    have hCoef : 0 ≤ η+η^(1/4 : ℝ) := by positivity
    have hId : r o = max (t o) (s o) ∨ r o = min (t o) (s o) := by
      cases noisy
      · change t o = max (t o) (s o) ∨ t o = min (t o) (s o)
        omega
      · change s o = max (t o) (s o) ∨ s o = min (t o) (s o)
        omega
    change _ < |V ((chainOfOrders (U o)).row ((W : ℤ)-(Q : ℤ)))-
      V ((chainOfOrders (U o)).row ((W : ℤ)-(T : ℤ)))|
    rw [hDiff',hQ,hT]
    unfold P at hp
    rcases hId with he | he
    · rw [he,sub_self,abs_zero] at hp
      exact (not_lt_of_ge (mul_nonneg hCoef (by positivity)) hp).elim
    · rw [he] at hp
      exact (mul_le_mul_of_nonneg_left (by linarith : |((s o-t o : ℤ) : ℝ)| ≤
        1+|((s o-t o : ℤ) : ℝ)|) hCoef).trans_lt hp
  have hBad : (𝔼 o : ChainOrders b, if ∀ i < 2*W, good i (h i o) then (0 : ℝ) else 1) ≤
      (d/η)^2+(q/η)^2 := by
    refine (expect_le_expect (g := fun o => (if η < B (U o) then (1 : ℝ) else 0)+
        (if η < Γ (U o) then 1 else 0)) (fun o _ => ?_)).trans ?_
    · change (if ∀ i < 2*W, good i (h i o) then (0 : ℝ) else 1) ≤
        ((if η < B (U o) then (1 : ℝ) else 0)+(if η < Γ (U o) then 1 else 0))
      by_cases h₁ : η < B (U o) <;> by_cases h₂ : η < Γ (U o)
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
      · rw [if_neg h₁,if_neg h₂,add_zero]
        split_ifs with hg
        · exact le_rfl
        · exact (hg (hGood o (le_of_not_gt h₁) (le_of_not_gt h₂))).elim
    · rw [expect_add_distrib]
      have hE (g : ChainOrders b → ℝ) : (𝔼 o : ChainOrders b, g (U o)) = 𝔼 o, g o := by
        cases noisy
        · rfl
        · let E : Equiv.Perm (ChainOrders b) :=
            { toFun := re
              invFun := fun o => (o.1.trans σ.1.symm,o.2.trans σ.2.symm)
              left_inv := by intro x; apply Prod.ext <;> apply Equiv.ext <;> intro y <;> simp [re]
              right_inv := by intro x; apply Prod.ext <;> apply Equiv.ext <;> intro y <;> simp [re] }
          exact expect_equiv E (fun _ => by simp) (fun _ _ => rfl)
      rw [hE (fun o => if η < B o then (1 : ℝ) else 0), hE (fun o => if η < Γ o then (1 : ℝ) else 0)]
      exact add_le_add
        (finite_envelope_bad_probability B (fun o => η < B o) η d hη hd hBn (fun _ h => h))
        (finite_envelope_bad_probability Γ (fun o => η < Γ o) η q hη hq hΓn (fun _ h => h))
  have hBad' : (𝔼 o : ChainOrders b,
      if ∀ i < 2*W, good i (backwardChainHistory (b := b) ((W : ℤ)-i) o) then (0 : ℝ) else 1) ≤
      (d/η)^2+(q/η)^2 := by
    refine le_trans (le_of_eq (expect_congr rfl (fun o _ => ?_))) hBad
    by_cases hh : ∀ i < 2*W, good i (h i o) <;> simp [h] at hh ⊢ <;> simp [hh]
  have hEnd := add_le_add hBad' (le_refl (4*Real.sqrt η))
  have hCombined := H.trans (by
    convert hEnd using 1
    congr 1
    apply expect_congr rfl
    intro o _
    split_ifs <;> rfl)
  refine (expect_le_expect (fun o _ => ?_)).trans hCombined
  change (if P o then (1 : ℝ) else 0) ≤ _
  by_cases hp : P o
  · rw [if_pos hp,if_pos (hP o hp)]
  · rw [if_neg hp]
    split_ifs <;> norm_num

end WindowRanks
