module

public import Joined.TrialCommonProfile
public import Joined.TrialSplitLaws

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialSigned {α β : Type*} (f : ℤ → Finset α → Finset β → Bool)
    (i : ℤ) (x : Finset α) (y : Finset β) : ℝ :=
  (if f i x y then 1 else 0) - baseline i

theorem trial_rank_support {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (hX : TrialReads A B front l h s t f X)
    (S R : ℝ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hm : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i : ℤ) (hi : i ∈ Icc l h) :
    let q := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs : ℝ)^4)
    trialAtRank A B i (fun x y => |trialSigned f i x y|) ≤ q^4 ∧
    trialAtRank A B i (fun x y => trialSigned f i x y ^ 2) ≤ (q^2)^2 ∧
    trialAtRank A B i (fun x y => trialSigned f i x y ^ 4) ≤ q^4 := by
  intro q
  have hp (x y) : |trialSigned f i x y| ≤ 1 ∧
      trialSigned f i x y ^ 2 = |trialSigned f i x y| ∧
      trialSigned f i x y ^ 4 = |trialSigned f i x y| := by
    unfold trialSigned baseline
    split_ifs <;> norm_num
  have hs : trialAtRank A B i (fun x y => |trialSigned f i x y|) ≤ q^4 := by
    rw [← trial_read_marginal A B front l h s t hfit i hi]
    apply (trial_common_profile S R hS hR i).2.2
    · exact expect_le univ_nonempty fun p _ => (hp _ _).1
    rw [← trial_read_law A B front l h s t hl hh hfit f X (fun p => (hX p).1)
      _ (fun p => (hX p).2)] at hm
    rw [expect_mul]
    refine le_trans (expect_le_expect fun p _ => ?_) hm
    let Z := trialRead A B front s t p i
    have he : f i Z.1 Z.2 = true ↔ i ≤ X p := (hX p).2 i hi
    change |trialSigned f i Z.1 Z.2| * (i.natAbs : ℝ)^16 ≤ ((X p).natAbs : ℝ)^16
    by_cases hz : trialSigned f i Z.1 Z.2 = 0
    · rw [hz,abs_zero,zero_mul]
      positivity
    refine le_trans (mul_le_of_le_one_left (by positivity) (hp _ _).1) ?_
    have hiX : i.natAbs ≤ (X p).natAbs := by
      simp only [trialSigned,he,baseline] at hz
      split_ifs at hz <;> first | exact (hz (sub_self _)).elim | omega
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiX) _
  refine ⟨hs,?_,?_⟩
  · rw [← pow_mul]
    simpa only [show (2:ℕ)*2=4 by rfl,funext (fun x => funext (fun y => (hp x y).2.1))] using hs
  · simp only [(hp _ _).2.2]
    exact hs

end Window.Pairs
