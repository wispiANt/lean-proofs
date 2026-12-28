module

public import Joined.TrialReadLaw
public import Joined.TriplePositiveMoment
public import Joined.TripleScoreTail

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_cutoff_upper {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P V b : ℝ) (hP : 1 ≤ P) (hV : 0 ≤ V)
    (hv : (((A.card:ℤ)+h).toNat:ℝ)/Fintype.card α * (∑ x, c x^2) +
      (((B.card:ℤ)-l).toNat:ℝ)/Fintype.card β * (∑ y, d y^2) ≤ V*P^2)
    (hpass : ∀ i ∈ Ioc l h, 0 < i → ∀ (X : Finset α) (U : Finset β),
      (X.card:ℤ) = A.card+i → (U.card:ℤ) = B.card-i → f i X U = true →
      (i:ℝ)/P ≤ trialPartScore c d P X U + b) :
    trialCutoffAverage A B l h f (fun i => (i.toNat:ℝ)^16) ≤
      (Nat.factorial 16:ℝ)*(1+Real.exp (2*b+4*V*Real.exp (2*L)))*P^16 := by
  choose X hx hr using trial_read_cutoff A B true l h s t (hl.trans hh) hfit f hf
  rw [← trial_read_law A B true l h s t hl hh hfit f X hx _ hr]
  apply triple_positive_moment l h hl hh X hx P _ (by linarith) (by positivity)
  intro i hi hi'
  have hi₀ := Ioc_subset_Icc_self hi
  have he := trial_read_marginal A B true l h s t hfit i hi₀
    (fun Y U => if f i Y U then (1:ℝ) else 0)
  simp only [fun o => hr o i hi₀] at he
  rw [he]
  unfold TrialReadFits at hfit
  rw [mem_Ioc] at hi
  refine triple_score_tail A B c d hc hd L hL hbc hbd P V b hP hV i (f i)
    (by omega) (by omega) (le_trans ?_ hv) ?_
  · have hs : 0 ≤ ∑ x, c x^2 := sum_nonneg fun _ _ => sq_nonneg _
    have ht : 0 ≤ ∑ y, d y^2 := sum_nonneg fun _ _ => sq_nonneg _
    gcongr <;> omega
  · intro Y U hY hU
    exact hpass i (mem_Ioc.mpr hi) hi' Y U (by omega) (by omega)

end Window.Pairs
