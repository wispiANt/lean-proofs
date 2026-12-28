module

public import Joined.TripleExtendTest
public import Joined.TripleParentBridge

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem empty_test {α : Type*} [DecidableEq α] (S : Finset α) (b : List Bool) :
    trialPrivateRowTest S b (fun _ => 0) = fun _ => 0 := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    funext X
    cases a <;> simp [trialPrivateRowTest,ih]

private theorem trim {F G : ℤ → ℝ} (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (he : ∀ i ∈ Ioc l h, F i = G i) (hz : ∀ i ∉ Ioc l h, F i = 0) :
    ∑ i ∈ Ioc (l+l) (h+h), F i = ∑ i ∈ Ioc l h, G i := by
  have hs : Ioc l h ⊆ Ioc (l+l) (h+h) := by intro i hi; simp only [mem_Ioc] at *; omega
  exact (sum_subset hs (fun i _ => hz i)).symm.trans (sum_congr rfl he)

theorem triple_extend_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (f : ℤ → Finset α → Finset β → Bool)
    (ψ : ℤ → ℝ) (c : α → ℝ) (d : β → ℝ) (P : ℝ) (w : ℝ → ℝ) :
    trialCutoffAverage A B (l+l) (h+h) (tripleExtend l h f) ψ =
      trialCutoffAverage A B l h f ψ ∧
    tripleRow A B (l+l) (h+h) (tripleExtend l h f) c d P w = tripleRow A B l h f c d P w := by
  have he (i) (hi : i ∈ Ioc l h) : tripleExtend l h f i = f i := by
    rw [mem_Ioc] at hi
    funext X U
    simp [tripleExtend,hi.1.not_ge,hi.2]
  have hz (i) (hi : i ∉ Ioc l h) (X : Finset α) (U : Finset β) :
      (if tripleExtend l h f i X U then (1:ℝ) else 0) - baseline i = 0 := by
    simp only [mem_Ioc] at hi
    by_cases h₁ : i ≤ l
    · simp [tripleExtend,h₁,baseline,show i ≤ 0 by omega]
    · simp [tripleExtend,h₁,show ¬i ≤ h by omega,baseline,show ¬i ≤ 0 by omega]
  constructor
  · unfold trialCutoffAverage
    congr 1
    apply trim l h hl hh
    · intro i hi; simp only [he i hi]
    · intro i hi; simp [hz i hi,trialAtRank,LastTools.smean]
  · unfold tripleRow
    have H (X : Finset α) (U : Finset β) :
        trialConditionalCutoff (l+l) (h+h) (tripleExtend l h f) (fun i => (i:ℝ)) X U =
          trialConditionalCutoff l h f (fun i => (i:ℝ)) X U := by
      unfold trialConditionalCutoff trialPrior
      congr 1
      apply trim l h hl hh
      · intro i hi; simp only [he i hi]
      · intro i hi; simp [hz i hi,trialContinue,empty_test]
    simp only [H]

end Window.Pairs
