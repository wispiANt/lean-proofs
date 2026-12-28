module

public import Chord.IndependentLossDimension
public import Chord.IndependentPairReindex

@[expose] public section

/-! A positive acceptance level strictly above the previous benchmark
excludes all constant deletions and mergeable pairs, including deficits
at or above the reduced dimension. -/

open MeasureTheory Set

namespace Chord

def ExcludesReducedDimension (j : ℕ) (c x p : ℝ) : Prop :=
  ∀ {m : Fin j → ℝ} (μ : ∀ i, UnitLaw (m i)) {b : ℝ},
    x ≤ (∑ i, m i)-c*b → independentLowerTail μ b < p

theorem excludesReducedDimension_of_benchmark {j : ℕ} (hj : 0 < j)
    {c x p : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (hp : 0 < p)
    (sharp : IndependentSharp j) (hgap : x < (j : ℝ) → V j c (x/c) < p) :
    ExcludesReducedDimension j c x p := by
  intro m μ b hdef
  by_cases hb : b < 0
  · rw [independentLowerTail_of_negative μ hb]
    exact hp
  have hb₀ := le_of_not_gt hb
  by_cases hx' : x < (j : ℝ)
  · exact (sharp hc ⟨hx,hx'⟩ hb₀ μ hdef).1.trans_lt (hgap hx')
  · rw [independentLowerTail_of_deficit_at_least_dimension hj μ (zero_lt_one.trans_le hc)
      hb₀ ((le_of_not_gt hx').trans hdef)]
    exact hp

theorem ExcludesReducedDimension.lt_of_constant {j : ℕ} {c x p : ℝ}
    (h : ExcludesReducedDimension j c x p) (hc : 1 ≤ c)
    {m : Fin (j+1) → ℝ} (μ : ∀ i, UnitLaw (m i)) {b : ℝ}
    (hdef : x ≤ (∑ i, m i)-c*b) (i : Fin (j+1)) {w : ℝ}
    (hi : ∀ᵐ y ∂(μ i).measure, y = w) :
    independentLowerTail μ b < p := by
  have hm : m i = w := by
    rw [← (μ i).mean,integral_congr_ae hi]
    simp
  have he := hdef.trans (deficit_remove_constant hc (hm ▸ (μ i).mean_mem.1))
  rw [Fin.sum_univ_succAbove m i,hm,add_sub_cancel_left] at he
  rw [independentLowerTail_remove_constant μ i hi]
  exact h (fun k => μ (i.succAbove k)) he

theorem ExcludesReducedDimension.lt_of_pair {n : ℕ} {c x p : ℝ}
    (h : ExcludesReducedDimension (n+1) c x p)
    {m : Fin (n+2) → ℝ} (μ : ∀ i, UnitLaw (m i)) {b : ℝ}
    (hdef : x ≤ (∑ i, m i)-c*b) {i j : Fin (n+2)} (hij : i ≠ j)
    (hs : ∀ᵐ y ∂((μ i).measure.prod (μ j).measure), y.1+y.2 ≤ 1) :
    independentLowerTail μ b < p := by
  obtain ⟨m',ν,hm,hprob⟩ := independentLowerTail_merge_pair μ hij hs b
  rw [hprob]
  exact h ν (hm.symm ▸ hdef)

end Chord
