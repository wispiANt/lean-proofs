module

import all Mathlib.Basic.Real.Basic
public import Chord.BernoulliQuota
public import Chord.OneTrial
public import Chord.TwoTrials

@[expose] public section

/-! Reduction of the finite target to strictness on the remaining
interior quotas for laws outside the Bernoulli branch. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem iid_bound_of_remaining_interior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hInterior :
      let b := (d : ℝ) * μ / c - l
      3 ≤ d → 0 < b → b < (d : ℝ) - 1 →
        (b < 1 → 1 < ((d : ℝ) - 1)*b) →
        (¬ ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) →
        P.real {ω | ∑ i, Y i ω ≤ b} < V d c l) :
    let b := (d : ℝ) * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ d ∧ candidate d c l k = V d c l) := by
  by_cases h₁ : d = 1
  · subst d
    exact iid_bound_one P hc hl Y hmeas hrange hmean
  by_cases h₂ : d = 2
  · subst d
    exact iid_bound_two P hc hl Y hmeas hind hlaw hrange hmean
  have hd₃ : 3 ≤ d := by omega
  have hd₂ : 2 ≤ d := by omega
  by_cases hBern : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)
  · exact iid_bound_of_bernoulli P hd hc hl Y hmeas hind hlaw hBern hmean
  let b := (d : ℝ) * μ / c - l
  let p := P.real {ω | ∑ i, Y i ω ≤ b}
  change p ≤ V d c l ∧ (0 < V d c l → p = V d c l → _)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · obtain ⟨hp, hV⟩ := iid_bound_negative_quota P hc hl Y
      (fun i => (hrange i).mono fun _ h => h.1) hb
    have hp' : p = 0 := hp
    exact ⟨hp.le.trans hV, fun hpos he => False.elim (by linarith only [hp', hpos, he])⟩
  · obtain ⟨hp, heq⟩ := iid_bound_zero_quota P hd hc hl Y hmeas hind hlaw hrange hmean hb
    dsimp [p]
    rw [hb]
    exact ⟨hp, fun hpV he => ⟨(heq hpV he).1, 0, by simpa using hb,
      by simpa using (heq hpV he).2.1, (heq hpV he).2.2⟩⟩
  · have hstrict : p < V d c l := by
      by_cases hbupper : (d : ℝ) - 1 ≤ b
      · exact iid_bound_upper_quota P hd₂ hc hl Y hmeas hrange hmean hbupper
      by_cases hbsmall : b < 1 ∧ ((d : ℝ) - 1)*b ≤ 1
      · exact iid_bound_small_positive_quota P hd₂ hc hl Y hmeas hind hlaw hrange hmean
          hb hbsmall.1 hbsmall.2
      exact hInterior hd₃ hb (lt_of_not_ge hbupper)
        (fun h => lt_of_not_ge (fun ht => hbsmall ⟨h, ht⟩)) hBern
    exact ⟨hstrict.le, fun _ he => False.elim ((ne_of_lt hstrict) he)⟩

end Chord
