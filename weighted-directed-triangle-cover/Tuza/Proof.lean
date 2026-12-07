module

public import Tuza.Basic
import Tuza.LP
import Tuza.Rounding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

public section

namespace Tuza

open scoped BigOperators

private theorem sum_incidence {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Digraph V E) (f : E → ℝ) (C : G.Triangle) :
    (∑ e, f e * G.incidence e C) = ∑ e ∈ C.val, f e := by
  classical
  calc
    _ = ∑ e, if e ∈ C.val then f e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e ∈ C.val <;> simp [Digraph.incidence, h]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp

private theorem sum_triangle {V E : Type*} [DecidableEq E]
    (G : Digraph V E) (C : G.Triangle) :
    ∃ a b c : E, ∀ f : E → ℝ, (∑ e ∈ C.val, f e) = f a + f b + f c := by
  obtain ⟨a, b, c, he, h₁, h₂, h₃⟩ := C.property
  obtain ⟨hab, hbc, hca⟩ := G.cycle_distinct h₁ h₂ h₃
  refine ⟨a, b, c, fun f => ?_⟩
  rw [he, Finset.sum_insert (by simp [hab, hca.symm]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]

/-- The weighted covering bound, via a finite mixture and packing-covering slackness. -/
theorem proveWeightedBound : WeightedBound := by
  classical
  intro V E instV instE decE G w hw
  let A := G.incidence
  have hbin (e : E) (C : G.Triangle) : A e C = 0 ∨ A e C = 1 := by
    by_cases h : e ∈ C.val <;> simp [A, Digraph.incidence, h]
  have hcol (C : G.Triangle) : ∃ e, A e C = 1 := by
    obtain ⟨a, b, c, he, _⟩ := C.property
    exact ⟨a, by simp [A, Digraph.incidence, he]⟩
  obtain ⟨x, y, hx, hload, hy, _, hcover, _, hsat, htight, hmax, _⟩ :=
    LPCheck.existsOptimalPair A w hbin hcol hw
  have hc (C : G.Triangle) : (177 : ℝ) ≤ ∑ e ∈ C.val, 177 * y e := by
    have h := hcover C
    change 1 ≤ ∑ e, y e * G.incidence e C at h
    rw [sum_incidence G] at h
    rw [← Finset.mul_sum]
    linarith
  obtain ⟨F, hF, hFmin, hcost⟩ := rounding G (fun e => 177 * y e) w hc
  refine ⟨x, F, ⟨⟨hx, hload⟩, fun q hq => hmax q hq.1 hq.2⟩, hF, hFmin, ?_⟩
  apply hcost.trans
  apply LPCheck.accounting A w y x (fun r => profile (177 * r)) (7 / 4)
    (by simp [profile_zero]) hx hy hsat
  intro C ht
  have h := htight C ht
  change (∑ e, y e * G.incidence e C) = 1 at h
  obtain ⟨a, b, c, hsum⟩ := sum_triangle G C
  rw [sum_incidence G, hsum] at h
  change (∑ e, profile (177 * y e) * G.incidence e C) ≤ 7 / 4
  rw [sum_incidence G, hsum]
  apply tight_profile (by linarith [hy a]) (by linarith [hy b]) (by linarith [hy c])
  linarith

end Tuza
