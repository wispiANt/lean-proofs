module

public import Mathlib.Tactic
public import Joined.Window.Statements

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped BigOperators Topology

private theorem family_disagreement {n d : ℕ} {D E : Family n}
    (hD : D ⊆ slice n d) (hE : E ⊆ slice n d) :
    expectation (slice n d) (fun X => |familyTest D X - familyTest E X|) =
      (relDistance D E : ℝ) / (slice n d).card := by
  classical
  let F := (D \ E) ∪ (E \ D)
  have hF : F ⊆ slice n d := by
    intro X hX
    rcases mem_union.mp hX with h | h
    · exact hD (mem_sdiff.mp h).1
    · exact hE (mem_sdiff.mp h).1
  have hsum : (∑ X ∈ slice n d, |familyTest D X - familyTest E X|) = (F.card : ℝ) := by
    calc
      _ = ∑ X ∈ slice n d, if X ∈ F then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro X _
        by_cases hXD : X ∈ D <;> by_cases hXE : X ∈ E <;>
          simp [familyTest, F, hXD, hXE]
      _ = ((slice n d).filter fun X => X ∈ F).card := by rw [← sum_filter]; simp
      _ = F.card := by
        have hEq : ((slice n d).filter fun X => X ∈ F) = F := by
          ext X
          simp only [mem_filter]
          exact ⟨And.right, fun h => ⟨hF h, h⟩⟩
        rw [hEq]
  rw [expectation, hsum]
  rfl

/-- The conclusion of §19.1 from a comparison on the whole slice and a
positive lower bound on the block's density. -/
theorem location_of_agreement (s : Sequence) (K : ℕ → ℕ)
    (hFamily : ∀ᶠ i in atTop, s.family i ⊆ slice (s.params i).n (s.params i).d)
    (hAgreement : Tendsto (fun i =>
      expectation (slice (s.params i).n (s.params i).d) (fun X =>
        |familyTest (s.family i) X - familyTest (block (s.params i) (K i)) X|))
      atTop (𝓝 0))
    (hDensity : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c * (slice (s.params i).n (s.params i).d).card ≤ (block (s.params i) (K i)).card) :
    RelClose s K := by
  classical
  obtain ⟨c, hc, hDensity⟩ := hDensity
  intro ε hε
  have hAgreement' := hAgreement.eventually (gt_mem_nhds (mul_pos hε hc))
  filter_upwards [hFamily, hDensity, hAgreement'] with i hF hB hA
  have hBlock : block (s.params i) (K i) ⊆ slice (s.params i).n (s.params i).d :=
    filter_subset ..
  rw [family_disagreement hF hBlock] at hA
  have hCard : 0 ≤ ((slice (s.params i).n (s.params i).d).card : ℝ) := by positivity
  by_cases hzero : (slice (s.params i).n (s.params i).d).card = 0
  · have hEmpty := card_eq_zero.mp hzero
    have hFamilyEmpty : s.family i = ∅ := subset_empty.mp (hEmpty ▸ hF)
    have hBlockEmpty : block (s.params i) (K i) = ∅ := subset_empty.mp (hEmpty ▸ hBlock)
    simp [hFamilyEmpty, hBlockEmpty, relDistance]
  · have hpos : 0 < ((slice (s.params i).n (s.params i).d).card : ℝ) :=
      lt_of_le_of_ne hCard (Ne.symm (by exact_mod_cast hzero))
    have hBound := (div_lt_iff₀ hpos).mp hA
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact hBound.le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hε.le)

end Window.Location
