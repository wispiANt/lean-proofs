module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.Window.Basic

@[expose] public section

open Finset

namespace Window.Recover

/-- With no extra rows, the block comparison forces equality with the star. -/
theorem star_of_subset (a : Parameters) (D : Family a.n) (ht : a.t ≤ a.n)
    (hdom : DominatesBlocks a D) (hsub : D ⊆ block a 0) :
    D = block a 0 :=
  eq_of_subset_of_card_le hsub (hdom 0 (by simpa [width] using ht))

/-- The size of the padded ground set in §8 is strictly larger than the
remaining real population. This statement expresses the slack without
subtracting cardinals before establishing their order. -/
theorem star_padding_slack (r b d t n z : ℕ) (hb : b + 1 ≤ r)
    (hz : z ≤ 1) (hd : 1 + z ≤ d) (ht : b + 2 < t) (hn : n ≤ r * d) :
    n < t + b + (b + 1) * (d - 1 - z) + (r - b - 1) * d := by
  have hs : b + 1 + (r - b - 1) = r := by omega
  have hcut : d - 1 - z + (1 + z) = d := by omega
  have hmul : (b + 1) * (d - 1 - z) + (b + 1) * (1 + z) +
      (r - b - 1) * d = r * d := by
    rw [← Nat.mul_add, hcut, ← Nat.add_mul, hs]
  have hloss : (b + 1) * (1 + z) ≤ 2 * (b + 1) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (b + 1) (show 1 + z ≤ 2 by omega)
  omega

/-- The selected rows and the covering partners from a padded partition
contradict admissibility whenever the partners cover the residual population. -/
theorem star_cover_contradiction (a : Parameters) (D : Family a.n)
    (hD : Admissible a D) (ht : 1 ≤ a.t) (htn : a.t ≤ a.n)
    (b s : ℕ) (hr : b + 1 + s = a.r)
    (A : Fin (b + 1) → Row a.n) (B : Fin s → Row a.n)
    (hA : ∀ i, A i ∈ D) (hB : ∀ j, B j ∈ D)
    (hmarks : ∀ i : Fin (b + 1), ∀ x : Fin a.n, x.val = a.t - 1 + i.val → x ∈ A i)
    (hcover : ∀ x : Fin a.n, a.t + b ≤ x.val →
      (∃ i, x ∈ A i) ∨ ∃ j, x ∈ B j) : False := by
  let X (i : Fin a.r) := Fin.append A B (Fin.cast hr.symm i)
  have hX : ∀ i, X i ∈ D := by
    intro i
    unfold X
    exact Fin.addCases (motive := fun j => Fin.append A B j ∈ D)
      (fun j => by simpa using hA j) (fun j => by simpa using hB j) _
  have hleft (x : Fin a.n) (i : Fin (b + 1)) (hi : x ∈ A i) :
      ∃ j, x ∈ X j := by
    refine ⟨Fin.cast hr (Fin.castAdd s i), ?_⟩
    simpa [X] using hi
  have hright (x : Fin a.n) (i : Fin s) (hi : x ∈ B i) :
      ∃ j, x ∈ X j := by
    refine ⟨Fin.cast hr (Fin.natAdd (b + 1) i), ?_⟩
    simpa [X] using hi
  have hout : (univ.filter fun x => ∀ j, x ∉ X j) ⊆
      initialSegment a.n (a.t - 1) := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    apply mem_initialSegment.mpr
    by_contra! hlow
    obtain ⟨j, hj⟩ : ∃ j, x ∈ X j := by
      by_cases hh : a.t + b ≤ x.val
      · rcases hcover x hh with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hleft x i hi
        · exact hright x i hi
      · let i : Fin (b + 1) := ⟨x.val - (a.t - 1), by omega⟩
        exact hleft x i (hmarks i x (by dsimp [i]; omega))
    exact hx' j hj
  have hcount := (hD.2 X hX).trans (card_le_card hout)
  rw [card_initialSegment (by omega)] at hcount
  omega

end Window.Recover

namespace Window.Recover

/-- A finite selection step for (8.3). After bounding the union of all
exceptional events, a candidate survives all of the tracking tests. -/
theorem star_select_outside_exceptions {α ι : Type*} [DecidableEq α]
    (candidates : Finset α) (indices : Finset ι) (bad : ι → Finset α)
    (hbad : ∑ i ∈ indices, (bad i).card < candidates.card) :
    ∃ x ∈ candidates, ∀ i ∈ indices, x ∉ bad i := by
  by_contra! h
  have hsub : candidates ⊆ indices.biUnion bad := fun x hx =>
    let ⟨i, hi, hxi⟩ := h x hx
    mem_biUnion.mpr ⟨i, hi, hxi⟩
  exact hbad.not_ge ((card_le_card hsub).trans card_biUnion_le)

end Window.Recover
