module

public import ShanLinear.Dual
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace ShanLinear
open Finset
variable {P V I : Type} [DecidableEq I] (host : V → I)

/-- Count hosts with exactly one selected block name. -/
def singles (T : Finset V) : Finset I :=
  (T.image host).filter fun i => (T.filter fun v => host v = i).card = 1

theorem count_singles (T : Finset V) :
    2 * (T.image host).card ≤ T.card + (singles host T).card := by
  classical
  have aux (A : Finset I) (ha : A ⊆ T.image host) :
      2 * A.card ≤ (∑ i ∈ A, (T.filter fun v => host v = i).card) +
        (A.filter fun i => (T.filter fun v => host v = i).card = 1).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have prev := ih (Subset.trans (subset_insert _ _) ha)
      obtain ⟨v, hv, eq⟩ := mem_image.mp (ha (mem_insert_self i A))
      have pos : 0 < (T.filter fun v => host v = i).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, eq⟩⟩
      rw [card_insert_of_notMem hi, sum_insert hi, filter_insert]
      split
      · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
        omega
      · omega
  have h := aux (T.image host) (by exact Subset.rfl)
  rw [← card_eq_sum_card_image] at h
  exact h

variable [DecidableEq P] (B : V → Finset P)

/-- Every block after the first on a host costs at least one incidence. -/
theorem overlap {d : ℕ} (size : ∀ v, (B v).card = d)
    (meet : ∀ v w, host v = host w → ∃ x, x ∈ B v ∧ x ∈ B w)
    (T : Finset V) :
    (T.biUnion B).card + T.card ≤ d * T.card + (T.image host).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    rw [biUnion_insert, image_insert, card_insert_of_notMem hv, Nat.mul_succ]
    have hu := card_union_add_card_inter (B v) (T.biUnion B)
    rw [size] at hu
    by_cases h : host v ∈ T.image host
    · rw [insert_eq_of_mem h]
      obtain ⟨w, hw, eq⟩ := mem_image.mp h
      obtain ⟨x, hx, hy⟩ := meet v w eq.symm
      have pos : 0 < (B v ∩ T.biUnion B).card :=
        card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, mem_biUnion.mpr ⟨w, hw, hy⟩⟩⟩
      omega
    · rw [card_insert_of_notMem h]
      omega

theorem forced_singles [Fintype P] (np : Fintype.card P = 94249)
    (size : ∀ v, (B v).card = 18)
    (meet : ∀ v w, host v = host w → ∃ x, x ∈ B v ∧ x ∈ B w)
    (T : Finset V) (t : T.card = 5272) (h : Covers B T) :
    3978 ≤ (singles host T).card := by
  have full : T.biUnion B = univ := eq_univ_of_forall fun x => mem_biUnion.mpr (h x)
  have loss := overlap host B size meet T
  rw [full, card_univ, np] at loss
  have hs := count_singles host T
  omega

end ShanLinear
