module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# The finite argument

Three parts of eleven positions. Positions `0, …, 6` carry the seven positive labels and
positions `7, …, 10` the label zero. A row takes one position in each part.
-/

namespace MatchingDeletion

open Finset

/-- The rows that are edges: all labels zero, or a permutation of `(i, i, 0)` with `i` positive. -/
def Good (f : Fin 3 → Fin 11) : Prop :=
  (∀ p, 7 ≤ (f p).val) ∨
    ∃ i : Fin 11, i.val < 7 ∧ ∃ q, 7 ≤ (f q).val ∧ ∀ p, p ≠ q → f p = i

/-- Choice of the pairs. `L p` is the set of labels deleted in part `p` and `s p` is the number of
zeros deleted there. `T i = some q` pairs label `i` using the two parts other than `q`. -/
theorem exists_types (L : Fin 3 → Finset (Fin 7)) (s : Fin 3 → ℕ) (m : ℕ)
    (h1 : ∑ p, (s p + #(L p)) + m ≤ 11) (h2 : 3 * m + ∑ p, (s p + #(L p)) ≤ 26) :
    ∃ T : Fin 7 → Option (Fin 3), (∀ i q, T i = some q → ∀ p, p ≠ q → i ∉ L p) ∧
      ∀ p, m + s p ≤ 4 + #{i | T i ≠ none ∧ T i ≠ some p} := by
  classical
  let U : Finset (Fin 7) := {i | i ∉ L 0 ∧ i ∉ L 1 ∧ i ∉ L 2}
  let H0 : Finset (Fin 7) := {i | i ∈ L 0 ∧ i ∉ L 1 ∧ i ∉ L 2}
  let H1 : Finset (Fin 7) := {i | i ∉ L 0 ∧ i ∈ L 1 ∧ i ∉ L 2}
  let H2 : Finset (Fin 7) := {i | i ∉ L 0 ∧ i ∉ L 1 ∧ i ∈ L 2}
  let W : Finset (Fin 7) := {i | (i ∈ L 0 ∧ i ∈ L 1) ∨ (i ∈ L 0 ∧ i ∈ L 2) ∨ (i ∈ L 1 ∧ i ∈ L 2)}
  have cU : #U + #H0 + #H1 + #H2 + #W = 7 := by
    have : ∑ i : Fin 7, 1 = 7 := by simp
    refine Eq.trans ?_ this
    simp only [U, H0, H1, H2, W, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : i ∈ L 0 <;> by_cases h1 : i ∈ L 1 <;> by_cases h2 : i ∈ L 2 <;> simp [h0, h1, h2]
  have cL : #H0 + #H1 + #H2 + 2 * #W ≤ #(L 0) + #(L 1) + #(L 2) := by
    have e : ∀ p, #(L p) = ∑ i : Fin 7, if i ∈ L p then 1 else 0 := fun p ↦ by simp
    rw [e 0, e 1, e 2]
    simp only [H0, H1, H2, W, card_filter, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h0 : i ∈ L 0 <;> by_cases h1 : i ∈ L 1 <;> by_cases h2 : i ∈ L 2 <;> simp [h0, h1, h2]
  simp only [Fin.sum_univ_three] at h1 h2
  -- the free labels are spread over the remaining holes of the three parts
  obtain ⟨A, hAU, hA⟩ := exists_subset_card_eq (min_le_left #U (11 - m - s 0 - #H0 - #W))
  obtain ⟨B, hBU, hB⟩ := exists_subset_card_eq
    (min_le_left #(U \ A) (11 - m - s 1 - #H1 - #W))
  have hUA := card_sdiff_add_card_eq_card hAU
  have hUB := card_sdiff_add_card_eq_card hBU
  have mA : ∀ i ∈ A, i ∉ L 0 ∧ i ∉ L 1 ∧ i ∉ L 2 := fun i hi ↦ by simpa [U] using hAU hi
  have mB : ∀ i ∈ B, (i ∉ L 0 ∧ i ∉ L 1 ∧ i ∉ L 2) ∧ i ∉ A := fun i hi ↦ by
    simpa [U] using hBU hi
  let T : Fin 7 → Option (Fin 3) := fun i ↦
    if i ∈ W then none else if i ∈ H0 ∨ i ∈ A then some 0 else if i ∈ H1 ∨ i ∈ B then some 1
    else some 2
  have key (p : Fin 3) (K : Finset (Fin 7)) (hK : ∀ i, i ∈ K ↔ T i = some p) :
      #{i | T i ≠ none ∧ T i ≠ some p} + #K + #W = 7 := by
    have h7 : ∑ i : Fin 7, 1 = 7 := by simp
    have eK : K = ({i | T i = some p} : Finset _) := by ext i; simp [hK]
    have eW : W = ({i | T i = none} : Finset _) := by
      ext i
      by_cases h : i ∈ W
      · simp [T, h]
      · simp only [T, h, ite_false, mem_filter, mem_univ, true_and, false_iff]
        split_ifs <;> simp
    rw [eK, eW]
    refine Eq.trans ?_ h7
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases T i with _ | q
    · simp
    · by_cases h : q = p <;> simp [h]
  have k0 := key 0 (H0 ∪ A) (fun i ↦ by
    have := mA i
    simp only [T, H0, H1, W, mem_union, mem_filter, mem_univ, true_and]
    clear key
    grind)
  have k1 := key 1 (H1 ∪ B) (fun i ↦ by
    have := mA i
    have := mB i
    simp only [T, H0, H1, W, mem_union, mem_filter, mem_univ, true_and]
    clear key
    grind)
  have k2 := key 2 (H2 ∪ ((U \ A) \ B)) (fun i ↦ by
    have := mA i
    have := mB i
    simp only [T, U, H0, H1, H2, W, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    clear key
    grind)
  have u0 := card_union_le H0 A
  have u1 := card_union_le H1 B
  have u2 := card_union_le H2 ((U \ A) \ B)
  refine ⟨T, fun i q hq p hp hi ↦ ?_, fun p ↦ ?_⟩
  · have := mA i
    have := mB i
    simp only [T, H0, H1, W, mem_filter, mem_univ, true_and] at hq
    clear key k0 k1 k2
    fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      grind
  · fin_cases p
    · change m + s 0 ≤ 4 + #{i | T i ≠ none ∧ T i ≠ some 0}
      omega
    · change m + s 1 ≤ 4 + #{i | T i ≠ none ∧ T i ≠ some 1}
      omega
    · change m + s 2 ≤ 4 + #{i | T i ≠ none ∧ T i ≠ some 2}
      omega

end MatchingDeletion
