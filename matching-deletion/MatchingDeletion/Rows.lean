module

public import MatchingDeletion.Core
import Mathlib.Tactic

@[expose] public section

/-!
# Disjoint rows after a deletion, and the parity bound

`D p` is the set of deleted positions of part `p`.
-/

namespace MatchingDeletion

open Finset

/-- The position of a positive label. -/
def lab (i : Fin 7) : Fin 11 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

lemma lab_injective : Function.Injective lab := fun _ _ h ↦
  Fin.ext (congrArg (fun x : Fin 11 ↦ x.val) h)

lemma card_split (D : Finset (Fin 11)) :
    #{x ∈ D | 7 ≤ x.val} + #{i : Fin 7 | lab i ∈ D} = #D := by
  rw [← card_filter_add_card_filter_not (s := D) (fun x ↦ 7 ≤ x.val)]
  congr 1
  rw [← card_map ⟨lab, lab_injective⟩]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, not_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i.isLt⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

lemma card_zeros (D : Finset (Fin 11)) :
    #{x : Fin 11 | 7 ≤ x.val ∧ x ∉ D} + #{x ∈ D | 7 ≤ x.val} = 4 := by
  have h : #{x : Fin 11 | 7 ≤ x.val} = 4 := by decide
  rw [← h, ← card_filter_add_card_filter_not (s := {x : Fin 11 | 7 ≤ x.val}) (fun x ↦ x ∉ D)]
  congr 2
  ext x
  simp [and_comm]

/-- After deleting few positions there are `m` disjoint edges. -/
theorem exists_rows (D : Fin 3 → Finset (Fin 11)) (m : ℕ) (h7 : 7 ≤ m)
    (h1 : ∑ p, #(D p) + m ≤ 11) (h2 : 3 * m + ∑ p, #(D p) ≤ 26) :
    ∃ F : Fin m → Fin 3 → Fin 11, (∀ j, Good (F j)) ∧ (∀ j p, F j p ∉ D p) ∧
      ∀ p, Function.Injective fun j ↦ F j p := by
  classical
  obtain ⟨T, hT, hc⟩ := exists_types (fun p ↦ {i | lab i ∈ D p})
    (fun p ↦ #{x ∈ D p | 7 ≤ (x : Fin 11).val}) m (by simpa only [card_split] using h1)
    (by simpa only [card_split] using h2)
  -- the rows of part `p` which need a zero
  let R : Fin 3 → Finset (Fin m) := fun p ↦
    {j | ¬ ∃ i : Fin 7, i.val = j.val ∧ T i ≠ none ∧ T i ≠ some p}
  let Z : Fin 3 → Finset (Fin 11) := fun p ↦ {x | 7 ≤ x.val ∧ x ∉ D p}
  have hRZ : ∀ p, #(R p) ≤ #(Z p) := by
    intro p
    have e1 : #{i | T i ≠ none ∧ T i ≠ some p} + #(R p) = m := by
      rw [← card_map (Fin.castLEEmb h7)]
      have : (({i | T i ≠ none ∧ T i ≠ some p} : Finset (Fin 7)).map (Fin.castLEEmb h7)) =
          ({j | ∃ i : Fin 7, i.val = j.val ∧ T i ≠ none ∧ T i ≠ some p} : Finset (Fin m)) := by
        ext j
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.castLEEmb_apply,
          Fin.val_castLE]
        exact exists_congr fun i ↦ and_comm
      rw [this, card_filter_add_card_filter_not]
      simp
    have e2 := card_zeros (D p)
    have e3 := hc p
    simp only [Z] at *
    omega
  have he : ∀ p, Nonempty (R p ↪ Z p) := fun p ↦
    Function.Embedding.nonempty_of_card_le (by simpa using hRZ p)
  let e := fun p ↦ (he p).some
  let F : Fin m → Fin 3 → Fin 11 := fun j p ↦
    if h : j ∈ R p then (e p ⟨j, h⟩).1 else ⟨j.val % 11, Nat.mod_lt _ (by norm_num)⟩
  have Fin_ : ∀ j p, j ∈ R p → 7 ≤ (F j p).val ∧ F j p ∉ D p := by
    intro j p h
    have := (e p ⟨j, h⟩).2
    simp only [Z, mem_filter, mem_univ, true_and] at this
    simpa only [F, h, dite_true] using this
  have Fout : ∀ j p, j ∉ R p → ∃ i : Fin 7, i.val = j.val ∧ F j p = lab i ∧
      ∃ q, T i = some q ∧ q ≠ p := by
    intro j p h
    have h' := h
    simp only [R, mem_filter, mem_univ, true_and, not_not] at h'
    obtain ⟨i, hi, hn, hp⟩ := h'
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hn
    refine ⟨i, hi, ?_, q, hq, fun h ↦ hp (h ▸ hq)⟩
    simp only [F, h, dite_false, lab, Fin.ext_iff]
    omega
  refine ⟨F, fun j ↦ ?_, fun j p ↦ ?_, fun p j k hjk ↦ ?_⟩
  · by_cases hj : ∃ p, j ∉ R p
    · obtain ⟨p, hp⟩ := hj
      obtain ⟨i, hi, -, q, hq, -⟩ := Fout j p hp
      refine .inr ⟨lab i, i.isLt, q, (Fin_ j q ?_).1, fun p' hp' ↦ ?_⟩
      · simp only [R, mem_filter, mem_univ, true_and]
        rintro ⟨i', hi', -, h⟩
        obtain rfl : i' = i := Fin.ext (hi'.trans hi.symm)
        exact h hq
      · have : j ∉ R p' := by
          simp only [R, mem_filter, mem_univ, true_and, not_not]
          exact ⟨i, hi, by simp [hq], by simpa [hq] using hp'.symm⟩
        obtain ⟨i', hi', h, -⟩ := Fout j p' this
        rw [h, Fin.ext (hi'.trans hi.symm)]
    · push Not at hj
      exact .inl fun p ↦ (Fin_ j p (hj p)).1
  · by_cases h : j ∈ R p
    · exact (Fin_ j p h).2
    · obtain ⟨i, -, h, q, hq, hqp⟩ := Fout j p h
      rw [h]
      simpa using hT i q hq p hqp.symm
  · change F j p = F k p at hjk
    by_cases h : j ∈ R p <;> by_cases h' : k ∈ R p
    · simp only [F, h, h', dite_true] at hjk
      simpa using (e p).injective (Subtype.ext hjk)
    · obtain ⟨i, -, hi, -⟩ := Fout k p h'
      have := (Fin_ j p h).1
      rw [hjk, hi] at this
      exact absurd i.isLt (not_lt.mpr this)
    · obtain ⟨i, -, hi, -⟩ := Fout j p h
      have := (Fin_ k p h').1
      rw [← hjk, hi] at this
      exact absurd i.isLt (not_lt.mpr this)
    · obtain ⟨i, hi, h1, -⟩ := Fout j p h
      obtain ⟨i', hi', h2, -⟩ := Fout k p h'
      rw [h1, h2] at hjk
      have := lab_injective hjk
      exact Fin.ext (by rw [← hi, ← hi', this])

/-- Parity. A row uses zero or two copies of each positive label, so one copy of every label is
unused, and only `12` zeros exist. -/
theorem rows_le (D : Fin 3 → Finset (Fin 11)) (m : ℕ) (F : Fin m → Fin 3 → Fin 11)
    (good : ∀ j, Good (F j)) (avoid : ∀ j p, F j p ∉ D p)
    (inj : ∀ p, Function.Injective fun j ↦ F j p) :
    3 * m + ∑ p, #{x ∈ D p | 7 ≤ x.val} ≤ 26 := by
  classical
  -- zeros
  have hz : ∀ p, #{j | 7 ≤ (F j p).val} + #{x ∈ D p | 7 ≤ x.val} ≤ 4 := by
    intro p
    rw [← card_zeros (D p)]
    gcongr
    refine card_le_card_of_injOn (fun j ↦ F j p) (fun j hj ↦ ?_) (inj p).injOn
    simpa [avoid] using hj
  -- pairs
  let N : Finset (Fin m) := {j | ¬ ∀ p, 7 ≤ (F j p).val}
  have hpair : ∀ j ∈ N, ∃ i : Fin 7, ∃ q, 7 ≤ (F j q).val ∧ ∀ p, p ≠ q → F j p = lab i := by
    intro j hj
    obtain h | ⟨i, hi, q, hq, h⟩ := good j
    · exact absurd h (by simpa [N] using hj)
    · exact ⟨⟨i, hi⟩, q, hq, h⟩
  have hN : #N ≤ 7 := by
    choose! l q hq hl using hpair
    have : #N ≤ #(univ : Finset (Fin 7)) := by
      refine card_le_card_of_injOn l (fun _ _ ↦ mem_coe.mpr (mem_univ _)) fun j hj k hk hjk ↦ ?_
      obtain ⟨p, h1, h2⟩ : ∃ p : Fin 3, p ≠ q j ∧ p ≠ q k := by
        generalize q j = a
        generalize q k = b
        revert a b
        decide
      exact inj p (((hl j hj p h1).trans (congrArg lab hjk)).trans (hl k hk p h2).symm)
    simpa using this
  -- each row has three zeros, or one zero and a pair
  have hrow : 3 * m ≤ ∑ p, #{j | 7 ≤ (F j p).val} + 2 * #N := by
    have : 3 * m = ∑ j : Fin m, 3 := by simp [mul_comm]
    rw [this]
    simp only [N, card_filter, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases h : ∀ p, 7 ≤ (F j p).val
    · simp [h]
    · obtain ⟨i, q, hq, -⟩ := hpair j (by simpa [N] using h)
      have : 1 ≤ ∑ p, if 7 ≤ (F j p).val then 1 else 0 := by
        refine le_trans ?_ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ q))
        simp [hq]
      simp only [h, not_false_eq_true, ite_true]
      omega
  have := sum_le_sum fun p (_ : p ∈ univ) ↦ hz p
  rw [sum_add_distrib] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- The trivial bound from one part. -/
theorem rows_le_part (D : Fin 3 → Finset (Fin 11)) (m : ℕ) (F : Fin m → Fin 3 → Fin 11)
    (avoid : ∀ j p, F j p ∉ D p) (inj : ∀ p, Function.Injective fun j ↦ F j p) (p : Fin 3) :
    m + #(D p) ≤ 11 := by
  have h := card_le_card_of_injOn (s := univ) (t := (D p)ᶜ) (fun j ↦ F j p)
    (fun j _ ↦ by simpa using avoid j p) (inj p).injOn
  have h' := card_compl_add_card (D p)
  simp only [card_univ, Fintype.card_fin] at h h'
  omega

end MatchingDeletion
