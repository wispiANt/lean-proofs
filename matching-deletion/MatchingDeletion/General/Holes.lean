module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Capacity version of Hall. A label with only one surviving copy also participates
in Hall, with a forced choice. This treats the two reservation steps together. -/
namespace MatchingDeletion.General
open Finset
variable {r n : ℕ}

lemma assign (A : Finset (Fin n)) (B : Fin n → Finset (Fin r)) (c : Fin r → ℕ)
    (hall : ∀ U : Finset (Fin r), #{i ∈ A | B i ⊆ U} ≤ ∑ p ∈ U, c p) :
    ∃ f : A → Fin r, (∀ i : A, f i ∈ B i) ∧ ∀ p, #{i : A | f i = p} ≤ c p := by
  classical
  let slots (p : Fin r) := range (c p)
  let t (i : A) := (B i).sigma slots
  have h : ∀ s : Finset A, #s ≤ #(s.biUnion t) := by
    intro s
    let U := s.biUnion fun i ↦ B i
    calc
      #s ≤ #{i ∈ A | B i ⊆ U} := by
        apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
        exact fun i hi ↦ mem_filter.mpr ⟨i.prop, fun p hp ↦ mem_biUnion.mpr ⟨i, hi, hp⟩⟩
      _ ≤ ∑ p ∈ U, c p := hall U
      _ = #(U.sigma slots) := by simp [card_sigma, slots]
      _ ≤ _ := by
        apply card_le_card
        intro x hx
        obtain ⟨hp, hj⟩ := mem_sigma.mp hx
        obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
        exact mem_biUnion.mpr ⟨i, hi, mem_sigma.mpr ⟨hpi, hj⟩⟩
  obtain ⟨g, hg, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  refine ⟨fun i ↦ (g i).1, fun i ↦ (mem_sigma.mp (ht i)).1, fun p ↦ ?_⟩
  rw [← card_range (c p)]
  refine card_le_card_of_injOn (fun i ↦ (g i).2) ?_ ?_
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact (mem_sigma.mp (ht i)).2
  · intro i hi j hj e
    exact hg (Sigma.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (heq_of_eq e))

lemma transpose (U : Finset (Fin r)) (D : Fin r → Finset (Fin n)) :
    ∑ p ∈ U, #(D p) = ∑ i, #{p ∈ U | i ∈ D p} := by
  simp only [card_filter]
  rw [sum_comm]
  simp

/-- Supports of the positive labels. An empty support means the position is
zero in every part. The last two conditions are the only expansion needed. -/
structure Layout (r n C : ℕ) where
  P : Fin n → Finset (Fin r)
  size : ∀ i, #(P i) = 0 ∨ #(P i) = 3
  total : #{i | (P i).Nonempty} = r * (C - 1) + 1
  localBound : ∀ U : Finset (Fin r), U.Nonempty → U ≠ univ →
    #{i | (P i).Nonempty ∧ P i ⊆ U} ≤ (#U - 1) * C

variable {C : ℕ}

lemma reserve (L : Layout r n C) (D : Fin r → Finset (Fin n)) (h : ℕ)
    (hc : C ≤ h) (hd : ∑ p, #(D p) ≤ h)
    (ht : ∑ p, #(D p) + (r * (C - 1) + 1) ≤ r * h) :
    ∃ T : Fin n → Finset (Fin r), (∀ i, #(T i) = 0 ∨ #(T i) = 2) ∧
      (∀ i, T i ⊆ L.P i) ∧ (∀ i p, p ∈ T i → i ∉ D p) ∧
      ∀ p, #{i | i ∈ D p ∨ (p ∈ L.P i ∧ p ∉ T i)} ≤ h := by
  classical
  let B (i : Fin n) : Finset (Fin r) := {p ∈ L.P i | i ∉ D p}
  let A : Finset (Fin n) := {i : Fin n | #(B i) % 2 = 1}
  let c (p : Fin r) := h - #(D p)
  have dp (p : Fin r) : #(D p) ≤ h :=
    (single_le_sum (f := fun q ↦ #(D q)) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)).trans hd
  have hall (U : Finset (Fin r)) : #{i ∈ A | B i ⊆ U} ≤ ∑ p ∈ U, c p := by
    let I : Finset (Fin n) := {i | (L.P i).Nonempty ∧ L.P i ⊆ U}
    have bound : #{i ∈ A | B i ⊆ U} + ∑ p ∈ U, #(D p) ≤ ∑ p, #(D p) + #I := by
      rw [transpose, transpose univ D]
      unfold A I
      rw [filter_filter, card_filter, card_filter (s := univ) (p := fun i ↦ (L.P i).Nonempty ∧ L.P i ⊆ U), ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have sub : {p ∈ U | i ∈ D p} ⊆ {p ∈ (univ : Finset (Fin r)) | i ∈ D p} := by
        intro p hp
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      have le := card_le_card sub
      by_cases ha : #(B i) % 2 = 1 ∧ B i ⊆ U
      · have ne : (L.P i).Nonempty := by
          have := ha.1
          obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #(B i) by omega)
          exact ⟨p, (mem_filter.mp hp).1⟩
        by_cases hi : L.P i ⊆ U
        · simp only [ite_eq_left ha, ite_eq_left (And.intro ne hi)]
          omega
        obtain ⟨p,hp,hu⟩ := not_subset.mp hi
        have del : i ∈ D p := by
          by_contra hn
          exact hu (ha.2 (mem_filter.mpr ⟨hp,hn⟩))
        have lt := card_lt_card (show {p ∈ U | i ∈ D p} ⊂ {p ∈ (univ : Finset (Fin r)) | i ∈ D p} from
          ⟨sub, fun e ↦ hu (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ _,del⟩))).1⟩)
        simp only [ite_eq_left ha]
        split <;> omega
      · simp only [ite_eq_right ha]
        omega
    have eq : ∑ p ∈ U, c p + ∑ p ∈ U, #(D p) = #U * h := by
      rw [← sum_add_distrib]
      simp [c, Nat.sub_add_cancel (dp _)]
    by_cases he : U.Nonempty
    · by_cases hu : U = univ
      · subst U
        simp [I, L.total] at bound eq ⊢
        omega
      have le : #I ≤ (#U - 1) * h :=
        (L.localBound U he hu).trans (Nat.mul_le_mul_left _ hc)
      have pos := card_pos.mpr he
      rw [Nat.sub_mul, one_mul] at le
      have := Nat.mul_le_mul_right h pos
      simp at this
      omega
    · rw [not_nonempty_iff_eq_empty.mp he]
      have no (i : Fin n) (hi : i ∈ A) : ¬ B i ⊆ ∅ := by
        have := (mem_filter.mp hi).2
        intro e
        rw [subset_empty.mp e] at this
        simp at this
      rw [filter_false_of_mem no]; simp
  obtain ⟨f, hf, cap⟩ := assign A B c hall
  let T (i : Fin n) := if hi : i ∈ A then (B i).erase (f ⟨i,hi⟩) else B i
  have sub (i) : T i ⊆ B i := by unfold T; split; exact erase_subset _ _; exact Subset.rfl
  refine ⟨T, fun i ↦ ?_, fun i p hp ↦ (mem_filter.mp (sub i hp)).1,
    fun i p hp ↦ (mem_filter.mp (sub i hp)).2, fun p ↦ ?_⟩
  · have := card_le_card (show B i ⊆ L.P i from filter_subset _ _)
    have := L.size i
    unfold T
    split
    · rename_i hi
      rw [card_erase_of_mem (hf ⟨i,hi⟩)]
      have odd : #(B i) % 2 = 1 := (mem_filter.mp hi).2
      have cases : #(B i) = 1 ∨ #(B i) = 3 := by omega
      rcases cases with e|e <;> simp [e]
    · rename_i hi
      simp only [A, mem_filter, mem_univ, true_and] at hi
      omega
  · let F : Finset A := {i | f i = p}
    have incl : {i ∈ (univ : Finset (Fin n)) | i ∈ D p ∨ (p ∈ L.P i ∧ p ∉ T i)} ⊆ D p ∪ F.image Subtype.val := by
      intro i hi
      by_cases hd' : i ∈ D p
      · exact mem_union_left _ hd'
      obtain ⟨hp,hn⟩ := (mem_filter.mp hi).2.resolve_left hd'
      have hb : p ∈ B i := mem_filter.mpr ⟨hp,hd'⟩
      unfold T at hn
      split at hn
      · rename_i ha
        have e : f ⟨i,ha⟩ = p := by
          by_contra hne
          exact hn (mem_erase.mpr ⟨Ne.symm hne,hb⟩)
        exact mem_union_right _ (mem_image.mpr ⟨⟨i,ha⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
      · exact (hn hb).elim
    have le := (card_le_card incl).trans (card_union_le _ _)
    have aux : #(F.image Subtype.val) ≤ h - #(D p) := card_image_le.trans (cap p)
    have := dp p
    omega

end MatchingDeletion.General
