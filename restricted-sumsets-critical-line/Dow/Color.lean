module

public import Dow.Basic

@[expose] public section

/-! Outgoing-weight coloring for the exceptional labels. -/

open Finset
namespace Dow

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G]

/-- The shifts are indexed: two equal shifts at different indices already violate this. -/
def DistinctSums (v : ι → G) (s : Finset ι) : Prop :=
  ∀ A ⊆ s, ∀ B ⊆ s, ∑ j ∈ A, v j = ∑ j ∈ B, v j → A = B

lemma cost_sub (L : G → ℕ) (h0 : L 0 = 0)
    (hn : ∀ x, L (-x) = L x) (ha : ∀ x y, L (x + y) ≤ L x + L y)
    (v : ι → G) (s A B : Finset ι) (hA : A ⊆ s) (hB : B ⊆ s) :
    L ((∑ j ∈ A, v j) - ∑ j ∈ B, v j) ≤ ∑ j ∈ s, L (v j) := by
  have aux (T : Finset ι) (hT : T ⊆ s) :
      ∑ j ∈ T, v j = ∑ j ∈ s, if j ∈ T then v j else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
  rw [aux A hA, aux B hB, ← sum_sub_distrib]
  clear hA hB aux
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine (ha _ _).trans (Nat.add_le_add ?_ ih)
    by_cases h : i ∈ A <;> by_cases h' : i ∈ B <;> simp [h, h', h0, hn]

private lemma distinct_insert (v : ι → G) {s : Finset ι} {i : ι}
    (hs : DistinctSums v s) (L : G → ℕ) (h0 : L 0 = 0)
    (hn : ∀ x, L (-x) = L x) (ha : ∀ x y, L (x + y) ≤ L x + L y)
    (hlt : ∑ j ∈ s, L (v j) < L (v i)) :
    DistinctSums v (insert i s) := by
  have cross (A B : Finset ι) (hA : A ⊆ s) (hB : B ⊆ s)
      (heq : v i + ∑ j ∈ A, v j = ∑ j ∈ B, v j) : False := by
    have h := cost_sub L h0 hn ha v s B A hB hA
    rw [← heq, add_sub_cancel_right] at h
    exact hlt.not_ge h
  intro A hA B hB heq
  have aux (T : Finset ι) (ht : T ⊆ insert i s) : T.erase i ⊆ s := by
    intro j hj
    exact (mem_insert.mp (ht (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
  have a := aux A hA
  have b := aux B hB
  by_cases ia : i ∈ A
  · rw [← add_sum_erase A v ia] at heq
    by_cases ib : i ∈ B
    · rw [← add_sum_erase B v ib] at heq
      simpa [ia, ib] using congrArg (insert i) (hs _ a _ b (add_left_cancel heq))
    · rw [erase_eq_of_notMem ib] at b
      exact (cross _ _ a b heq).elim
  · rw [erase_eq_of_notMem ia] at a
    by_cases ib : i ∈ B
    · rw [← add_sum_erase B v ib] at heq
      exact (cross _ _ b a heq.symm).elim
    · rw [erase_eq_of_notMem ib] at b
      exact hs _ a _ b heq

private lemma light_row (s : Finset ι) (hs : s.Nonempty) (w : ι → ι → ℕ) (b : ι → ℕ) (k : ℕ)
    (h : ∀ j ∈ s, ∑ i ∈ s.erase j, w i j < k * b j) :
    ∃ i ∈ s, ∑ j ∈ s.erase i, w i j < k * b i := by
  have hsum := sum_lt_sum_of_nonempty hs h
  have swap : ∑ j ∈ s, ∑ i ∈ s.erase j, w i j =
      ∑ i ∈ s, ∑ j ∈ s.erase i, w i j := by
    simp_rw [← filter_ne', sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]
  rw [swap] at hsum
  by_contra! h'
  exact hsum.not_ge (sum_le_sum h')

/-- Only the outgoing charges to previously colored vertices are needed.
The column inequalities survive restriction, so there is always a light row. -/
theorem weighted_colors (s : Finset ι) (w : ι → ι → ℕ) (b : ι → ℕ) {k : ℕ}
    (hk : 0 < k) (h : ∀ j ∈ s, ∑ i ∈ s.erase j, w i j < k * b j) :
    ∃ c : ι → Fin k, ∀ T ⊆ s, T.Nonempty → (∀ i ∈ T, ∀ j ∈ T, c i = c j) →
      ∃ i ∈ T, ∑ j ∈ T.erase i, w i j < b i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    obtain ⟨i, hi, hrow⟩ := light_row s hs w b k h
    obtain ⟨c, hc⟩ := ih (s.erase i) (erase_ssubset hi) (by
      intro j hj
      refine lt_of_le_of_lt ?_ (h j (mem_of_mem_erase hj))
      exact sum_le_sum_of_subset (erase_subset_erase _ (erase_subset _ _)))
    have hcolor : ∃ d : Fin k,
        ∑ j ∈ (s.erase i).filter (fun j => c j = d), w i j < b i := by
      by_contra! hbad
      have ht := sum_le_sum (s := univ) (fun d _ => hbad d)
      rw [sum_fiberwise, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
      exact hrow.not_ge ht
    obtain ⟨d, hd⟩ := hcolor
    refine ⟨Function.update c i d, ?_⟩
    intro T hT ht hmono
    by_cases hiT : i ∈ T
    · refine ⟨i, hiT, lt_of_le_of_lt (sum_le_sum_of_subset ?_) hd⟩
      intro j hj
      have hji := ne_of_mem_erase hj
      have hm := hmono j (mem_of_mem_erase hj) i hiT
      exact mem_filter.mpr ⟨erase_subset_erase i hT hj, by simpa [hji] using hm⟩
    · have ne : ∀ j ∈ T, j ≠ i := fun j hj e => hiT (e ▸ hj)
      refine hc T (fun j hj => mem_erase.mpr ⟨ne j hj, hT hj⟩) ht ?_
      intro j hj l hl
      simpa [ne j hj, ne l hl] using hmono j hj l hl

variable [DecidableEq G]

theorem outgoing_colors (s : Finset ι) (E : ι → Finset G) (v : ι → G) {k : ℕ}
    (hk : 0 < k)
    (h : ∀ j ∈ s, ∑ i ∈ s.erase j, loss (E i) (v j) < k * loss (E j) (v j)) :
    ∃ c : ι → Fin k, ∀ d, DistinctSums v (s.filter fun i => c i = d) := by
  obtain ⟨c, hc⟩ := weighted_colors s (fun i j => loss (E i) (v j))
    (fun i => loss (E i) (v i)) hk h
  refine ⟨c, fun d => ?_⟩
  suffices ∀ T ⊆ s.filter (fun i => c i = d), DistinctSums v T from this _ Subset.rfl
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | ht
    · simp [DistinctSums]
    obtain ⟨i, hi, hrow⟩ := hc T (hT.trans (filter_subset ..)) ht (by
      intro i hi j hj
      exact (mem_filter.mp (hT hi)).2.trans (mem_filter.mp (hT hj)).2.symm)
    have hrec := ih _ (erase_ssubset hi) ((erase_subset _ _).trans hT)
    simpa [hi] using distinct_insert v hrec (loss (E i)) (loss_zero _) (loss_neg _) (loss_add _) hrow

variable [Fintype G]

omit [DecidableEq ι] [DecidableEq G] in
theorem DistinctSums.card_le_log {s : Finset ι} {v : ι → G} (h : DistinctSums v s) :
    s.card ≤ Nat.log 2 (Fintype.card G) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← card_powerset, ← card_univ]
  exact card_le_card_of_injOn (fun A => ∑ j ∈ A, v j) (fun _ _ => mem_univ _)
    (fun A ha B hb => h A (mem_powerset.mp ha) B (mem_powerset.mp hb))

theorem outgoing_card (s : Finset ι) (E : ι → Finset G) (v : ι → G) {k : ℕ}
    (hk : 0 < k)
    (h : ∀ j ∈ s, ∑ i ∈ s.erase j, loss (E i) (v j) < k * loss (E j) (v j)) :
    s.card ≤ k * Nat.log 2 (Fintype.card G) := by
  obtain ⟨c, hc⟩ := outgoing_colors s E v hk h
  have ht := sum_le_sum (s := univ) (fun d _ => (hc d).card_le_log)
  rw [sum_card_fiberwise_eq_card_filter] at ht
  simpa using ht

omit [Fintype G] in
lemma loss_sum (X : Finset G) (s : Finset ι) (v : ι → G) :
    loss X (∑ i ∈ s, v i) ≤ ∑ i ∈ s, loss X (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [loss_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (loss_add _ _ _).trans (Nat.add_le_add_left ih _)

end Dow
