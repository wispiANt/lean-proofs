module

public import Greedy

@[expose] public section

open Finset
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} [DecidableEq V] {root : Finset V → ℝ} {time : V → ℝ}
    {Q : Finset V} {L : List V} {i : V}

lemma before_mono (Q : Finset V) (L : List V) {u v : ℝ} (h : u ≤ v) :
    before root time Q u L ⊆ before root time Q v L := by
  have h0 (P : Finset V) (l : List V) : P ⊆ before root time P v l := by
    induction l generalizing P with
    | nil => exact Subset.rfl
    | cons a l ih =>
      rw [before]
      split
      · exact (step_sub _ _ _ _).trans (ih _)
      · exact Subset.rfl
  induction L generalizing Q with
  | nil => exact Subset.rfl
  | cons a L ih =>
    by_cases ha : time a ≤ u
    · rw [before,before,ite_eq_left ha,ite_eq_left (ha.trans h)]
      exact ih _
    · rw [before,ite_eq_right ha]
      exact h0 _ _

lemma before_time {v : ℝ} (h : i ∈ before root time Q v L) (hi : i ∉ Q) : time i ≤ v := by
  induction L generalizing Q with
  | nil => exact (hi h).elim
  | cons a L ih =>
    rw [before] at h
    split at h
    · by_cases he : i ∈ step root time Q a
      · unfold step at he
        split at he
        · rwa [(mem_insert.mp he).resolve_right hi]
        · contradiction
      exact ih h he
    · contradiction

lemma accepted_before {v : ℝ} (h : i ∈ run root time Q L) (ht : time i ≤ v)
    (ord : Ordered time L) : i ∈ before root time Q v L := by
  induction L generalizing Q with
  | nil => exact h
  | cons a L ih =>
    obtain ⟨ho,hl⟩ := List.pairwise_cons.mp ord
    rw [before]
    split
    · exact ih h hl
    · rename_i hn
      by_contra hq
      have : ∀ l : List V, ∀ q : Finset V, i ∉ l → i ∉ q → i ∉ run root time q l := by
        intro l
        induction l with
        | nil => exact fun _ _ h => h
        | cons b l ih =>
          intro q h1 h2
          rw [run]
          simp only [List.mem_cons, not_or] at h1
          apply ih _ h1.2
          unfold step
          split <;> simp [h1.1,h2]
      apply this (a::L) Q _ hq h
      intro h'
      rcases List.mem_cons.mp h' with he | he
      · subst i; contradiction
      · exact hn ((ho i he).trans ht)

/-- The threshold is the maximum of the forced threshold and the last
clock of F, whenever all of F is present at the old crossing. Expressed
as an equivalence for upper bounds to include F = ∅. -/
theorem force_threshold (anti : Antitone root) (ord : Ordered time L)
    (F D : Finset V) (hf : F ⊆ before root time Q (threshold root time i Q L) L)
    (hF : Disjoint F Q) (hd : Disjoint D (run root time Q L)) (v : ℝ) :
    let L' := L.filter (fun a => decide (a ∉ F ∪ D))
    threshold root time i Q L ≤ v ↔
      threshold root time i (F ∪ Q) L' ≤ v ∧ ∀ a ∈ F, time a ≤ v := by
  obtain ⟨_,he⟩ := force anti ord Q F D (hf.trans (before_sub _ _ _ _ _)) hd
  dsimp only
  rw [crossing anti i (F ∪ Q), he]
  constructor
  · intro h
    refine ⟨?_,fun a ha => (before_time (hf ha) (disjoint_left.mp hF ha)).trans h⟩
    rw [union_eq_right.mpr (hf.trans (before_mono Q L h))]
    exact (crossing anti i Q L v).mp h
  · rintro ⟨h,hv⟩
    have hsub : F ⊆ before root time Q v L := fun a ha =>
      accepted_before (before_sub _ _ _ _ _ (hf ha)) (hv a ha) ord
    rw [union_eq_right.mpr hsub] at h
    exact (crossing anti i Q L v).mpr h

end TwoColours.Greedy
