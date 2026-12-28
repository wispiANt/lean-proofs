module

public import Joined.WindowMerge.ChronologicalStepSum
public import Joined.WindowMerge.DistinctMarkTimes

@[expose] public section

open Finset Set MeasureTheory
open scoped BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- At fixed relative time, an AB mark changes B at its absolute
time, while a BO mark changes B at its absolute time minus t. -/
def mergeRelativeMarkTime (t : ℝ) (x : StartOneTriple) : ℝ :=
  if x.2.1 = tripleThird then x.2.2-t else x.2.2

def mergeAfterBLetter (x : StartOneTriple) : Fin 3 :=
  if x.2.1 = tripleSecond then x.1 tripleFirst else x.1 tripleThird

def mergeBLetterState {n : ℕ} (x : Fin n → StartOneTriple)
    (seen : Finset (Fin n)) (i : Fin n) : Fin 3 :=
  if i ∈ seen then mergeAfterBLetter (x i) else (x i).1 tripleSecond

def mergeActiveMarks {n : ℕ} (x : Fin n → StartOneTriple) : Finset (Fin n) :=
  univ.filter (fun i => (x i).2.1 ≠ tripleFirst)

def mergeSeenMarks {n : ℕ} (t : ℝ) (x : Fin n → StartOneTriple) (s : ℝ) : Finset (Fin n) :=
  (mergeActiveMarks x).filter (fun i => mergeRelativeMarkTime t (x i) < s)

theorem merge_B_letter_strict_state {n : ℕ} (t s : ℝ) (x : Fin n → StartOneTriple) :
    (fun i => startOneTripleBStrict s (x i) t) = mergeBLetterState x (mergeSeenMarks t x s) := by
  funext i
  have h : (x i).2.1 = 0 ∨ (x i).2.1 = 1 ∨ (x i).2.1 = 2 := by
    have hh : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    exact hh _
  rcases h with h | h | h
  · simp [startOneTripleBStrict,mergeBLetterState,mergeSeenMarks,mergeActiveMarks,
      tripleFirst,tripleSecond,tripleThird,h]
  · simp [startOneTripleBStrict,mergeBLetterState,mergeSeenMarks,mergeActiveMarks,
      mergeAfterBLetter,mergeRelativeMarkTime,tripleFirst,tripleSecond,tripleThird,h]
  · have he : (x i).2.2-t < s ↔ (x i).2.2 < s+t := sub_lt_iff_lt_add
    simp [startOneTripleBStrict,mergeBLetterState,mergeSeenMarks,mergeActiveMarks,
      mergeAfterBLetter,mergeRelativeMarkTime,tripleFirst,tripleSecond,tripleThird,h,he]

theorem merge_B_insert_seen_mark {n : ℕ} (x : Fin n → StartOneTriple)
    (seen : Finset (Fin n)) (i : Fin n) :
    mergeBLetterState x (insert i seen) =
      Function.update (mergeBLetterState x seen) i (mergeAfterBLetter (x i)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mergeBLetterState]
  · simp [mergeBLetterState,h,Function.update_of_ne]

/-- The actual relative B path telescopes over its active marks.
This identity is valid for any test of the full B row. -/
theorem actual_B_chronological_step_sum {n : ℕ} (t b s : ℝ) (hbs : b ≤ s)
    (x : Fin n → StartOneTriple) (F : (Fin n → Fin 3) → ℝ)
    (horder : Set.InjOn (fun i => mergeRelativeMarkTime t (x i)) ↑(mergeActiveMarks x)) :
    F (fun i => startOneTripleBStrict s (x i) t) = F (fun i => startOneTripleBStrict b (x i) t) +
      ∑ i ∈ (mergeActiveMarks x).filter (fun i => b ≤ mergeRelativeMarkTime t (x i) ∧ mergeRelativeMarkTime t (x i) < s),
        (F (Function.update
          (fun j => startOneTripleBStrict (mergeRelativeMarkTime t (x i)) (x j) t) i (mergeAfterBLetter (x i))) -
        F (fun j => startOneTripleBStrict (mergeRelativeMarkTime t (x i)) (x j) t)) := by
  simpa only [merge_B_letter_strict_state,mergeSeenMarks,merge_B_insert_seen_mark] using
    chronological_strict_step_sum_on (mergeActiveMarks x)
      (fun i => mergeRelativeMarkTime t (x i)) horder (fun S => F (mergeBLetterState x S)) b s hbs

/-- The ordering required by the actual-path telescoping identity
holds almost surely under the continuous product law. -/
theorem actual_B_chronological_order_ae {n : ℕ} (v : Fin (n+1) → Fin 3 → ℝ)
    (κ L R t : ℝ) :
    ∀ᵐ x ∂MeasureTheory.Measure.pi (fun j => startOneTripleMeasure (v j) κ L R),
      Set.InjOn (fun i => mergeRelativeMarkTime t (x i)) ↑(mergeActiveMarks x) := by
  let offset (i : Fin 3) := if i = tripleThird then t else 0
  have he (x : StartOneTriple) : mergeRelativeMarkTime t x = x.2.2-offset x.2.1 := by
    by_cases h : x.2.1 = tripleThird <;> simp [mergeRelativeMarkTime,offset,h]
  have hU (j : Fin n) : Measurable (fun x : Fin n → StartOneTriple => mergeRelativeMarkTime t (x j)) := by
    simp_rw [he]
    have h : Measurable (fun x : Fin n → StartOneTriple => x j) := measurable_pi_apply j
    exact (measurable_snd.comp (measurable_snd.comp h)).sub
      ((measurable_of_finite offset).comp (measurable_fst.comp (measurable_snd.comp h)))
  have hAE (i : Fin (n+1)) (j : Fin n) :=
    shifted_product_mark_avoidance v κ L R i offset _ (hU j)
  have ha : ∀ᵐ x ∂Measure.pi (fun j => startOneTripleMeasure (v j) κ L R),
      ∀ (i : Fin (n+1)) (j : Fin n),
        ¬((x i).2.1 ≠ 0 ∧ (x i).2.2-offset (x i).2.1 = mergeRelativeMarkTime t (x (i.succAbove j))) := by
    simp only [Filter.eventually_all]
    exact hAE
  filter_upwards [ha] with x h
  intro i hi j _ hij
  by_contra hc
  obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq (Ne.symm hc)
  rw [← hp] at hij
  change mergeRelativeMarkTime t (x i) = mergeRelativeMarkTime t (x (i.succAbove p)) at hij
  rw [he (x i)] at hij
  exact h i p ⟨(mem_filter.mp hi).2,hij⟩

end
end WindowMerge
