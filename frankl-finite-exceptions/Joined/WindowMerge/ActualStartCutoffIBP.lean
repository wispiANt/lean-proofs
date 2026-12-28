module

public import Joined.WindowMerge.ActualStartJumpTerm
public import Joined.WindowMerge.StartCutoffStep

@[expose] public section

open MeasureTheory Set Finset
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

def actualStartCutoff {n : ℕ} (A : (Fin n → Fin 3) → Prop)
    (x : Fin n → StartOneTriple) (b u : ℝ) : ℝ :=
  parentClipCutoff (fun s => A (fun j => startOneTripleAStrict (x j) s)) b u

def startBJumpValue {n : ℕ} (x : Fin n → StartOneTriple) (B : (Fin n → Fin 3) → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  let s := mergeRelativeMarkTime t (x i)
  let Q := fun j => startOneTripleBStrict s (x j) t
  B (Function.update Q i (mergeAfterBLetter (x i)))-B Q

theorem actual_B_cutoff_pathwise_ibp_integral {n : ℕ} (x : Fin n → StartOneTriple)
    (B : (Fin n → Fin 3) → ℝ) (t b u X : ℝ) (hX : X ∈ Icc b u)
    (horder : Set.InjOn (fun i => mergeRelativeMarkTime t (x i)) ↑(mergeActiveMarks x))
    (hbottom : ∀ i ∈ mergeActiveMarks x, mergeRelativeMarkTime t (x i) ≠ b)
    (W W' : ℝ → ℝ) (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a)
    (hi : IntervalIntegrable W' volume b u) :
    let P (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    W X*P X = W b*P b +
      (∫ s in b..u, if s ≤ X then W' s*P s else 0) +
      ∑ i, if (x i).2.1 ≠ 0 ∧ mergeRelativeMarkTime t (x i) ∈ Ioc b u ∧
        mergeRelativeMarkTime t (x i) < X then W (mergeRelativeMarkTime t (x i))*startBJumpValue x B t i else 0 := by
  classical
  intro P
  let R (i : Fin n) := mergeRelativeMarkTime t (x i)
  let K (i : Fin n) : Prop := i ∈ mergeActiveMarks x ∧ R i ∈ Ioc b u
  let T (i : Fin n) := if K i then R i else b
  let J (i : Fin n) := if K i then startBJumpValue x B t i else 0
  have ht (i : Fin n) : T i ∈ Icc b u := by
    by_cases h : K i
    · simpa only [T,if_pos h] using (show R i ∈ Icc b u from ⟨h.2.1.le,h.2.2⟩)
    · simpa only [T,if_neg h] using (show b ∈ Icc b u from ⟨le_rfl,hX.1.trans hX.2⟩)
  have hP (s : ℝ) (hs : s ∈ Icc b u) : P s = P b+∑ i, if T i < s then J i else 0 := by
    change B (fun j => startOneTripleBStrict s (x j) t) = _
    rw [actual_B_chronological_step_sum t b s hs.1 x B horder]
    congr 1
    simp only [mergeActiveMarks,Finset.sum_filter,show tripleFirst = (0:Fin 3) by decide]
    apply Finset.sum_congr rfl
    intro i _
    have hk : i ∈ mergeActiveMarks x ↔ (x i).2.1 ≠ 0 := by simp [mergeActiveMarks,tripleFirst]
    have he : ((x i).2.1 ≠ 0 ∧ b ≤ R i ∧ R i < s) ↔ K i ∧ R i < s := by
      refine ⟨fun h => ⟨⟨hk.mpr h.1,lt_of_le_of_ne h.2.1 (Ne.symm (hbottom i (hk.mpr h.1))),
        h.2.2.le.trans hs.2⟩,h.2.2⟩,fun h => ⟨hk.mp h.1.1,h.1.2.1.le,h.2⟩⟩
    by_cases h : K i
    · by_cases hlt : R i < s
      · have h0 := he.mpr ⟨h,hlt⟩
        rw [if_pos h0.1,if_pos h0.2]
        simp only [T,J,if_pos h,if_pos hlt,startBJumpValue]
      · have h0 : ¬(b ≤ R i ∧ R i < s) := fun h => hlt h.2
        simp only [R,T,if_pos h,if_neg hlt,if_neg h0,ite_self]
    · have h0 (hb : (x i).2.1 ≠ 0) : ¬(b ≤ R i ∧ R i < s) :=
        fun hh => h (he.mp ⟨hb,hh⟩).1
      by_cases hh : (x i).2.1 ≠ 0
      · have hn : ¬(b ≤ mergeRelativeMarkTime t (x i) ∧ mergeRelativeMarkTime t (x i) < s) := h0 hh
        simp only [J,if_neg h,ite_self,if_pos hh,if_neg hn]
      · simp only [J,if_neg h,ite_self,if_neg hh]
  have hK := start_cutoff_strict_step_ibp_integral T J (P b) b u X hX.1 hX.2 ht W W' hd hi
  rw [← hP X hX] at hK
  have hInt : (∫ s in b..u, if s ≤ X then W' s*(P b+∑ i, if T i < s then J i else 0) else 0) =
      ∫ s in b..u, if s ≤ X then W' s*P s else 0 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (hX.1.trans hX.2)] at hs
    change (if s ≤ X then W' s * (P b+∑ i, if T i < s then J i else 0) else 0) = _
    rw [← hP s hs]
  rw [hK,hInt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = if (x i).2.1 ≠ 0 ∧ R i ∈ Ioc b u ∧ R i < X then _ else 0
  by_cases h : K i
  · have hh : (x i).2.1 ≠ 0 ∧ R i ∈ Ioc b u := ⟨(mem_filter.mp h.1).2,h.2⟩
    by_cases ht : R i < X
    · have hpos : (x i).2.1 ≠ 0 ∧ R i ∈ Ioc b u ∧ R i < X := ⟨hh.1,hh.2,ht⟩
      simp only [T,J,if_pos h,if_pos ht,if_pos hpos]
      rfl
    · have hneg : ¬((x i).2.1 ≠ 0 ∧ R i ∈ Ioc b u ∧ R i < X) := fun h' => ht h'.2.2
      simp only [T,if_pos h,if_neg ht,if_neg hneg]
  · have hh : ¬((x i).2.1 ≠ 0 ∧ R i ∈ Ioc b u ∧ R i < X) :=
      fun h' => h ⟨mem_filter.mpr ⟨mem_univ _,h'.1⟩,h'.2.1⟩
    simp only [J,if_neg h,mul_zero,ite_self,if_neg hh]


/-- The actual chronological path on the start clip has the strict
jump integral through the random cutoff. -/
theorem actual_B_cutoff_pathwise_ibp {n : ℕ} (x : Fin n → StartOneTriple)
    (B : (Fin n → Fin 3) → ℝ) (t b u X : ℝ) (hX : X ∈ Icc b u)
    (horder : Set.InjOn (fun i => mergeRelativeMarkTime t (x i)) ↑(mergeActiveMarks x))
    (hbottom : ∀ i ∈ mergeActiveMarks x, mergeRelativeMarkTime t (x i) ≠ b)
    (W W' : ℝ → ℝ) (hd : ∀ s, HasDerivAt W (W' s) s)
    (hi : IntervalIntegrable W' volume b u) :
    let P (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    W X*P X = W b*P b +
      (∫ s in b..u, if s ≤ X then W' s*P s else 0) +
      ∑ i, if (x i).2.1 ≠ 0 ∧ mergeRelativeMarkTime t (x i) ∈ Ioc b u ∧
        mergeRelativeMarkTime t (x i) < X then W (mergeRelativeMarkTime t (x i))*startBJumpValue x B t i else 0 := by
  exact actual_B_cutoff_pathwise_ibp_integral x B t b u X hX horder hbottom W W'
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi

end
end WindowMerge
