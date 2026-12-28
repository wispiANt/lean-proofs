module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Joined.WindowHomogeneous.PathMono
public import Joined.WindowHomogeneous.PathTranslate

@[expose] public section

/-! The exchange path of a row on one space. Each slot carries a uniform variable `w_i`;
the pair `i < L` is exchanged at time `s` iff `|w_i| < ((sd/l)g_i)₊`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} {v : Fin N → ℝ} {τ s : ℝ}

/-- Lebesgue measure on `[0,1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem unif_lt {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : unif.real {x | |x| < q} = q := by
  have hm : MeasurableSet {x : ℝ | |x| < q} := measurableSet_lt continuous_abs.measurable measurable_const
  unfold unif
  rw [measureReal_restrict_apply hm]
  have : {x : ℝ | |x| < q} ∩ Set.Ico 0 1 = Set.Ico 0 q := by
    ext x; simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Ico]
    constructor
    · rintro ⟨h,h',-⟩; exact ⟨h',by rwa [abs_of_nonneg h'] at h⟩
    · rintro ⟨h,h'⟩; exact ⟨by rwa [abs_of_nonneg h],h,by linarith⟩
  rw [this]; simp [Measure.real,h₀]

theorem unif_ge {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : unif.real {x | ¬ |x| < q} = 1-q := by
  have hm : MeasurableSet {x : ℝ | |x| < q} := measurableSet_lt continuous_abs.measurable measurable_const
  have := probReal_compl_eq_one_sub (μ := unif) hm
  rw [unif_lt h₀ h₁] at this
  exact this

open Classical in
/-- The marks at time `s`. -/
noncomputable def marksAt (v : Fin N → ℝ) (n : ℕ) (p : RowPos d m ≃ Fin N) (w : Fin d → ℝ)
    (s : ℝ) : Marks d n := fun i => decide (|w i.val| < swapProb (pathRate d s) v i.val.val p)

theorem marks_law (h : PathOk d N v τ s) (n : ℕ) (p : RowPos d m ≃ Fin N)
    (F : Marks d n → ℝ) :
    ∫ w, F (marksAt v n p w s) ∂(Measure.pi fun _ : Fin d => unif) =
      ∑ b : Marks d n, markWeight (pathRate d s) v p b*F b := by
  classical
  let P := Measure.pi fun _ : Fin d => unif
  let A (b : Marks d n) (i : Fin d) : Set ℝ := if hi : i ∈ slotSet d (range n) then
    (if b ⟨i,hi⟩ = true then {x | |x| < swapProb (pathRate d s) v i.val p}
      else {x | ¬ |x| < swapProb (pathRate d s) v i.val p}) else Set.univ
  have hA (b : Marks d n) (w : Fin d → ℝ) :
      marksAt v n p w s = b ↔ w ∈ Set.univ.pi (A b) := by
    rw [Set.mem_univ_pi,funext_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ slotSet d (range n)
      · have := h ⟨i,hi⟩
        simp only [A,dite_eq_left hi]
        rw [← this]
        unfold marksAt
        by_cases hq : |w i| < swapProb (pathRate d s) v i.val p
        · simp [hq]
        · rw [ite_eq_right (by simpa using hq)]; exact hq
      · simp [A,hi]
    · rintro h ⟨i,hi⟩
      have := h i
      simp only [A,dite_eq_left hi] at this
      unfold marksAt
      by_cases hb : b ⟨i,hi⟩ = true
      · rw [ite_eq_left hb] at this; rw [hb]; exact decide_eq_true this
      · rw [ite_eq_right hb] at this
        rw [Bool.not_eq_true] at hb; rw [hb]; exact decide_eq_false this
  have hm (b : Marks d n) (i : Fin d) : MeasurableSet (A b i) := by
    unfold A
    split_ifs
    · exact measurableSet_lt continuous_abs.measurable measurable_const
    · exact (measurableSet_lt continuous_abs.measurable measurable_const).compl
    · exact MeasurableSet.univ
  have hP (b : Marks d n) : P.real (Set.univ.pi (A b)) = markWeight (pathRate d s) v p b := by
    unfold P Measure.real
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    change ∏ i, unif.real (A b i) = _
    have h₁ : ∏ i, unif.real (A b i) = ∏ i ∈ slotSet d (range n), unif.real (A b i) :=
      (prod_subset (subset_univ _) fun i _ hi => by simp [A,hi]).symm
    rw [h₁,← prod_coe_sort]
    unfold markWeight
    refine prod_congr rfl fun i _ => ?_
    have hq := h.prob i.val p
    simp only [A,dite_eq_left i.property]
    by_cases hb : b i = true
    · rw [ite_eq_left hb,ite_eq_left hb]; exact unif_lt hq.1 (by linarith)
    · rw [ite_eq_right hb,ite_eq_right hb]; exact unif_ge hq.1 (by linarith)
  have he (w : Fin d → ℝ) : F (marksAt v n p w s) =
      ∑ b : Marks d n, (Set.univ.pi (A b)).indicator (fun _ => F b) w := by
    rw [sum_eq_single (marksAt v n p w s)]
    · rw [Set.indicator_of_mem ((hA _ w).mp rfl)]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb ((hA b w).mpr h).symm) _
    · simp
  simp only [he]
  rw [integral_finsetSum _ fun b _ => (integrable_const _).indicator (.univ_pi (hm b))]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_indicator (.univ_pi (hm b)),setIntegral_const,hP,smul_eq_mul]

/-- The row at time `s`. -/
noncomputable def poolAt (v : Fin N → ℝ) (n : ℕ) (p : RowPos d m ≃ Fin N) (w : Fin d → ℝ)
    (s : ℝ) : Finset (Fin N) := referencePool (swapped (marksAt v n p w s) p)

variable [NeZero d]

theorem label_gap (b : Fin d → Bool) (p : RowPos d m ≃ Fin N) (v : Fin N → ℝ) (i : Fin d) :
    v (slotLabel b p i) = if b i = true then v (slotLabel (fun _ => false) p i)-poolSlot v i.val p
      else v (slotLabel (fun _ => false) p i) := by
  unfold slotLabel poolSlot
  rw [dite_eq_left i.isLt]
  by_cases hb : b i = true <;> simp [hb]

/-- The path only makes left shifts. -/
theorem poolAt_anti {f : Finset (Fin N) → ℝ} (hf : ShiftUp d v f) (n : ℕ)
    (p : RowPos d m ≃ Fin N) (w : Fin d → ℝ) {s s' : ℝ} (hs : s ≤ s') :
    f (poolAt v n p w s') ≤ f (poolAt v n p w s) := by
  unfold poolAt swapped
  rw [reference_pool_after_mark_perm,reference_pool_after_mark_perm]
  refine shift_marks hf p _ _ fun i hi => ?_
  have hS : i ∈ slotSet d (range n) := by
    by_contra h; exact hi (by simp [extendPoolMarks,h])
  have he (s : ℝ) : extendPoolMarks _ (marksAt v n p w s) i = true ↔
      |w i| < swapProb (pathRate d s) v i.val p := by
    simp [extendPoolMarks,hS,marksAt]
  rw [label_gap _ p v i,label_gap (extendPoolMarks _ (marksAt v n p w s)) p v i]
  have key {a : ℝ} (ha : |w i| < swapProb (pathRate d a) v i.val p) :
      |w i| < 10*a*poolSlot v i.val p := by
    unfold swapProb at ha
    rw [rate_eq] at ha
    rcases lt_max_iff.mp ha with h | h
    · exact h
    · exact absurd (abs_nonneg (w i)) (not_le.mpr h)
  have key₂ {a : ℝ} (ha : ¬ |w i| < swapProb (pathRate d a) v i.val p) :
      10*a*poolSlot v i.val p ≤ |w i| := by
    unfold swapProb at ha
    rw [rate_eq] at ha
    exact (le_max_left _ _).trans (not_lt.mp ha)
  have h₀ := abs_nonneg (w i)
  by_cases h₁ : extendPoolMarks _ (marksAt v n p w s) i = true
  · by_cases h₂ : extendPoolMarks _ (marksAt v n p w s') i = true
    · exact absurd (h₂.trans h₁.symm) hi
    · rw [ite_eq_left h₁,ite_eq_right h₂]
      have h₃ := key ((he s).mp h₁)
      have h₄ := key₂ (mt (he s').mpr h₂)
      by_contra h₅
      nlinarith
  · by_cases h₂ : extendPoolMarks _ (marksAt v n p w s') i = true
    · rw [ite_eq_right h₁,ite_eq_left h₂]
      have h₃ := key ((he s').mp h₂)
      have h₄ := key₂ (mt (he s).mpr h₁)
      by_contra h₅
      nlinarith
    · exact absurd (by rw [Bool.not_eq_true] at h₁ h₂; rw [h₁,h₂]) hi

end WindowHomogeneous
