module

public import Event
public import Split
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace TwoColours.Greedy
variable {V : Type} [DecidableEq V] {root : Finset V → ℝ} {time σ : V → ℝ}

lemma outside (root : Finset V → ℝ) (L : List V) (h : ∀ a ∈ L, time a = σ a)
    (Q : Finset V) : run root time Q L = run root σ Q L ∧
      ∀ i, threshold root time i Q L = threshold root σ i Q L := by
  induction L generalizing Q with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a L ih =>
    have he : step root time Q a = step root σ Q a := by rw [step,step,h a (by simp)]
    obtain ⟨hr,ht⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (step root σ Q a)
    refine ⟨by rw [run,run,he,hr],fun i => ?_⟩
    rw [threshold,threshold,he,ht,h a (by simp)]

variable [Fintype V]
def iid (μ : Measure ℝ) := Measure.pi (fun _ : V => μ)

theorem rectangle_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (J D : Finset V) (hd : Disjoint J D) (p : ℝ) (l : V → ℝ) (E : Set (V → ℝ))
    (he : ∀ t ∈ E, (∀ i ∈ J, t i ≤ p) ∧ ∀ i ∈ D, l i ≤ t i) :
    (iid μ E).toReal ≤ (μ (Set.Iic p)).toReal ^ J.card *
      ∏ i ∈ D, (μ (Set.Ici (l i))).toReal := by
  let box := fun i => if i ∈ J then Set.Iic p else if i ∈ D then Set.Ici (l i) else Set.univ
  have sub : E ⊆ Set.univ.pi box := by
    intro t ht
    refine Set.mem_univ_pi.mpr fun i => ?_
    unfold box
    split
    · exact (he t ht).1 i (by assumption)
    split
    · exact (he t ht).2 i (by assumption)
    · exact Set.mem_univ _
  unfold iid
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sub)).trans ?_
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  let g := fun i => (μ (box i)).toReal
  have h : ∏ i, g i = ∏ i ∈ J ∪ D, g i := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ hi
    simp only [mem_union,not_or] at hi
    simp [g,box,hi.1,hi.2]
  change ∏ i, g i ≤ _
  rw [h,prod_union hd, ← prod_const]
  apply le_of_eq
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · simp [g,box,hi]
  · simp [g,box,hi,disjoint_right.mp hd hi]

/-- The clocks in U are resampled with product law μ. All other
times and the filtered list are fixed. E may be just a subset of
the event of accepting J. Even outer probability suffices here. -/
theorem conditional_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (anti : Antitone root) (U J : Finset V) (σ : V → ℝ) (L : List V) (E : Set (V → ℝ))
    (he : ∀ t ∈ E, ∃ (τ : V → ℝ) (l : List V),
      (∀ a ∈ U, τ a = t a) ∧ (∀ a ∈ L, τ a = σ a) ∧
      Ordered τ l ∧ (∀ i ∈ U, i ∈ l) ∧ l.filter (fun i => decide (i ∉ U)) = L ∧
      run root τ ∅ l ∩ U = J) :
    (iid μ E).toReal ≤ (μ (Set.Iic (root (run root σ J L)))).toReal ^ J.card *
      ∏ i ∈ U \ J, (μ (Set.Ici (threshold root σ i J L))).toReal := by
  apply rectangle_probability μ J (U \ J) (disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi)
  intro t ht
  obtain ⟨τ,l,hin,hout,ho,hc,hl,hj⟩ := he t ht
  have h := rectangle anti ho U J hc (disjoint_empty_right U) hj
  rw [hl,union_empty] at h
  obtain ⟨hr,hth⟩ := outside root L hout J
  obtain ⟨_,ha,hb⟩ := h
  constructor
  · intro i hi
    have hu : i ∈ U := (mem_inter.mp (hj.symm ▸ hi : i ∈ run root τ ∅ l ∩ U)).2
    rw [← hin i hu,← hr]; exact ha i hi
  · intro i hi
    rw [← hin i (mem_sdiff.mp hi).1,← hth]
    exact hb i hi

end TwoColours.Greedy
