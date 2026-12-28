module

public import Joined.WindowHomogeneous.ThresholdMoment
public import Joined.WindowMerge.ResetMergeRead
public import Joined.WindowMerge.ResetSignedRandomRead
public import Joined.WindowPair.RowRead
public import Joined.WindowPair.StartSlots

@[expose] public section

/-! 12.4(d) for the two rows of a pair: along the path the scores follow the time up to an error
with fourth moment `O(τ²)`, also at random times. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology ENNReal

attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {l u : ℝ} {v : Fin N → ℝ} {J : Finset (Fin d)}

theorem letterRow_score {S : Finset (PPos d k)} {p : J → PPos d k}
    (hS : ∀ (i : J) x, slotPos (i,x) ∈ S → slotPos (i,x) ∈ univ.image p)
    (e : PPos d k ≃ Fin N) (x : J → Fin 3) : setScore v (letterRow S p e x) =
      ∑ q ∈ S \ univ.image p, v (e q)+∑ i, v (e (slotPos (i,x i))) := by
  unfold setScore letterRow slotRead
  rw [sum_union,sum_map,sum_image]
  · rfl
  · intro i _ j _ h
    exact congrArg Prod.fst (slotPos.injective (e.injective h))
  · refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hz
    obtain ⟨i,-,hi⟩ := mem_image.mp hz'
    have : slotPos (i,x i) = q := e.injective hi
    exact (mem_sdiff.mp hq).2 (this ▸ hS i (x i) (this ▸ (mem_sdiff.mp hq).1))

/-- The contribution of a mark to the chronological error. -/
theorem edge_term {δ s : ℝ} {w : ℝ × ℝ} (h : EdgeGood u δ w) (hs : |s| ≤ u) :
    (if Moved w s then δ else 0) = if 0 ≤ s then (if w.1 < s then max δ 0 else 0)
      else -(if w.2 ≤ -s then max (-δ) 0 else 0) := by
  have h₀ := abs_le.mp hs
  have hu : 0 ≤ u := (abs_nonneg _).trans hs
  rcases lt_trichotomy s 0 with hn|rfl|hp
  · rw [if_neg (not_le.mpr hn)]
    have hm : Moved w s ↔ w.2 ≤ -s := by unfold Moved; rw [if_neg hn.not_gt]
    by_cases h₁ : w.2 ≤ -s
    · rw [if_pos (hm.mpr h₁),if_pos h₁]
      rcases h with h|⟨-,-,h⟩|⟨h,-,-⟩
      · rw [h] at h₁; simp only [noMark] at h₁; linarith
      · rw [h] at h₁; linarith
      · rw [max_eq_left (by linarith)]; ring
    · rw [if_neg (mt hm.mp h₁),if_neg h₁,neg_zero]
  · have h₁ := h.pos₁ hu
    rw [if_pos le_rfl,if_neg (not_lt.mpr h₁.le),if_neg (h.not_moved_zero hu)]
  · rw [if_pos hp.le]
    have hm : Moved w s ↔ w.1 < s := by unfold Moved; rw [if_pos hp]
    by_cases h₁ : w.1 < s
    · rw [if_pos (hm.mpr h₁),if_pos h₁]
      rcases h with h|⟨h,-,-⟩|⟨-,h,-⟩
      · rw [h] at h₁; simp only [noMark] at h₁; linarith
      · rw [max_eq_left h.le]
      · rw [h] at h₁; linarith
    · rw [if_neg (mt hm.mp h₁),if_neg h₁]

theorem edge_error {ι : Type} [Fintype ι] {δ : ι → ℝ} {w : ι → ℝ × ℝ} {s : ℝ}
    (h : ∀ i, EdgeGood u (δ i) (w i)) (hs : |s| ≤ u) :
    continuousChronologicalError (fun i => max (δ i) 0) (fun i => max (-(δ i)) 0) w s =
      (∑ i, if Moved (w i) s then δ i else 0)-s := by
  simp only [fun i => edge_term (h i) hs]
  unfold continuousChronologicalError continuousForwardError
  split_ifs
  · rfl
  · rw [sum_neg_distrib]; ring

variable {x : PState d k N l}

/-- The score of the middle row at the times `(s,z)`. -/
theorem StateGood.scoreB (h : StateGood v u x) {s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) :
    setScore v (stateB x s z) = setScore v (stateB x 0 0)+s-z+continuousMiddleRowError v x s z := by
  have hu : 0 ≤ u := (abs_nonneg _).trans hs
  have h₀ : |(0:ℝ)| ≤ u := by rwa [abs_zero]
  have e₁ : continuousMiddleRowError v x s z =
      ((∑ i, if Moved (x.2 i).1 s then v (x.1.2 (aPos i))-v (x.1.2 (bPos i)) else 0)-s)-
      ((∑ i, if Moved (x.2 i).2 z then v (x.1.2 (bPos i))-v (x.1.2 (oPos i)) else 0)-z) := by
    rw [← edge_error (fun i => (h i).1) hs,← edge_error (fun i => (h i).2.1) hz]
    unfold continuousMiddleRowError continuousMergeEdge
    have r (a b : Fin N) : (-v) a-(-v) b = -(v a-v b) := by simp only [Pi.neg_apply]; ring
    have g₁ (w : Fin N → ℝ) : continuousPoolGap w
        (continuousMergeReferenceOrder (mergeABOrder d (Fin 0) (Fin 0) (Fin k)) x.1) =
          fun i => max (w (x.1.2 (aPos i))-w (x.1.2 (bPos i))) 0 := funext fun i => gap_AB w x.1 i
    have g₂ (w : Fin N → ℝ) : continuousPoolGap w
        (continuousMergeReferenceOrder (mergeBOOrder d (Fin 0) (Fin 0) (Fin k)) x.1) =
          fun i => max (w (x.1.2 (bPos i))-w (x.1.2 (oPos i))) 0 := funext fun i => gap_BO w x.1 i
    simp only [g₁,g₂,r]
    rfl
  rw [e₁,h.rowB_letters hs hz,h.rowB_letters h₀ h₀,letterRow_score slots_rowB,
    letterRow_score slots_rowB]
  have e₂ : (∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 s then 0 else
      if Moved (x.2 i).2 z then 2 else 1)))) =
      (∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 0 then 0 else if Moved (x.2 i).2 0 then 2 else 1))))+
      (∑ i, if Moved (x.2 i).1 s then v (x.1.2 (aPos i))-v (x.1.2 (bPos i)) else 0)-
      ∑ i, if Moved (x.2 i).2 z then v (x.1.2 (bPos i))-v (x.1.2 (oPos i)) else 0 := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₁ := (h i).1.not_moved_zero hu
    have h₂ := (h i).2.1.not_moved_zero hu
    have h₃ := h.excl hs hz i
    simp only [h₁,h₂,if_false]
    by_cases m₁ : Moved (x.2 i).1 s
    · have m₂ : ¬Moved (x.2 i).2 z := fun m => h₃ ⟨m₁,m⟩
      simp only [m₁,m₂,if_true,if_false,slotPos_a,slotPos_b]; ring
    · by_cases m₂ : Moved (x.2 i).2 z
      · simp only [m₁,m₂,if_true,if_false,slotPos_b,slotPos_o]; ring
      · simp only [m₁,m₂,if_false,slotPos_b]; ring
  rw [e₂]; ring

/-- The score of the row `A`, by the error of the middle row at the times `(s,0)`. -/
theorem StateGood.scoreA (h : StateGood v u x) {s : ℝ} (hs : |s| ≤ u) :
    setScore v (stateA x s) = setScore v (stateA x 0)-s-continuousMiddleRowError v x s 0 := by
  have hu : 0 ≤ u := (abs_nonneg _).trans hs
  have h₀ : |(0:ℝ)| ≤ u := by rwa [abs_zero]
  have e₁ := h.scoreB hs h₀
  rw [h.rowB_letters hs h₀,h.rowB_letters h₀ h₀,letterRow_score slots_rowB,
    letterRow_score slots_rowB] at e₁
  unfold stateA
  rw [path_letters (p := aPos) (q := bPos) pairPos.inja pairPos.ha (a := 0) (b := 1) (fun _ => rfl)
      fun _ => rfl,path_letters (p := aPos) (q := bPos) pairPos.inja pairPos.ha (a := 0) (b := 1)
      (fun _ => rfl) fun _ => rfl,letterRow_score slots_rowA,letterRow_score slots_rowA]
  have e₂ : (∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 s then 1 else 0))))+
      (∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 s then 0 else if Moved (x.2 i).2 0 then 2 else 1)))) =
      (∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 0 then 1 else 0))))+
      ∑ i, v (x.1.2 (slotPos (i,if Moved (x.2 i).1 0 then 0 else if Moved (x.2 i).2 0 then 2 else 1))) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₁ := (h i).1.not_moved_zero hu
    have h₂ := (h i).2.1.not_moved_zero hu
    simp only [h₁,h₂,if_false]
    by_cases m₁ : Moved (x.2 i).1 s
    · simp only [m₁,if_true]; ring
    · simp only [m₁,if_false]
  linarith

end WindowPair
