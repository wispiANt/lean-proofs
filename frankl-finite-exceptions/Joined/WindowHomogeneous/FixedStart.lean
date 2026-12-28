module

public import Joined.WindowHomogeneous.FixedRows

@[expose] public section

/-! The scores of the two groups at time zero are `⟨u,Z⟩` and `⟨w,Z⟩`, the input of 15.2 and 15.3. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b : ℕ}

/-- The score of the first group outside the marked triples. -/
def baseLeft {n : ℕ} (slot : Fin n × Fin 3 ↪ MergePos N d a b) (p : MergePos N d a b ≃ Fin N)
    (v : Fin N → ℝ) : ℝ :=
  (∑ j : Fin (pairsOf d a) ⊕ InRest d a, v (p (.inl j)))-(∑ i, v (p (slot (i,0))))

def baseRight {n : ℕ} (slot : Fin n × Fin 3 ↪ MergePos N d a b) (p : MergePos N d a b ≃ Fin N)
    (v : Fin N → ℝ) : ℝ :=
  (∑ j : Fin (pairsOf d b) ⊕ InRest d b, v (p (.inr (.inl j))))-(∑ i, v (p (slot (i,1))))

theorem shared_left {n : ℕ} (f : ℕ → Fin (pairsOf d a) ⊕ InRest d a)
    (g : ℕ → Fin (pairsOf d b) ⊕ InRest d b)
    (o : ℕ → ReservoirOutside (pairsOf d a) (pairsOf d b) (Fin 0) (Fin 0) (FarRest N d a b))
    (hf : Set.InjOn f (Finset.range n : Set ℕ)) (hg : Set.InjOn g (Finset.range n : Set ℕ))
    (ho : Set.InjOn o (Finset.range n : Set ℕ)) (i : Fin n) (j : Fin 3) :
    ((∃ x, sharedTripleSlots f g o n hf hg ho (i,j) = .inl x) ↔ j = 0) ∧
    ((∃ x, sharedTripleSlots f g o n hf hg ho (i,j) = .inr (.inl x)) ↔ j = 1) := by
  fin_cases j <;>
    simp [sharedTripleSlots,tripleFirst,tripleSecond]

theorem start_scores {n : ℕ} (e p : MergePos N d a b ≃ Fin N)
    (slot : Fin n × Fin 3 ↪ MergePos N d a b)
    (hs : ∀ i j, ((∃ x, slot (i,j) = .inl x) ↔ j = 0) ∧
      ((∃ x, slot (i,j) = .inr (.inl x)) ↔ j = 1))
    (v : Fin N → ℝ) (x : Fin (n+1) → StartOneTriple) :
    let π := e.symm.trans ((permuteMarkedPositions slot
      (fun i => strictReadOrientation 0 0 (x i.succ))).trans p)
    let Z := (WithLp.toLp 2 (fun i => Window.score v ((mergeRows e i).image π)) :
      EuclideanSpace ℝ (Fin (a+b)))
    (slotScore (paddedScores slot p v) (baseLeft slot p v) (fun i => startOneTripleAStrict (x i) 0),
      slotScore (paddedScores slot p v) (baseRight slot p v)
        (fun i => startOneTripleBStrict 0 (x i) 0)) =
      (inner ℝ (blockVec (leftRows a b)) Z,inner ℝ (blockVec (rightRows a b)) Z) := by
  intro π Z
  have h₁ := padded_block_projection slot p e (mergeRows e) (mergeRows_mem e) (leftRows a b) 0 v
    (fun i j => mem_left.trans (hs i j).1) (fun i => strictReadOrientation 0 0 (x i.succ))
    (fun i => startOneTripleAStrict (x i) 0) (fun i => strict_read_orientation_left 0 0 _)
  have h₂ := padded_block_projection slot p e (mergeRows e) (mergeRows_mem e) (rightRows a b) 1 v
    (fun i j => mem_right.trans (hs i j).2) (fun i => strictReadOrientation 0 0 (x i.succ))
    (fun i => startOneTripleBStrict 0 (x i) 0) (fun i => strict_read_orientation_right 0 0 _)
  have e₁ := left_sum e (fun q => v (p q))
  have e₂ := right_sum e (fun q => v (p q))
  dsimp only at h₁ h₂ e₁ e₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact Prod.ext h₁ h₂

end
end WindowHomogeneous
