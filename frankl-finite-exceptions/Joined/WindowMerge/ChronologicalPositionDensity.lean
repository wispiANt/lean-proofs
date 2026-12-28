module

public import Joined.WindowMerge.ChronologicalOrientationProduct

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- Split the positions into their marked triples and their unmarked complement. -/
def markedPositionReindex {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P) :
    ((Fin n × Fin 3) ⊕ ((Set.range slot)ᶜ : Set P)) ≃ P := by
  classical
  exact ((Equiv.ofInjective slot slot.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range slot))

/-- Apply the orientation permutation on each of the marked triples only. -/
def permuteMarkedPositions {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (σ : Fin n → StartLetters) : Equiv.Perm P :=
  ((markedPositionReindex slot).symm.trans (markedTriplePermutation σ)).trans
    (markedPositionReindex slot)

private theorem marked_position_inl {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (i : Fin n × Fin 3) : markedPositionReindex slot (Sum.inl i) = slot i := rfl

/-- Reindexing the marked triples into an arbitrary finite population preserves
the exact fixed-count chronological density. -/
theorem strict_chronological_position_density {n : ℕ} {P Λ : Type*}
    [Fintype P] [Fintype Λ] [DecidableEq P] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (v : Λ → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R) (hκ : 0 ≤ κ)
    (F : (P ≃ Λ) → ℝ) :
    let v' (e : P ≃ Λ) (i : Fin n) (j : Fin 3) := v (e (slot (i,j)))
    (∀ e : P ≃ Λ, ∀ i : Fin n, ∀ σ : StartLetters,
      0 ≤ startUnmarkedMass (v' e i) κ L R (σ 0) (σ 1) (σ 2)) →
    (𝔼 e : P ≃ Λ, ∫ x, F ((permuteMarkedPositions slot (fun i =>
      strictReadOrientation s t (x i))).trans e)
      ∂Measure.pi (fun i => startOneTripleMeasure (v' e i) κ L R)) =
      𝔼 e : P ≃ Λ, F e * ∏ i,
          (1-κ*(s*(v' e i 0-v' e i 2)+t*(v' e i 1-v' e i 2))) := by
  classical
  intro v' hu
  let O := ((Set.range slot)ᶜ : Set P)
  let A := ((Fin n × Fin 3) ⊕ O)
  let _ : Fintype O := Fintype.ofFinite O
  let j : A ≃ P := markedPositionReindex slot
  let E : (A ≃ Λ) ≃ (P ≃ Λ) := Equiv.equivCongr j (Equiv.refl Λ)
  let G (e : A ≃ Λ) := F (E e)
  have hval (e : A ≃ Λ) (i : Fin n) :
      v' (E e) i = fun a => v (e (.inl (i,a))) := by
    funext a
    change v (e ((markedPositionReindex slot).symm (slot (i,a)))) = _
    rw [← marked_position_inl slot, Equiv.symm_apply_apply]
  have hu' (e : A ≃ Λ) (i : Fin n) (σ : StartLetters) :
      0 ≤ startUnmarkedMass (fun a => v (e (.inl (i,a)))) κ L R (σ 0) (σ 1) (σ 2) := by
    simpa only [hval] using hu (E e) i σ
  have h := strict_chronological_order_density n v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ G hu'
  have hcomp (e : A ≃ Λ) (σ : Fin n → StartLetters) :
      (permuteMarkedPositions slot σ).trans (E e) = E ((markedTriplePermutation σ).trans e) := by
    ext z
    change (E e) (j ((markedTriplePermutation σ) (j.symm z))) =
      e ((markedTriplePermutation σ) (j.symm z))
    change e (j.symm (j ((markedTriplePermutation σ) (j.symm z)))) = _
    rw [j.symm_apply_apply]
  calc
    _ = 𝔼 e : A ≃ Λ, ∫ x, G ((markedTriplePermutation (fun i =>
          strictReadOrientation s t (x i))).trans e)
        ∂Measure.pi (fun i => startOneTripleMeasure (fun a => v (e (.inl (i,a)))) κ L R) := by
      apply Fintype.expect_equiv E.symm
      intro e
      obtain ⟨p, rfl⟩ := E.surjective e
      rw [E.symm_apply_apply]
      simp only [G, hcomp, hval]
    _ = 𝔼 e : A ≃ Λ, G e * ∏ i,
        (1-κ*(s*(v (e (.inl (i,0)))-v (e (.inl (i,2))))+
          t*(v (e (.inl (i,1)))-v (e (.inl (i,2)))))) := h
    _ = _ := by
      apply Fintype.expect_equiv E
      intro e
      simp only [G, hval]

end
end WindowMerge
