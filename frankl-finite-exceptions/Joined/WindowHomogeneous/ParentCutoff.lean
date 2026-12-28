module

public import Joined.WindowHomogeneous.MergeSurvival

@[expose] public section

/-! The parent of a merge. The pool at `z` does not depend on the split, a shifted test of it is
antitone in `z` almost surely, and its cutoff has the tail given by the pool law of the parent. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The pool of the parent at `z`. -/
def splitU {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (x : Fin (n+1) → StartOneTriple) (z : ℝ) : Finset Λ :=
  splitA slot e row₁ x 0 ∪ splitB slot e row₂ x 0 z

/-- The labels outside. -/
def splitO {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (row : J → P) (x : Fin (n+1) → StartOneTriple) (z : ℝ) : Finset Λ :=
  paddedRow slot e row 2 (fun i => strictReadOrientation 0 z (x i) 2)

theorem splitU_eq_compl {n : ℕ} {U V W Λ : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype Λ] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W)) (e : U ⊕ (V ⊕ W) ≃ Λ)
    (h₁ : ∀ j i u, Sum.inl j = slot (i,u) → u = 0)
    (h₂ : ∀ j i u, (Sum.inr ∘ Sum.inl) j = slot (i,u) → u = 1)
    (h₃ : ∀ j i u, (Sum.inr ∘ Sum.inr) j = slot (i,u) → u = 2)
    (x : Fin (n+1) → StartOneTriple) (z : ℝ) :
    splitU slot e Sum.inl (Sum.inr ∘ Sum.inl) x z = (splitO slot e (Sum.inr ∘ Sum.inr) x z)ᶜ := by
  let σ (i : Fin n) := strictReadOrientation 0 z (x i.succ)
  unfold splitU splitO splitA splitB
  rw [padded_row_read slot e _ 0 h₁ σ _ (fun _ => strict_read_orientation_left 0 z _),
    padded_row_read slot e _ 1 h₂ σ _ (fun _ => strict_read_orientation_right 0 z _),
    padded_row_read slot e _ 2 h₃ σ _ (fun _ => rfl)]
  set f := (permuteMarkedPositions slot σ).trans e
  ext y
  obtain ⟨p,rfl⟩ := f.surjective y
  simp only [Finset.mem_union,Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_apply,f.injective.eq_iff]
  rcases p with p | p | p <;> simp

theorem outside_read_mono (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hx : x.2.1 = tripleThird → v (x.1 2) < v (x.1 1)) {t u : ℝ} (h : t ≤ u) :
    strictReadOrientation 0 u x 2 = strictReadOrientation 0 t x 2 ∨
      -v (strictReadOrientation 0 u x 2) < -v (strictReadOrientation 0 t x 2) := by
  have hn : tripleSecond ≠ tripleThird := by decide
  by_cases h₂ : x.2.1 = tripleSecond ∧ x.2.2 < 0
  · left; simp only [strictReadOrientation,h₂,and_self,if_true]
  · by_cases h₃ : x.2.1 = tripleThird
    · by_cases ht : x.2.2 < 0+t
      · have hu : x.2.2 < 0+u := by linarith
        left; simp only [strictReadOrientation,h₃,hn.symm,ht,hu,and_self,if_true]
      · by_cases hu : x.2.2 < 0+u
        · right
          have h₄ := hx h₃
          simp only [strictReadOrientation,h₃,hn.symm,ht,hu,and_true,and_false,if_true,if_false,
            false_and,neg_lt_neg_iff]
          simpa [show tripleSecond = (1:Fin 3) from rfl,show tripleThird = (2:Fin 3) from rfl]
            using h₄
        · left; simp only [strictReadOrientation,h₃,hn.symm,ht,hu,and_false,if_false,false_and]
    · left; simp only [strictReadOrientation,h₂,h₃,if_false,false_and]

theorem splitU_antitone {n : ℕ} {U V W Λ : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype Λ] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W)) (e : U ⊕ (V ⊕ W) ≃ Λ)
    (h₁ : ∀ j i u, Sum.inl j = slot (i,u) → u = 0)
    (h₂ : ∀ j i u, (Sum.inr ∘ Sum.inl) j = slot (i,u) → u = 1)
    (h₃ : ∀ j i u, (Sum.inr ∘ Sum.inr) j = slot (i,u) → u = 2) (v : Λ → ℝ) (Q : Finset Λ → Prop)
    (hQ : ∀ S x y, x ∈ S → y ∉ S → v x < v y → Q S → Q (insert y (S.erase x)))
    {x : Fin (n+1) → StartOneTriple}
    (hx : ∀ i, (x i).2.1 = tripleThird →
      paddedScores slot e v i ((x i).1 2) < paddedScores slot e v i ((x i).1 1)) :
    Antitone fun z => Q (splitU slot e Sum.inl (Sum.inr ∘ Sum.inl) x z) := by
  intro t u h hu
  simp only [splitU_eq_compl slot e h₁ h₂ h₃] at hu ⊢
  have hneg : paddedScores slot e (fun x => -v x) = fun i j => -paddedScores slot e v i j := by
    funext i j
    unfold paddedScores
    induction i using Fin.cases <;> simp
  refine padded_row_shift slot e (Sum.inr ∘ Sum.inr) 2
    (Sum.inr_injective.comp Sum.inr_injective) h₃ (fun x => -v x) (fun T => Q Tᶜ)
    (fun T a b ha hb hab hT => ?_) _ _ (fun i => ?_) hu
  · have h := hQ Tᶜ b a (Finset.mem_compl.mpr hb) (by simpa using ha) (by linarith) hT
    have he : (insert b (T.erase a))ᶜ = insert a (Tᶜ.erase b) := by
      have hab' : a ≠ b := fun h => hb (h ▸ ha)
      ext c
      simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_erase]
      by_cases hc : c = a
      · subst hc; simp [hab']
      · simp [hc]
    rwa [he]
  · rw [hneg]
    exact outside_read_mono _ _ (hx i) h

end
end WindowHomogeneous
