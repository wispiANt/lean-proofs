module

public import Joined.WindowHomogeneous.Top
public import Joined.WindowMerge.AggregateMarginal
public import Joined.WindowMerge.ChronologicalSplit

@[expose] public section

/-! 18.3 and 18.7 at one merge, pathwise: a successful split ending at `z` gives two disjoint
pools that both pass, with union the pool of the parent at `z`, unless a child does not reach
the point `lo'`, `c'` above its bottom. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The pool of the first child at start `s`. -/
def splitA {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (row : J → P) (x : Fin (n+1) → StartOneTriple) (s : ℝ) : Finset Λ :=
  paddedRow slot e row 0 (fun i => startOneTripleAStrict (x i) s)

/-- The pool of the second child started at `s`, after time `t`. -/
def splitB {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (row : J → P) (x : Fin (n+1) → StartOneTriple) (s t : ℝ) : Finset Λ :=
  paddedRow slot e row 1 (fun i => startOneTripleBStrict s (x i) t)

theorem split_disjoint {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (h₁ : ∀ j i u, row₁ j = slot (i,u) → u = 0) (h₂ : ∀ j i u, row₂ j = slot (i,u) → u = 1)
    (h : ∀ i j, row₁ i ≠ row₂ j) (x : Fin (n+1) → StartOneTriple) (s t : ℝ) :
    Disjoint (splitA slot e row₁ x s) (splitB slot e row₂ x s t) := by
  let σ (i : Fin n) := strictReadOrientation s t (x i.succ)
  unfold splitA splitB
  rw [padded_row_read slot e row₁ 0 h₁ σ _ (fun _ => strict_read_orientation_left s t _),
    padded_row_read slot e row₂ 1 h₂ σ _ (fun _ => strict_read_orientation_right s t _)]
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨i,-,hi⟩ := Finset.mem_image.mp hy
  obtain ⟨j,-,hj⟩ := Finset.mem_image.mp hy'
  exact h i j (((permuteMarkedPositions slot σ).trans e).injective (hi.trans hj.symm))

theorem split_pass {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [Fintype Λ] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (hr₁ : Function.Injective row₁) (hr₂ : Function.Injective row₂)
    (h₁ : ∀ j i u, row₁ j = slot (i,u) → u = 0) (h₂ : ∀ j i u, row₂ j = slot (i,u) → u = 1)
    (h₃ : ∀ i, ∃ j, row₁ j = slot (i,0)) (h₄ : ∀ i, ∃ j, row₂ j = slot (i,1))
    (h : ∀ i j, row₁ i ≠ row₂ j) (v : Λ → ℝ) (F G Q : Finset Λ → Prop)
    (hF : ∀ S x y, x ∈ S → y ∉ S → v x < v y → F S → F (insert y (S.erase x)))
    (hG : ∀ S x y, x ∈ S → y ∉ S → v x < v y → G S → G (insert y (S.erase x)))
    (hQ : ∀ S T, Disjoint S T → F S → G T → Q (S ∪ T))
    {κ L R lo hi c d lo' c' : ℝ} (hab : lo ≤ hi) (hcd : c ≤ d) (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hlo : lo < lo') (hc : c < c')
    (hu : ∀ i, ∀ o : StartLetters, 0 ≤
      startUnmarkedMass (paddedScores slot e v i) κ L R (o 0) (o 1) (o 2)) :
    ∀ᵐ x ∂Measure.pi (fun i => startOneTripleMeasure (paddedScores slot e v i) κ L R),
      let X := parentClipCutoff (fun s => F (splitA slot e row₁ x s)) lo hi
      let Y s := parentClipCutoff (fun t => G (splitB slot e row₂ x s t)) c d
      ∀ z, lo+c ≤ z → z ≤ X+Y X → Q (splitA slot e row₁ x 0 ∪ splitB slot e row₂ x 0 z) ∨
        X < lo' ∨ (z-c ∈ Set.Icc lo hi ∧ Y (z-c) < c') := by
  let v₀ := paddedScores slot e v
  let A := F ∘ paddedRow slot e row₁ 0
  let B := G ∘ paddedRow slot e row₂ 1
  have hA : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v₀ i (x i) < v₀ i (y i)) →
      A x → A y := fun x y => padded_row_shift slot e row₁ 0 hr₁ h₁ v F hF x y
  have hB : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v₀ i (x i) < v₀ i (y i)) →
      B x → B y := fun x y => padded_row_shift slot e row₂ 1 hr₂ h₂ v G hG x y
  let μ (i) := startOneTripleMeasure (v₀ i) κ L R
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability _ κ L R hLR hκ (hu i)
  have hg : ∀ᵐ x ∂Measure.pi μ, ∀ i : Fin (n+1),
      ((x i).2.1 = tripleSecond → v₀ i ((x i).1 1) < v₀ i ((x i).1 0)) ∧
      ((x i).2.1 = tripleThird → v₀ i ((x i).1 2) < v₀ i ((x i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (start_strict_gap_ae (v₀ i) κ L R)
  filter_upwards [hg,chronological_successful_split v₀ A B κ L R lo hi c d hab hcd hLR hκ hu
    hA hB] with x hx hs
  intro X Y z hz hzS
  obtain ⟨s,hs₁,hs₂,ht₁,ht₂⟩ := (hs z hz).mp hzS
  have hP : Antitone fun s => F (splitA slot e row₁ x s) :=
    fun _ _ h => hA _ _ (fun i => strict_A_antitone _ _ (hx i).1 h)
  have hP' (s : ℝ) : Antitone fun t => G (splitB slot e row₂ x s t) :=
    fun _ _ h => hB _ _ (fun i => strict_B_antitone _ _ (hx i).2 s h)
  by_cases hX : X < lo'
  · exact Or.inr (Or.inl hX)
  by_cases hY : z-c ∈ Set.Icc lo hi ∧ Y (z-c) < c'
  · exact Or.inr (Or.inr hY)
  refine Or.inl ?_
  have hF' : F (splitA slot e row₁ x s) := by
    rcases hs₂ with rfl | h
    · exact pass_of_lt_cutoff hP le_rfl (hlo.trans_le (not_lt.mp hX))
    · exact h
  have hG' : G (splitB slot e row₂ x s (z-s)) := by
    rcases ht₂ with h | h
    · have he : z-c = s := by linarith
      rw [he] at hY
      rw [h]
      exact pass_of_lt_cutoff (hP' s) le_rfl
        (hc.trans_le (not_lt.mp fun hh => hY ⟨hs₁,hh⟩))
    · exact h
  have hU := chronological_read_union slot e row₁ row₂ x s z h₁ h₂ h₃ h₄
  have := hQ _ _ (split_disjoint slot e row₁ row₂ h₁ h₂ h x s (z-s)) hF' hG'
  unfold splitA splitB at this ⊢
  rwa [hU] at this

end
end WindowHomogeneous
