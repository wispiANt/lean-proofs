module

public import Joined.WindowMerge.ChronologicalSharedPool
public import Joined.WindowMerge.ShiftedKernel

@[expose] public section

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

def paddedScores {n : ℕ} {P Λ : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (v : Λ → ℝ) : Fin (n+1) → Fin 3 → ℝ :=
  Fin.cons (fun _ => 0) (fun i j => v (e (slot (i,j))))

def paddedRow {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (k : Fin 3)
    (x : Fin (n+1) → Fin 3) : Finset Λ :=
  Finset.univ.image (e ∘ permuteMarkedPositions slot (fun i => Equiv.swap k (x i.succ)) ∘ row)

theorem marked_apply {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (σ : Fin n → StartLetters) (i : Fin n) (j : Fin 3) :
    permuteMarkedPositions slot σ (slot (i,j)) = slot (i,σ i j) := by
  change markedPositionReindex slot (markedTriplePermutation σ ((markedPositionReindex slot).symm
    (markedPositionReindex slot (.inl (i,j))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem unmarked_apply {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (σ : Fin n → StartLetters) (p : P) (hp : p ∉ Set.range slot) :
    permuteMarkedPositions slot σ p = p := by
  change markedPositionReindex slot (markedTriplePermutation σ ((markedPositionReindex slot).symm
    (markedPositionReindex slot (.inr ⟨p,hp⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem padded_row_read {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (k : Fin 3)
    (hk : ∀ j i u, row j = slot (i,u) → u = k)
    (σ : Fin n → StartLetters) (x : Fin (n+1) → Fin 3) (hx : ∀ i, σ i k = x i.succ) :
    paddedRow slot e row k x =
      Finset.univ.image (((permuteMarkedPositions slot σ).trans e) ∘ row) := by
  unfold paddedRow
  apply Finset.image_congr
  intro j _
  simp only [Function.comp_apply,Equiv.trans_apply]
  by_cases h : row j ∈ Set.range slot
  · obtain ⟨⟨i,u⟩,hu⟩ := h
    obtain rfl := hk j i u hu.symm
    rw [← hu,marked_apply,marked_apply,Equiv.swap_apply_left,hx]
  rw [unmarked_apply _ _ _ h,unmarked_apply _ _ _ h]

theorem padded_row_shift {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (k : Fin 3)
    (hr : Function.Injective row) (hk : ∀ j i u, row j = slot (i,u) → u = k)
    (v : Λ → ℝ) (F : Finset Λ → Prop)
    (hF : ∀ S a b, a ∈ S → b ∉ S → v a < v b → F S → F (insert b (S.erase a)))
    (x y : Fin (n+1) → Fin 3)
    (h : ∀ i, x i = y i ∨ paddedScores slot e v i (x i) < paddedScores slot e v i (y i)) :
    F (paddedRow slot e row k x) → F (paddedRow slot e row k y) := by
  classical
  let z (S : Finset (Fin n)) (i : Fin (n+1)) :=
    if ∃ j ∈ S, j.succ = i then y i else x i
  let f (S : Finset (Fin n)) :=
    e ∘ permuteMarkedPositions slot (fun i => Equiv.swap k (z S i.succ)) ∘ row
  have hinj (S) : Function.Injective (f S) :=
    e.injective.comp ((Equiv.injective _).comp hr)
  have he (S) (i : Fin n) (j : J) (hj : row j ≠ slot (i,k)) :
      f (insert i S) j = f S j := by
    simp only [f,Function.comp_apply]
    by_cases hm : row j ∈ Set.range slot
    · obtain ⟨⟨l,u⟩,hl⟩ := hm
      obtain rfl := hk j l u hl.symm
      have hne : i ≠ l := by rintro rfl; exact hj hl.symm
      rw [← hl,marked_apply,marked_apply,Equiv.swap_apply_left,Equiv.swap_apply_left]
      simp [z,hne,hne.symm]
    rw [unmarked_apply _ _ _ hm,unmarked_apply _ _ _ hm]
  intro h₀
  have H (S : Finset (Fin n)) : F (Finset.univ.image (f S)) := by
    induction S using Finset.induction_on with
    | empty => simpa [f,z,paddedRow] using h₀
    | @insert i S hi ih =>
      by_cases hj : ∃ j, row j = slot (i,k)
      · obtain ⟨j,hj⟩ := hj
        have hrest (l) (hl : l ≠ j) := he S i l (fun h => hl (hr (h.trans hj.symm)))
        have hv : f (insert i S) j = f S j ∨ v (f S j) < v (f (insert i S) j) := by
          simp only [f,Function.comp_apply,hj,marked_apply,Equiv.swap_apply_left]
          rcases h i.succ with hh|hh
          · left; simp [z,hi,hh]
          · right; simpa [paddedScores,z,hi] using hh
        rcases hv with hv|hv
        · have eq : f (insert i S) = f S := funext fun l =>
            if hl : l = j then by subst l; exact hv else hrest l hl
          rwa [eq]
        have hn : f (insert i S) j ∉ Finset.univ.image (f S) := by
          intro hh
          obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hh
          by_cases hlj : l = j
          · subst l; exact hv.ne (congrArg v hl)
          exact hlj (hinj _ ((hrest l hlj).trans hl))
        have eq : Finset.univ.image (f (insert i S)) =
            insert (f (insert i S) j) ((Finset.univ.image (f S)).erase (f S j)) := by
          ext a
          simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨l,rfl⟩
            by_cases hl : l = j
            · exact Or.inl (congrArg _ hl)
            rw [hrest l hl]
            exact Or.inr ⟨(hinj S).ne hl,l,rfl⟩
          · rintro (rfl|⟨hne,l,rfl⟩)
            · exact ⟨j,rfl⟩
            exact ⟨l,hrest l (fun h => hne (congrArg _ h))⟩
        rw [eq]
        exact hF _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hn hv ih
      · have eq : f (insert i S) = f S := funext fun j => he S i j (fun h => hj ⟨j,h⟩)
        rwa [eq]
  have eq : f Finset.univ = e ∘ permuteMarkedPositions slot (fun i => Equiv.swap k (y i.succ)) ∘ row := by
    simp [f,z]
  have hh := H Finset.univ
  rw [eq] at hh
  exact hh

end
end WindowMerge
