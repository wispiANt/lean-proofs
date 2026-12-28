module

public import Chord.IndependentTranslate
public import Chord.IndependentMerge

@[expose] public section

/-! Bring a selected pair of coordinates to the front before convolution,
preserving both the acceptance probability and the total mean. -/

open MeasureTheory

namespace Chord

theorem exists_pair_perm_to_front {n : ℕ} {i j : Fin (n+2)} (hij : i ≠ j) :
    ∃ e : Fin (n+2) ≃ Fin (n+2), e 0 = i ∧ e 1 = j := by
  let a := Equiv.swap (0 : Fin (n+2)) i
  let b := Equiv.swap (1 : Fin (n+2)) (a j)
  have ha : a i = 0 := Equiv.swap_apply_right 0 i
  have haj : a j ≠ 0 := fun h => hij (a.injective (ha.trans h.symm))
  have hb : b 0 = 0 := Equiv.swap_apply_of_ne_of_ne
    (Fin.zero_ne_one) haj.symm
  refine ⟨b.trans a,?_ ,?_⟩
  · change a (b 0) = i
    rw [hb]
    exact Equiv.swap_apply_left 0 i
  · change a (b 1) = j
    rw [show b 1 = a j from Equiv.swap_apply_left 1 (a j)]
    exact Equiv.swap_apply_self _ _ _

theorem independentLowerTail_merge_pair {n : ℕ} {m : Fin (n+2) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) {i j : Fin (n+2)} (hij : i ≠ j)
    (hs : ∀ᵐ y ∂((μ i).measure.prod (μ j).measure), y.1+y.2 ≤ 1) (b : ℝ) :
    ∃ (m' : Fin (n+1) → ℝ) (ν : ∀ k, UnitLaw (m' k)),
      (∑ k, m' k) = ∑ k, m k ∧ independentLowerTail μ b = independentLowerTail ν b := by
  obtain ⟨e,he₀,he₁⟩ := exists_pair_perm_to_front hij
  let p (k : Fin (n+2)) := m (e k)
  let ρ (k : Fin (n+2)) := μ (e k)
  have hρ : ∀ᵐ y ∂((ρ 0).measure.prod (ρ 1).measure), y.1+y.2 ≤ 1 := by
    change ∀ᵐ y ∂((μ (e 0)).measure.prod (μ (e 1)).measure), y.1+y.2 ≤ 1
    rw [he₀,he₁]
    exact hs
  let m' : Fin (n+1) → ℝ := Fin.cons (p 0+p 1) (fun k : Fin n => p k.succ.succ)
  let ν : ∀ k, UnitLaw (m' k) :=
    Fin.cons (α := fun k => UnitLaw (m' k)) ((ρ 0).merge (ρ 1) hρ) (fun k => ρ k.succ.succ)
  have hsum : (∑ k, m' k) = ∑ k, p k := by
    rw [Fin.sum_univ_succ m',Fin.sum_univ_succ p,Fin.sum_univ_succ (fun k : Fin (n+1) => p k.succ)]
    change p 0+p 1+(∑ k : Fin n, p k.succ.succ) = p 0+(p 1+∑ k : Fin n, p k.succ.succ)
    exact add_assoc _ _ _
  refine ⟨m',ν,hsum.trans (e.sum_comp m),?_⟩
  rw [← reindex_independentLowerTail μ e b]
  exact independentLowerTail_merge_first_two ρ hρ b

end Chord
