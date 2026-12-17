module

public import KneserGrundy.Definitions

public section
namespace KneserGrundy
open Finset

variable {n r k : ℕ}

structure Pairs (n r k : ℕ) where
  A : Fin k → Finset (Fin n)
  B : Fin k → Finset (Fin n)
  sizeA : ∀ i, (A i).card = r
  sizeB : ∀ i, (B i).card = r
  hit : ∀ i, A i = B i ∨ Disjoint (A i) (B i)
  cross : ∀ i j, i < j → A i ≠ B j ∧ ¬Disjoint (A i) (B j)

theorem pairs_of_legal {p : Fin k → Vertex n r} (hp : Legal (graph n r) p) :
    Nonempty (Pairs n r k) := by
  choose w hw hprev using hp.2
  refine ⟨⟨fun i => (p i).val, fun i => (w i).val, fun i => (p i).property,
    fun i => (w i).property, ?_, ?_⟩⟩
  · intro i
    exact (hw i).imp (congrArg Subtype.val) (fun h => h.2)
  · intro i j hij
    have hne : p i ≠ w j := fun h => hprev j i hij (Or.inl h)
    exact ⟨fun h => hne (Subtype.ext h), fun h => hprev j i hij (Or.inr ⟨hne,h⟩)⟩

theorem star_bound {ι : Type} [Fintype ι] (x : Fin n) (f : ι → Finset (Fin n))
    (hinj : Function.Injective f) (hsize : ∀ i, (f i).card = r) (hx : ∀ i, x ∈ f i) :
    Fintype.card ι ≤ (n-1).choose (r-1) := by
  classical
  let T := powersetCard (r-1) (univ.erase x)
  have he : Fintype.card T = (n-1).choose (r-1) := by simp [T, card_erase_of_mem]
  rw [← he]
  let g : ι → T := fun i => ⟨(f i).erase x, mem_powersetCard.mpr
    ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem (hx i), hsize]⟩⟩
  apply Fintype.card_le_of_injective g
  intro i j h
  apply hinj
  simpa [g, insert_erase (hx i), insert_erase (hx j)] using
    congrArg (fun t : T => insert x t.val) h

namespace Pairs
variable (P : Pairs n r k)

theorem injA : Function.Injective P.A := by
  suffices ∀ i j, i < j → P.A i ≠ P.A j from fun i j h =>
    le_antisymm (le_of_not_gt fun hji => this j i hji h.symm)
      (le_of_not_gt fun hij => this i j hij h)
  intro i j hij he
  have hc := P.cross i j hij
  rw [he] at hc
  exact (P.hit j).elim hc.1 hc.2

theorem injB : Function.Injective P.B := by
  suffices ∀ i j, i < j → P.B i ≠ P.B j from fun i j h =>
    le_antisymm (le_of_not_gt fun hji => this j i hji h.symm)
      (le_of_not_gt fun hij => this i j hij h)
  intro i j hij he
  have hc := P.cross i j hij
  rw [← he] at hc
  exact (P.hit i).elim hc.1 hc.2

/-- Unless an outside play precedes or coincides with an outside witness,
one can switch from plays to witnesses and inject all positions into the star. -/
theorem crossing (x : Fin n) (hk : (n-1).choose (r-1) < k) :
    ∃ i j, i ≤ j ∧ x ∉ P.A i ∧ x ∉ P.B j := by
  classical
  by_contra! h
  let C (i : Fin k) := ∀ j ≤ i, x ∈ P.A j
  let f (i : Fin k) := if C i then P.A i else P.B i
  have hsize : ∀ i, (f i).card = r := by
    intro i
    unfold f
    split
    · exact P.sizeA i
    · exact P.sizeB i
  have hx : ∀ i, x ∈ f i := by
    intro i
    unfold f
    split
    · exact ‹C i› i le_rfl
    · rename_i hi
      unfold C at hi
      push Not at hi
      obtain ⟨j,hj,hx⟩ := hi
      exact h j i hj hx
  have hne : ∀ i j, i < j → f i ≠ f j := by
    intro i j hij
    unfold f
    split <;> split
    · exact P.injA.ne hij.ne
    · exact (P.cross i j hij).1
    · rename_i hi hj
      exact (hi (fun t ht => hj t (ht.trans hij.le))).elim
    · exact P.injB.ne hij.ne
  have hinj : Function.Injective f := fun i j he =>
    le_antisymm (le_of_not_gt fun hji => hne j i hji he.symm)
      (le_of_not_gt fun hij => hne i j hij he)
  exact hk.not_ge (by simpa using star_bound x f hinj hsize hx)

end Pairs
end KneserGrundy
