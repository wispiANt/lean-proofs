module
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public section
namespace Shore
variable {X : Type*} [DecidableEq X]

def before (l : List X) (x : X) : Set X :=
  {z | z ∈ l.takeWhile (fun a => decide (a ≠ x))}

@[simp] lemma before_self (l : List X) (x : X) : before (x::l) x = ∅ := by
  ext z
  simp [before]

lemma before_other (l : List X) {x y : X} (h : x ≠ y) :
    before (x::l) y = insert x (before l y) := by
  ext z
  simp [before,h]

lemma column_telescope (f : Set X → ℚ) (d : X → Set X → ℚ)
    (step : ∀ x U, x ∉ U → d x U ≤ f U - f (insert x U))
    (l : List X) (hl : l.Nodup) (U : Set X) (hu : ∀ x ∈ l, x ∉ U) :
    ∑ x ∈ l.toFinset, d x (U ∪ before l x) ≤ f U - f (U ∪ {x | x ∈ l}) := by
  induction l generalizing U with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),before_self,Set.union_empty]
    have htail := ih hn (insert x U) (by
      intro y hy
      rintro (rfl|h)
      · exact hx hy
      · exact hu y (List.mem_cons_of_mem _ hy) h)
    have e : U ∪ {y | y ∈ x::l} = insert x U ∪ {y | y ∈ l} := by
      ext y
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_ofPred_eq,List.mem_cons]
      tauto
    rw [e, ← sub_add_sub_cancel (f U) (f (insert x U))]
    apply add_le_add (step _ _ (hu x (by simp)))
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) htail
    intro y hy
    have ne : x ≠ y := fun eq => hx (eq.symm ▸ List.mem_toFinset.mp hy)
    rw [before_other _ ne, Set.union_insert, Set.insert_union]

theorem column_bound_one (f : Set X → ℚ) (child : X → Set X → ℚ)
    (adj : X → Prop) [DecidablePred adj] (mono : Antitone f)
    (low : ∀ U, 0 ≤ f U) (high : f ∅ ≤ 1)
    (step : ∀ x U, x ∉ U → adj x → f (insert x U) ≤ child x U)
    (l : List X) (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, (if adj x then f (before l x) - child x (before l x) else 0) ≤ 1 := by
  let d := fun x U => if adj x then f U - child x U else 0
  have h : ∀ x U, x ∉ U → d x U ≤ f U - f (insert x U) := by
    intro x U hx
    unfold d
    split
    · exact sub_le_sub_left (step _ _ hx ‹adj x›) _
    · exact sub_nonneg.mpr (mono (Set.subset_insert _ _))
  have ht := column_telescope f d h l hl ∅ (by simp)
  simp only [Set.empty_union] at ht
  exact ht.trans ((sub_le_self _ (low _)).trans high)

end Shore
