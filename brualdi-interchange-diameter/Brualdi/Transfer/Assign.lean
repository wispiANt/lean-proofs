module

public import Brualdi.Transfer.Deficit

@[expose] public section

namespace BipartiteFeedback

open Finset

/-- Remove requests to resolve pair deficits. In the remaining family, each
required row pair can be routed through a column, with distinct requests
never sharing an incoming or outgoing arc at that column. -/
theorem assign_requests {r c : ℕ} {R : Type} (hc : 0 < c)
    (P N : Fin c → Finset (Fin r)) (req : R → Finset (Fin r × Fin r))
    (S : Finset R) (g : Fin c → Finset (Fin r × Fin r))
    (hg : ∀ x, (∀ a ∈ g x, a.1 ∈ P x ∧ a.2 ∈ N x) ∧
      ∀ a ∈ g x, ∀ b ∈ g x, (a.1 = b.1 ∨ a.2 = b.2) → a = b) :
    ∃ (T : Finset R) (f : R → (Fin r × Fin r) → Fin c),
      ((S.card : ℝ) - ∑ a, max (((S.filter fun i => a ∈ req i).card : ℝ) -
        ((Finset.univ.filter fun x => a ∈ g x).card : ℝ)) 0 ≤ T.card) ∧
      (∀ i ∈ T, ∀ a ∈ req i, a.1 ∈ P (f i a) ∧ a.2 ∈ N (f i a)) ∧
      (∀ i ∈ T, ∀ j ∈ T, ∀ a ∈ req i, ∀ b ∈ req j, f i a = f j b →
        (a.1 = b.1 ∨ a.2 = b.2) → i = j) := by
  classical
  let B := {z : Fin c × (Fin r × Fin r) // z.2 ∈ g z.1}
  let label : B → Fin r × Fin r := fun z => z.val.2
  have count (a) : (pairSupply label a).card = (univ.filter fun x => a ∈ g x).card := by
    apply card_bij (fun z _ => z.val.1)
    · intro z hz
      have ha : z.val.2 = a := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, ha ▸ z.property⟩
    · intro z hz w hw h
      exact Subtype.ext (Prod.ext h ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))
    · intro x hx
      exact ⟨⟨(x,a), (mem_filter.mp hx).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨T, _, bound, e, he⟩ := delete_and_assign_real req S label
  let f (i : R) (a : Fin r × Fin r) :=
    if h : i ∈ T ∧ a ∈ req i then
      (e ⟨⟨i,h.1⟩, ⟨a,h.2⟩⟩).val.1
    else ⟨0, hc⟩
  have spec (i) (hi : i ∈ T) (a) (ha : a ∈ req i) :
      (e ⟨⟨i,hi⟩, ⟨a,ha⟩⟩).val = (f i a, a) := by
    apply Prod.ext
    · simp [f, hi, ha]
    · exact he _
  have mem (i) (hi : i ∈ T) (a) (ha : a ∈ req i) : a ∈ g (f i a) := by
    have h := (e ⟨⟨i,hi⟩, ⟨a,ha⟩⟩).property
    rw [spec i hi a ha] at h
    exact h
  refine ⟨T, f, ?_, fun i hi a ha => (hg _).1 a (mem i hi a ha), ?_⟩
  · simp_rw [count] at bound
    exact bound
  · intro i hi j hj a ha b hb hcol hrow
    have hm := mem j hj b hb
    rw [← hcol] at hm
    have heq := (hg _).2 a (mem i hi a ha) b hm hrow
    have h := e.injective (Subtype.ext ((spec i hi a ha).trans
      ((Prod.ext hcol heq).trans (spec j hj b hb).symm)))
    exact congrArg (fun z : RequestOccurrence req T => z.1.val) h

end BipartiteFeedback
