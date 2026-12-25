module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset
variable {N d : ℕ}

/-- Charge a join to the edge on its right. -/
def Hit (z : Fin d → ℝ) (e : Fin N) : Prop :=
  ∃ k, (e.val : ℝ) ≤ z k ∧ z k < (e.val : ℝ) + 1

def Split (z : Fin d → ℝ) (a b : Fin N) : Prop :=
  ∃ k, (a.val : ℝ) < z k ∧ z k < (b.val : ℝ) + 1

theorem ends_before {a b : Fin N} (h : a < b) : (a.val : ℝ) + 1 ≤ b.val := by
  exact_mod_cast (show a.val + 1 ≤ b.val from h)

/-- A trail is identified by its first occurrence. Spans are disjoint
even when graph vertices coincide. -/
structure Trails (N : ℕ) where
  starts : Finset (Fin N)
  last : Fin N → Fin N
  separate : ∀ a ∈ starts, ∀ b ∈ starts, a < b → last a < b

theorem budget (z : Fin d → ℝ) (L : Trails N) (s : Finset (Fin N))
    (hs : s ⊆ L.starts)
    (h : ∀ a ∈ s, ∃ k, (a.val : ℝ) ≤ z k ∧ z k < ((L.last a).val : ℝ) + 1) :
    s.card ≤ d := by
  choose k hk using fun a : s => h a.val a.property
  have strict (a b : s) (hlt : a.val < b.val) : z (k a) < z (k b) :=
    (hk a).2.trans_le ((ends_before (L.separate a (hs a.property) b (hs b.property) hlt)).trans
      (hk b).1)
  have inj : Function.Injective k := by
    intro a b he
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with hlt | hlt | hlt
    · exact False.elim ((strict a b hlt).ne (congrArg z he))
    · exact hlt
    · exact False.elim ((strict b a hlt).ne (congrArg z he.symm))
  simpa using Fintype.card_le_of_injective k inj

/-- Cuts at the boundary between two trails may discard the next edge.
Even with this overcount and repeated cuts the combined budget is 2d. -/
theorem discard (z : Fin d → ℝ) (L : Trails N) :
    ∃ B : Finset (Fin N), B.card ≤ 2*d ∧ (∀ e, e ∉ B → ¬ Hit z e) ∧
      (∀ a ∈ L.starts, a ∉ B → ¬ Split z a (L.last a)) ∧
      ∀ e f : Fin N, f.val = e.val + 1 → e ∉ B → f ∉ B → ¬ Split z e f := by
  classical
  let S : Finset (Fin N) := univ.filter (Hit z)
  let T := L.starts.filter (fun a => Split z a (L.last a))
  have hS : S.card ≤ d :=
    budget z ⟨univ,id,fun _ _ _ _ h => h⟩ S (subset_univ _) fun _ h => (mem_filter.mp h).2
  have hT : T.card ≤ d := by
    apply budget z L T (filter_subset _ _)
    intro a ha
    obtain ⟨k,hk,hu⟩ := (mem_filter.mp ha).2
    exact ⟨k,hk.le,hu⟩
  have safe (e) (he : e ∉ S ∪ T) : ¬ Hit z e := fun h =>
    he (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨S ∪ T, (card_union_le _ _).trans (by omega), safe, ?_, ?_⟩
  · intro a ha he h
    exact he (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
  · rintro e f hef he hf ⟨k,hk,hu⟩
    have hpos : (f.val : ℝ) = e.val + (1 : ℝ) := by exact_mod_cast hef
    rcases lt_or_ge (z k) f.val with hl | hr
    · exact safe e he ⟨k,hk.le,hl.trans_eq hpos⟩
    · exact safe f hf ⟨k,hr,hu⟩

end BrualdiShen.Long.Halving
