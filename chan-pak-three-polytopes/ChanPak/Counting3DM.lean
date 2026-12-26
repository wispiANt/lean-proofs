module

public import ChanPak.CountingExtract
public import PaperLib.Computability.CountingComplexity.CountingProblems
public import Mathlib.LinearAlgebra.Lagrange

import all PaperLib.Computability.CountingComplexity.CountingProblems

@[expose] public section


/-! Specialization to three-dimensional matching. -/
noncomputable section
open Order Polynomial Computability
namespace ChanPak.Counting

abbrev Triple (k : ℕ) := Fin k × Fin k × Fin k
abbrev Slots (k : ℕ) := Fin k ⊕ Fin k ⊕ Fin k
variable {k : ℕ}

def incident (e : Triple k) : Slots k → Prop
  | .inl i => e.1 = i
  | .inr (.inl j) => e.2.1 = j
  | .inr (.inr l) => e.2.2 = l

theorem slots_card (k : ℕ) : Fintype.card (Slots k) = 3*k := by
  simp only [Slots, Fintype.card_sum, Fintype.card_fin]
  omega

theorem covered_card (S : Finset (Triple k)) :
    (covered incident S).card =
      (S.image Prod.fst).card + ((S.image (fun e => e.2.1)).card +
        (S.image (fun e => e.2.2)).card) := by
  have h : covered incident S = (S.image Prod.fst).disjSum
      ((S.image (fun e => e.2.1)).disjSum (S.image (fun e => e.2.2))) := by
    classical
    ext x
    rcases x with (x|x|x) <;>
      simp only [covered,
        Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_image, incident] <;>
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [h, Finset.card_disjSum, Finset.card_disjSum]

theorem covered_iff (S : Finset (Triple k)) :
    (covered incident S).card = 3*S.card ↔
      Set.InjOn Prod.fst (↑S : Set (Triple k)) ∧
      Set.InjOn (fun e => e.2.1) (↑S : Set (Triple k)) ∧
      Set.InjOn (fun e => e.2.2) (↑S : Set (Triple k)) := by
  rw [covered_card, ← Finset.card_image_iff, ← Finset.card_image_iff, ← Finset.card_image_iff]
  have h (f : Triple k → Fin k) : (S.image f).card ≤ S.card := Finset.card_image_le
  have h1 := h Prod.fst
  have h2 := h (fun e => e.2.1)
  have h3 := h (fun e => e.2.2)
  omega

theorem hereditary_incident (k : ℕ) : Hereditary (incident (k := k)) := by
  intro S T h hs
  obtain ⟨a,b,c⟩ := (covered_iff S).mp hs
  exact (covered_iff T).mpr ⟨a.mono h, b.mono h, c.mono h⟩

theorem perfectSets_card (H : ThreeDMHypergraph) :
    (perfectSets incident H.k H.edges).card = countThreeDM H := by
  unfold countThreeDM
  congr 1
  ext M
  rw [perfectSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_filter,
    Finset.mem_powerset, ThreeDMHypergraph.IsMatching]
  constructor
  · rintro ⟨⟨h,hk⟩, hc⟩
    have hc := (covered_iff M).mp (hc.trans (congrArg (3*·) hk.symm))
    exact ⟨h,h,hk,fun e he f hf hne => ⟨fun h => hne (hc.1 he hf h),
      fun h => hne (hc.2.1 he hf h), fun h => hne (hc.2.2 he hf h)⟩⟩
  · rintro ⟨h,_,hk,hc⟩
    refine ⟨⟨h,hk⟩, ((covered_iff M).mpr ?_).trans (congrArg (3*·) hk)⟩
    exact ⟨fun e he f hf h => Classical.byContradiction fun hne => (hc e he f hf hne).1 h,
      fun e he f hf h => Classical.byContradiction fun hne => (hc e he f hf hne).2.1 h,
      fun e he f hf h => Classical.byContradiction fun hne => (hc e he f hf hne).2.2 h⟩

abbrev Query (H : ThreeDMHypergraph) (t : ℕ) := Node (copies incident t) H.edges

theorem query_card (H : ThreeDMHypergraph) (t : ℕ) :
    Fintype.card (Query H t) = H.edges.card + 3*H.k*t := by
  unfold Query
  rw [card_node, Fintype.card_prod, slots_card, Fintype.card_fin]

def recover (k n : ℕ) (L : ℕ → ℕ) : ℚ :=
  if k ≤ n then
    (Lagrange.interpolate (Finset.range ((3*k+1)*n + 1)) (fun t : ℕ => (t : ℚ))
      (fun t => (den (3*k) n).eval (t : ℚ) * ((L t : ℚ) / (n + 3*k*t).factorial))).eval pole /
      scale k n
  else 0

/-- A nonadaptive counting identity with (3k+1)n+1 queries of size at most
n+3k(3k+1)n. This statement does not formalize execution time on a machine. -/
theorem recover_threeDM (H : ThreeDMHypergraph) (L : ℕ → ℕ)
    (hL : ∀ t ≤ (3*H.k+1)*H.edges.card, L t = linearExtensionCount (Query H t)) :
    recover H.k H.edges.card L = (countThreeDM H : ℚ) := by
  unfold recover
  rw [← perfectSets_card]
  split
  next hn =>
    rw [← Lagrange.eq_interpolate_of_eval_eq
      (f := num incident (3*H.k) H.edges.card H.edges) _
      (Function.Injective.injOn Nat.cast_injective) ?_ ?_]
    · rw [extract incident H.k (slots_card H.k) (hereditary_incident H.k) _ hn H.edges rfl,
        mul_div_cancel_left₀ _ (scale_ne _ _)]
    · rw [Finset.card_range]
      apply degree_le_natDegree.trans_lt
      exact_mod_cast Nat.lt_succ_of_le (num_degree incident (3*H.k) H.edges.card H.edges)
    · intro i hi
      have he := sample incident _ H.edges rfl i
      rw [W, slots_card] at he
      rw [hL i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      exact he
  next hn =>
    simp [perfectSets, Finset.powersetCard_eq_empty.mpr (Nat.lt_of_not_ge hn)]

end ChanPak.Counting
