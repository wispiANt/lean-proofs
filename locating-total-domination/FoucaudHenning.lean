module

public import FoucaudHenning.Exchange

@[expose] public section

/-! Foucaud–Henning, Conjecture 1 (arXiv:1503.02950).
The public statement uses only Mathlib graph and set notions. -/
open Finset
namespace FoucaudHenning
variable {V : Type*} [Fintype V]

/-- Every finite isolate-free graph without open or closed twins admits
a locating-total dominating set of size at most two thirds of its order. -/
theorem two_thirds (G : SimpleGraph V)
    (noIso : ∀ x, ∃ y, G.Adj x y)
    (openTwinFree : Function.Injective G.neighborSet)
    (closedTwinFree : Function.Injective (fun x => insert x (G.neighborSet x))) :
    ∃ D : Finset V, (∀ x, ∃ y ∈ D, G.Adj x y) ∧
      (∀ x ∉ D, ∀ y ∉ D, G.neighborSet x ∩ (D : Set V) =
        G.neighborSet y ∩ (D : Set V) → x = y) ∧
      3 * D.card ≤ 2 * Fintype.card V := by
  classical
  have sep := sep_of_twin_free G openTwinFree closedTwinFree
  obtain ⟨S,td,m⟩ := marked_start G sep noIso
  obtain ⟨D,sub,n,split⟩ := refine_classes G sep S
  obtain ⟨A,ha,ca⟩ := first_set G (td_mono G sub td)
  obtain ⟨B,hb,cb⟩ := second_set G td m sub n split
  have result : ∃ U : Finset V, LTD G U ∧ 3 * U.card ≤ 2 * Fintype.card V := by
    by_cases small : 3 * A.card ≤ 2 * Fintype.card V
    · exact ⟨A,ha,small⟩
    exact ⟨B,hb,by omega⟩
  obtain ⟨U,⟨dom,loc⟩,bound⟩ := result
  refine ⟨U,dom,?_,bound⟩
  intro x hx y hy same
  apply loc x hx y hy
  ext z
  have e := Set.ext_iff.mp same z
  simpa only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, mem_coe, mem_tr,
    and_comm] using e

end FoucaudHenning
