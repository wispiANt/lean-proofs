module

public import FoucaudHenning.Markers

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A repeated class with P-trace U creates two possible obligations.
An owner with trace U has to be retained. If U is a singleton, its sole
member may need a neighbor. In the overlap, the owner is such a neighbor. -/
def Duties (S U K : Finset V) : Prop :=
  (∀ a ∈ S, a ∉ P G S → tr G (P G S) a = U → a ∈ K) ∧
  (∀ b : V, U = {b} → ∃ a ∈ K, G.Adj b a)

theorem duties_mono {S U K L : Finset V} (sub : K ⊆ L)
    (h : Duties G S U K) : Duties G S U L := by
  refine ⟨fun a ha na e => sub (h.1 a ha na e),?_⟩
  intro b e
  obtain ⟨a,ha,adj⟩ := h.2 b e
  exact ⟨a,sub ha,adj⟩

theorem one_reservation {S : Finset V} (td : TD G S) (m : Marked G S)
    (U : Finset V) : ∃ K : Finset V, K.card ≤ 1 ∧ Duties G S U K := by
  by_cases h : ∃ a ∈ S, a ∉ P G S ∧ tr G (P G S) a = U
  · obtain ⟨a,ha,na,e⟩ := h
    refine ⟨{a},by simp,?_,?_⟩
    · intro b hb _ f
      exact mem_singleton.mpr (owner_unique G m ha na hb (e.trans f.symm)).symm
    · intro b g
      exact ⟨a,mem_singleton_self _,(sees G (e.trans g)).symm⟩
  have none (K : Finset V) : ∀ a ∈ S, a ∉ P G S → tr G (P G S) a = U → a ∈ K :=
    fun a ha na e => (h ⟨a,ha,na,e⟩).elim
  by_cases single : ∃ b, U = {b}
  · obtain ⟨b,rfl⟩ := single
    obtain ⟨a,_,adj⟩ := td b
    refine ⟨{a},by simp,none _,?_⟩
    intro c eq
    have bc : b = c := by simpa using eq
    exact ⟨a,mem_singleton_self _,bc ▸ adj⟩
  exact ⟨∅,by simp,none _,fun b e => (single ⟨b,e⟩).elim⟩

theorem reserve {S : Finset V} (td : TD G S) (m : Marked G S)
    (F : Finset (Finset V)) :
    ∃ K : Finset V, K.card ≤ F.card ∧ ∀ T ∈ F, Duties G S (T ∩ P G S) K := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,le_rfl,by simp⟩
  | @insert t F ht ih =>
    obtain ⟨K,c,h⟩ := ih
    obtain ⟨L,d,g⟩ := one_reservation G td m (t ∩ P G S)
    refine ⟨K ∪ L,?_,?_⟩
    · rw [card_insert_of_notMem ht]
      exact (card_union_le _ _).trans (Nat.add_le_add c d)
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact duties_mono G subset_union_right g
    exact duties_mono G subset_union_left (h u hu)

end FoucaudHenning
