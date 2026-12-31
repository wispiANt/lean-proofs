module

public import AlonThree.Operation
public import Transversals.Scales

@[expose] public section

/-!
# From a directory of requests to a physical ledger

A list has one or two names. The same piece index labels a location for
both names. A job at a name and index can therefore cover locations across
many lists, but their combined cardinality must fit the sender's budget.
-/

namespace AlonThree.Descent

open Slots Nested ShortClauses Finset
open scoped Classical
noncomputable section

variable {S C T N I R U V : Type} [Fintype C] {D x k cost : ℕ}

/-- The link between physical locations and the directory. The holder
condition only asks for coverage, and does not require a disjoint union. -/
structure Labels (A : Board C U V D) (p : Directory S C T N)
    (b : Roster C R Unit) (m : Marking R N I k cost) (x : ℕ) where
  token : U → T
  piece : U → I
  bundle : S → C → Finset U
  size : ∀ s c, (bundle s c).card ≤ x
  sender : ∀ c, A.sender c ↔ b.sender c
  marks : ∀ c u, A.marks c u ↔ p.mask b m c (token u) (piece u)
  holder : ∀ s c u, p.holder s c (token u) →
    (∃ d v, A.site c d v = u) ∨ u ∈ bundle s c
  fibers : ∀ n i, ∃ B : Finset U, B.card ≤ D ∧
    ∀ u, n ∈ p.tags (token u) → piece u = i → u ∈ B

namespace Labels

variable {A : Board C U V D} {p : Directory S C T N}
    {b : Roster C R Unit} {m : Marking R N I k cost}
    (l : Labels A p b m x) (g : Quota C)
local notation "W" => Record (p.data b g m)

variable [Fintype U]

def assigned (w : W) (c : C) : Finset U :=
  univ.filter fun u => p.part b g m w c (l.token u) (l.piece u)

/-- A sender with a job is charged for at most one name-piece fiber. -/
theorem assigned_card (w : W) (c : C) : (l.assigned g w c).card ≤ D := by
  rcases p.unique b g m w c with ⟨n, i, job⟩ | idle
  · obtain ⟨B, hB, cover⟩ := l.fibers n i
    refine (card_le_card ?_).trans hB
    intro u hu
    obtain ⟨hn, hi⟩ := job _ _ (mem_filter.mp hu).2
    exact cover u hn hi
  · have empty : l.assigned g w c = ∅ :=
      eq_empty_of_forall_notMem fun u hu => idle _ _ (mem_filter.mp hu).2
    simp [empty]

/-- Every valid record pays for all physical locations, without any
lightness requirement. Each quota removes h units from each of two parts. -/
def ledger : Board.Ledger A (Record.active (P := p.data b g m)) x (Fintype.card C - 2*g.h) where
  retain w := w.kept
  count w := by
    have := g.size (p.totals b g m w)
    omega
  bundle w := l.bundle w.schedule
  assigned := l.assigned g
  size w c _ := l.size _ _
  budget w c _ := l.assigned_card g w c
  payer := by
    intro w c _ u hu
    obtain ⟨ha, hmask⟩ := p.assigns b g m w (mem_filter.mp hu).2
    exact ⟨ha, (l.sender c).mpr (p.intact b g m w ha).1, (l.marks c u).mpr hmask⟩
  cover := by
    intro w u
    rcases p.covered b g m w (l.token u) (l.piece u) with ⟨c, hc, own⟩ | ⟨c, job⟩
    · exact ⟨c, hc, (l.holder _ _ _ own).imp_right Or.inl⟩
    · have ha := (p.assigns b g m w job).1
      exact ⟨c, (p.intact b g m w ha).2, .inr (.inr (mem_filter.mpr ⟨mem_univ _, job⟩))⟩

omit [Fintype U] in
/-- One forbidden-piece set controls all active senders at once. -/
theorem light_list (w : W) (hw : p.light b g m w) (t : T)
    (live : ∃ c ∈ w.kept, p.holder w.schedule c t) :
    ∃ E : Finset I, E.card ≤ 2*cost ∧
      ∀ u, l.token u = t → ∀ c, w.active c → A.marks c u → l.piece u ∈ E := by
  obtain ⟨E, size, protect⟩ := hw t live
  refine ⟨E, size, ?_⟩
  intro u hu c hc hm
  exact protect c hc _ (hu ▸ (l.marks c u).mp hm)

omit [Fintype U] in
/-- At a retained unit each block injects its sites into the pieces of
one list. Only the preimage of the forbidden pieces needs to be avoided. -/
theorem light_block [Fintype V] (w : W) (hw : p.light b g m w)
    (t : T) (c : C) (hc : c ∈ w.kept) (own : p.holder w.schedule c t)
    (d : Fin D) (tok : ∀ v, l.token (A.site c d v) = t)
    (inj : Function.Injective (fun v => l.piece (A.site c d v))) :
    ∃ B : Finset V, B.card ≤ 2*cost ∧
      ∀ a, w.active a → ∀ v, A.marks a (A.site c d v) → v ∈ B := by
  obtain ⟨E, size, protect⟩ := l.light_list g w hw t ⟨c,hc,own⟩
  refine ⟨univ.filter (fun v => l.piece (A.site c d v) ∈ E), ?_, ?_⟩
  · exact (card_le_card_of_injOn _ (fun _ h => (mem_filter.mp h).2) inj.injOn).trans size
  · intro a ha v hm
    exact mem_filter.mpr ⟨mem_univ _, protect _ (tok v) a ha hm⟩

omit [Fintype U] in
/-- The enlarged exterior loss list is determined by the chosen set E,
so the menu of possible enlargements has size at most 2^|I|. The
inequality has its denominators cleared. -/
theorem light_exterior [Fintype I] (w : W) (hw : p.light b g m w) (t : T)
    (live : ∃ c ∈ w.kept, p.holder w.schedule c t)
    (Y : Finset U) (tok : ∀ u ∈ Y, l.token u = t)
    (split : ∀ i, (Y.filter fun u => l.piece u = i).card * Fintype.card I ≤ 2*Y.card)
    {scale : ℕ} (wide : 0 < Fintype.card I) (room : 4*cost*scale ≤ Fintype.card I) :
    ∃ E : Finset I, E.card ≤ 2*cost ∧
      (Y.filter fun u => l.piece u ∈ E).card * scale ≤ Y.card ∧
      ∀ u ∈ Y, ∀ c, w.active c → A.marks c u → l.piece u ∈ E := by
  obtain ⟨E, size, protect⟩ := l.light_list g w hw t live
  refine ⟨E, size, ?_, fun u hu => protect u (tok u hu)⟩
  let B := Y.filter fun u => l.piece u ∈ E
  let f := fun i => Y.filter fun u => l.piece u = i
  have sub : B ⊆ E.biUnion f := by
    intro u hu
    obtain ⟨hy, hi⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨l.piece u, hi, mem_filter.mpr ⟨hy, rfl⟩⟩
  have total : B.card * Fintype.card I ≤ 4 * cost * Y.card := by
    calc
      _ ≤ (∑ i ∈ E, (f i).card) * Fintype.card I :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ _i ∈ E, 2 * Y.card := by
        rw [sum_mul]
        exact sum_le_sum fun i _ => split i
      _ = E.card * (2 * Y.card) := by simp
      _ ≤ 2 * cost * (2 * Y.card) := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ wide
  change B.card * scale * Fintype.card I ≤ Y.card * Fintype.card I
  calc
    _ = B.card * Fintype.card I * scale := by ring
    _ ≤ 4 * cost * Y.card * scale := Nat.mul_le_mul_right _ total
    _ = Y.card * (4 * cost * scale) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ room

end Labels

/-- Pad an arbitrary small set of unavailable units before choosing the
light assignment, for the prescribed schedule. -/
theorem provide_avoiding (p : Directory S C T N) (b : Roster C R Unit)
    (g : Quota C) (m : Marking R N I k cost) (s : S) (F : Finset C)
    (hf : F.card ≤ g.h) (hk : 2*g.h ≤ k)
    (requests : ∀ J, g.admissible J → Disjoint J F → (p.request s J).card ≤ k) :
    ∃ w : Record (p.data b g m), w.schedule = s ∧ Disjoint w.kept F ∧
      p.light b g m w := by
  obtain ⟨J,hj,havoid⟩ := g.pad F hf
  have dis : Disjoint J F := disjoint_left.mpr fun c hc hf => havoid c hf hc
  obtain ⟨w,hs,he,hw⟩ := p.provide b g m s J hj hk (requests J hj dis)
  exact ⟨w,hs,he.symm ▸ dis,hw⟩

end
end AlonThree.Descent
