module

public import AlonThree.Operation
public import AlonThree.RiseCount
public import AlonThree.RiseRecords

@[expose] public section

/-!
# The filled graph of a rise

The old graph consists of disjoint copies of the block graph. A job
addresses the same site in all D copies in one unit. This gives a ledger
with no exterior cost and at most D assigned physical sites per sender.
-/

namespace AlonThree.Rise

open ShortClauses Finset

variable {V C : Type} [Fintype V] {G : SimpleGraph V} {s L loss D H : ℕ}
    (B : Block V G s L loss)

def board (senders : Finset C) (mark : C → C → V → Prop) (D : ℕ) :
    Board C (C × Fin D × V) V D where
  old := {
    Adj := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ G.Adj u.2.2 v.2.2
    symm := by
      constructor
      rintro u v ⟨a,b,h⟩
      exact ⟨a.symm,b.symm,h.symm⟩
    loopless := by
      constructor
      exact fun u h => h.2.2.ne rfl }
  color u := B.color u.2.2
  proper := fun _ _ h => B.proper h.2.2
  site c d := ⟨fun v => (c,d,v), fun _ _ h => congrArg (fun u => u.2.2) h⟩
  sender c := c ∈ senders
  marks c u := mark c u.1 u.2.2

variable [DecidableEq C] [DecidableEq V]

theorem old_indep (senders : Finset C) (mark : C → C → V → Prop)
    (I : Finset (C × Fin D × V)) (h : ∀ c d, G.IsIndepSet (part I c d)) :
    (board B senders mark D).old.IsIndepSet I := by
  rintro ⟨c,d,v⟩ hv ⟨m,j,w⟩ hw _ edge
  change c = m ∧ d = j ∧ G.Adj v w at edge
  obtain ⟨rfl,rfl,adj⟩ := edge
  exact h c d (mem_part.mpr hv) (mem_part.mpr hw) adj.ne adj

variable [Fintype C] {senders : Finset C} {mark : C → C → V → Prop}

def assigned (D : ℕ) (r : Record (data V senders mark H)) (c : C) :
    Finset (C × Fin D × V) :=
  match r.job c with
  | none => ∅
  | some (m,v) => univ.image fun d : Fin D => (m,d,v)

def ledger (senders : Finset C) (mark : C → C → V → Prop) (D H : ℕ) :
    Board.Ledger (board B senders mark D)
      (Record.active (P := data V senders mark H)) 0 (Fintype.card C - H) where
  retain r := r.kept
  count := kept_card
  bundle _ _ := ∅
  assigned := assigned D
  size := by simp
  budget := by
    intro r c _
    unfold assigned
    cases r.job c with
    | none => simp
    | some z => exact card_image_le.trans (by simp)
  payer := by
    intro r c _ u hu
    unfold assigned at hu
    cases e : r.job c with
    | none => simp [e] at hu
    | some z =>
      obtain ⟨m,v⟩ := z
      rw [e] at hu
      obtain ⟨d,_,rfl⟩ := mem_image.mp hu
      exact (job_info r e).2
  cover := by
    rintro r ⟨m,d,v⟩
    by_cases h : m ∈ r.kept
    · exact ⟨m,h,.inl ⟨d,v,rfl⟩⟩
    obtain ⟨c,hc,job⟩ := omitted r h v
    refine ⟨c,hc,.inr (.inr ?_)⟩
    unfold assigned
    rw [job]
    exact mem_image.mpr ⟨d,mem_univ _,rfl⟩

variable (T : Tester C (Record (data V senders mark H)) Record.active D loss 0)

theorem indep_parts (I : Finset (C × Fin D × V))
    (hi : ((board B senders mark D).graph B T).IsIndepSet I) (c : C) (d : Fin D) :
    G.IsIndepSet (part I c d) := by
  intro v hv w hw ne adj
  exact hi (mem_part.mp hv) (mem_part.mp hw)
    (fun e => ne (congrArg (fun u => u.2.2) e)) (.inl ⟨rfl,rfl,adj⟩)

theorem cap (I : Finset (C × Fin D × V))
    (hi : ((board B senders mark D).graph B T).IsIndepSet I) :
    I.card ≤ (Fintype.card C - H) * (D * s) := by
  refine Board.cap _ B T (ledger B senders mark D H) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => ⟨rfl,rfl,h⟩) le_rfl ?_ I hi ?_
  · intro J _ bounds r c _
    have h := sum_le_sum (s := univ) (fun d _ => bounds c d)
    simpa [ledger] using h
  · exact fun c _ d => B.cap _ (indep_parts B T I hi c d)

end AlonThree.Rise
