module

public import AlonThree.Tester

@[expose] public section

/-!
# Records for a rise

The sender's single job is either idle or one unit-site pair. That pair
stands for the same coordinate in every block of the unit. No block index
is needed in the circuit.
-/

namespace AlonThree.Rise

open ShortClauses Finset

def data (V : Type) {C : Type} [Fintype C] (senders : Finset C)
    (mark : C → C → V → Prop) (H : ℕ) :
    RecordData Unit C C (C × V) (Option (C × V)) where
  group := ∅
  high := 0
  low := Fintype.card C - H
  ownRow := some
  ok c j := ∀ z, j = some z → c ∈ senders ∧ mark c z.1 z.2
  touches _ j z := j = some z
  owner _ c z := c = z.1
  on _ j := j.isSome

variable {C V : Type} [Fintype C] [DecidableEq C]
    {senders : Finset C} {mark : C → C → V → Prop} {H L : ℕ}

theorem kept_card (r : Record (data V senders mark H)) :
    r.kept.card = Fintype.card C - H := by
  simpa [data] using r.lower

theorem active_iff (r : Record (data V senders mark H)) (c : C) :
    r.active c ↔ (r.job c).isSome := by
  simp [Record.active, data]

theorem active_kept (r : Record (data V senders mark H)) {c : C} (ha : r.active c) :
    c ∈ r.kept :=
  r.intact c ((active_iff r c).mp ha) c rfl

theorem active_sender (r : Record (data V senders mark H)) {c : C} (ha : r.active c) :
    c ∈ senders := by
  have hon := (active_iff r c).mp ha
  cases hj : r.job c with
  | none => simp [hj] at hon
  | some z => exact (r.valid c z hj).1

theorem job_info (r : Record (data V senders mark H)) {c m : C} {v : V}
    (h : r.job c = some (m,v)) : c ∈ r.kept ∧ r.active c ∧ c ∈ senders ∧ mark c m v := by
  have ha := (active_iff r c).mpr (by simp [h])
  exact ⟨active_kept r ha, ha, r.valid c (m,v) h⟩

theorem omitted (r : Record (data V senders mark H)) {m : C}
    (hm : m ∉ r.kept) (v : V) : ∃ c ∈ r.kept, r.job c = some (m,v) := by
  rcases r.cover (m,v) with ⟨c,hc,e⟩ | ⟨c,h⟩
  · change c = m at e
    exact (hm (e ▸ hc)).elim
  · exact ⟨c,(job_info r (m := m) (v := v) h).1,h⟩

/-- Invert the injection of requested pairs into senders. Senders outside
the image are idle. Thus there are no additional active marks beyond those
already bounded in the allocation. -/
theorem light (X : Finset C) (hX : X.card = H) (f : (↥X × V) ↪ C)
    (ok : ∀ z, f z ∈ senders ∧ f z ∉ X ∧ mark (f z) z.1.val z.2)
    (sparse : ∀ m ∉ X, ∃ B : Finset V, B.card ≤ L ∧ ∀ z v, mark (f z) m v → v ∈ B) :
    ∃ r : Record (data V senders mark H), r.kept = univ \ X ∧
      ∀ m ∈ r.kept, ∃ B : Finset V, B.card ≤ L ∧ ∀ c, r.active c → ∀ v, mark c m v → v ∈ B := by
  let job (c : C) := (Function.partialInv f c).map fun z => (z.1.val,z.2)
  have source (c : C) (hon : (job c).isSome) : ∃ z, f z = c := by
    cases e : Function.partialInv f c with
    | none => simp [job,e] at hon
    | some z => exact ⟨z,(f.injective.isPartialInv z c).mp e⟩
  have assigned (z : ↥X × V) : job (f z) = some (z.1.val,z.2) := by
    simp [job,Function.partialInv_left f.injective]
  let r : Record (data V senders mark H) := {
    schedule := ()
    kept := univ \ X
    job := job
    upper := by simp [data]
    lower := by simp [data, card_sdiff_of_subset (subset_univ X), hX]
    valid := by
      intro c z e
      obtain ⟨q,rfl⟩ := source c (by simp [e])
      rw [assigned] at e
      obtain rfl := Option.some.inj e
      exact ⟨(ok q).1,(ok q).2.2⟩
    cover := by
      rintro ⟨m,v⟩
      by_cases h : m ∈ X
      · exact .inr ⟨_, assigned (⟨m,h⟩,v)⟩
      · exact .inl ⟨m,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩
    intact := by
      intro c hon d he
      change some d = some c at he
      obtain rfl := Option.some.inj he
      obtain ⟨z,rfl⟩ := source d hon
      exact mem_sdiff.mpr ⟨mem_univ _,(ok z).2.1⟩ }
  refine ⟨r,rfl,?_⟩
  intro m hm
  obtain ⟨B,hB,cover⟩ := sparse m (mem_sdiff.mp hm).2
  refine ⟨B,hB,?_⟩
  intro c ha
  obtain ⟨z,rfl⟩ := source c ((active_iff r c).mp ha)
  exact cover z

end AlonThree.Rise
