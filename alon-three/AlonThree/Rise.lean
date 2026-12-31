module

public import AlonThree.RiseBoard
public import AlonThree.RiseBad

@[expose] public section

/-!
# Raising a filled block

Omit units meeting extra deletions along with all faulty units. The retained
senders realize the honest record, while each retained nonsender is free to
encode the next message. This is the filled-block step.
-/

namespace AlonThree.Rise

open ShortClauses Finset

variable {C V : Type} [DecidableEq C] [DecidableEq V] [Fintype V] [Fintype C]
    {D s L loss M H loss' : ℕ} {G : SimpleGraph V} (B : Block V G s L loss)
    {senders : Finset C} {mark : C → C → V → Prop}
    (T : Tester C (Record (data V senders mark H)) Record.active D loss 0)
    (hl : ∀ X : Finset C, X.card = H → ∃ r : Record (data V senders mark H),
      r.kept = univ \ X ∧ ∀ m ∈ r.kept, ∃ Z : Finset V, Z.card ≤ L ∧
        ∀ c, r.active c → ∀ v, mark c m v → v ∈ Z)
    (hm : 3 * M ≤ H) (hh : H ≤ Fintype.card C)

include hl hm hh in
theorem select (E : Finset (C × Fin D × V)) (hf : (faults B E).card ≤ M)
    (extra : Finset (C × Fin D × V)) (he : extra.card ≤ 2 * M) (j : Fin 4) :
    ∃ I : Finset (C × Fin D × V),
      ((board B senders mark D).graph B T).IsNIndepSet ((Fintype.card C - H) * (D * s)) I ∧
      Disjoint I E ∧ Disjoint I extra ∧
      ∀ u ∈ I, u.1 ∉ senders → B.mark u.2.2 = none ∨ B.mark u.2.2 = some j := by
  obtain ⟨X, hX, good, omitExtra⟩ := pad_faults B E extra hf he hm hh
  obtain ⟨r, hr, light⟩ := hl X hX
  obtain ⟨request, _, honest⟩ := (board B senders mark D).honest B T r
  have choice (c : C) (d : Fin D) : ∃ W : Finset V,
      G.IsIndepSet W ∧ W.card = (if c ∈ r.kept then s else 0) ∧
      ∀ v ∈ W, c ∈ r.kept ∧ v ∉ part E c d ∧
        (∀ a, r.active a → ¬ mark a c v) ∧
        (B.mark v = none ∨ B.mark v = some (if c ∈ senders then request c d else j)) := by
    by_cases hc : c ∈ r.kept
    · have hx : c ∉ X := (mem_sdiff.mp (hr ▸ hc : c ∈ univ \ X)).2
      obtain ⟨Z, small, cover⟩ := light c hc
      obtain ⟨W, hi, disj, free, report⟩ :=
        B.select _ (good c hx d) Z (by omega) (if c ∈ senders then request c d else j)
      refine ⟨W, hi.isIndepSet, by simpa [hc] using hi.card_eq, ?_⟩
      intro v hv
      exact ⟨hc, disjoint_left.mp disj hv,
        fun a ha h => disjoint_left.mp free hv (cover a ha v h), report v hv⟩
    · refine ⟨∅, ?_, by simp [hc], by simp⟩
      intro v hv
      exact (notMem_empty v hv).elim
  choose W hw using choice
  let I := univ.filter fun u : C × Fin D × V => u.2.2 ∈ W u.1 u.2.1
  have mem (c : C) (d : Fin D) (v : V) : (c,d,v) ∈ I ↔ v ∈ W c d := by simp [I]
  have parts (c : C) (d : Fin D) : part I c d = W c d := by
    ext v
    exact mem_part.trans (mem c d v)
  have old := old_indep B senders mark I (fun c d => by rw [parts]; exact (hw c d).1)
  refine ⟨I, ⟨honest I old ?_ ?_, ?_⟩, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
  · rintro a ha ⟨c,d,v⟩ hv
    exact ((hw c d).2.2 v ((mem c d v).mp hv)).2.2.1 a ha
  · intro c hc d v hv
    change c ∈ senders at hc
    simpa only [ite_eq_left hc] using ((hw c d).2.2 v ((mem c d v).mp hv)).2.2.2
  · rw [← kept_card r]
    exact card_of_parts I r.kept (fun c d => by rw [parts]; exact (hw c d).2.1)
  · rintro ⟨c,d,v⟩ hv he
    exact ((hw c d).2.2 v ((mem c d v).mp hv)).2.1 (mem_part.mpr he)
  · rintro ⟨c,d,v⟩ hv he
    have hc := ((hw c d).2.2 v ((mem c d v).mp hv)).1
    rw [hr] at hc
    exact (mem_sdiff.mp hc).2 (omitExtra _ he)
  · rintro ⟨c,d,v⟩ hv hc
    change c ∉ senders at hc
    simpa only [ite_eq_right hc] using ((hw c d).2.2 v ((mem c d v).mp hv)).2.2.2

/-- The raised block has deletion reserve M. Its new labels occur only in
the nonsenders, so silence costs the sum of the losses there after paying
for every omission. -/
def block (hp : 0 < loss')
    (budget : loss' + H * D * s ≤ (Fintype.card C - senders.card) * D * loss) :
    Block (C × Fin D × V) ((board B senders mark D).graph B T)
      ((Fintype.card C - H) * (D * s)) M loss' where
  color u := B.color u.2.2
  proper := fun _ _ h => (board B senders mark D).proper_graph B T h
  balanced := balanced B
  mark u := if u.1 ∈ senders then none else B.mark u.2.2
  bad E := M < (faults B E).card
  increasing := fun _ _ h he => he.trans_le (card_le_card (faults_mono B h))
  good_empty := by simp
  positive := hp
  cap := cap B T
  silent I hi hs := silent_bound B senders I (indep_parts B T I hi) hs budget
  select := by
    intro E hf extra he j
    obtain ⟨I, hi, hE, hd, labels⟩ := select B T hl hm hh E (le_of_not_gt hf) extra he j
    refine ⟨I, hi, hE, hd, ?_⟩
    intro u hu
    by_cases hc : u.1 ∈ senders
    · simp [hc]
    · simpa only [ite_eq_right hc] using labels u hu hc

end AlonThree.Rise
