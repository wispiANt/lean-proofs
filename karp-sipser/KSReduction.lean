module

public import KSBridge

@[expose] public section

/-! Deterministic reduction from failure of the exact matching formula
to the two-stage events, on the actual edge projections of the graph. -/
namespace KS
open Finset
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R]

def core (E : L → R → Prop) := Classical.choose (terminal_exists E)
def steps (E : L → R → Prop) := Classical.choose (Classical.choose_spec (terminal_exists E))

theorem run (E : L → R → Prop) :
    Peels E (core E) (steps E) ∧ Terminal (core E) :=
  Classical.choose_spec (Classical.choose_spec (terminal_exists E))

theorem canonical {E H : L → R → Prop} {k : ℕ} (p : Peels E H k) (h : Terminal H) :
    H = core E ∧ k = steps E := confluence p h (run E).1 (run E).2

def iso (E : L → R → Prop) := isolates (core E) (steps E)

theorem iso_rev (E : L → R → Prop) :
    iso (rev E) = isolates (rev (core E)) (steps E) := by
  obtain ⟨a,b⟩ := canonical (run E).1.reverse (run E).2.reverse
  rw [a,b]
  rfl

variable [DecidableEq L] [DecidableEq R]

theorem bound (E : L → R → Prop) (bal : Fintype.card L = Fintype.card R) :
    nu E + max (iso E) (iso (rev E)) ≤ Fintype.card L := by
  rw [iso_rev]
  exact peeling_bound (run E).1 bal

/-- Exactness is equivalent to saturating at least one live side. -/
theorem exact_iff (E : L → R → Prop) (bal : Fintype.card L = Fintype.card R) :
    nu E = Fintype.card L - max (iso E) (iso (rev E)) ↔
    nu (core E) = (live (core E)).card ∨ nu (core E) = (live (rev (core E))).card := by
  rw [iso_rev]
  change nu E = Fintype.card L - max (isolates (core E) (steps E)) _ ↔ _
  refine ⟨?_,peeling_exact (run E).1 bal⟩
  intro eq
  have a := (run E).1.account
  have b := (run E).1.reverse.account
  rw [(run E).1.matching] at eq
  omega

omit [Fintype L] [Fintype R] in
def outside (E : L → R → Prop) (S : Finset L) (A : Finset R) (i : L) (j : R) :=
  E i j ∧ i ∉ S ∧ j ∉ A

open scoped Classical in
def firstSample (E : L → R → Prop) (S : Finset L) (A : Finset R) : Finset (Slots S A) :=
  univ.filter fun x => E x.1.val x.2.val

open scoped Classical in
def sample (E : L → R → Prop) := (univ : Finset (L × R)).filter fun x => E x.1 x.2

theorem actual_completion {E H : L → R → Prop} {k : ℕ} {S : Finset L}
    (p : Peels E H k) (h : Terminal H) (w : Witness E H S) :
    completes S (nbr H S) (outside E S (nbr H S)) (D (rev E)).card
      (firstSample E S (nbr H S)) (sample E) := by
  classical
  refine ⟨E,H,k,p,h,w,rfl,le_rfl,?_,?_⟩
  · intro i j
    constructor
    · rintro (old | ⟨y,hy,rfl,rfl⟩)
      · exact ⟨old.1,old.2.1⟩
      · exact ⟨(mem_filter.mp hy).2,y.1.property⟩
    · rintro ⟨e,hi⟩
      by_cases hj : j ∈ nbr H S
      · exact .inr ⟨(⟨i,hi⟩,⟨j,hj⟩),mem_filter.mpr ⟨mem_univ _,e⟩,rfl,rfl⟩
      · exact .inl ⟨e,hi,hj⟩
  · intros
    simp [sample]

/-- Both parts of the rectangle have minimum internal degree two. -/
def Internal (E : L → R → Prop) (S : Finset L) (A : Finset R) :=
  (∀ i ∈ S, ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ E i v ∧ E i w) ∧
  (∀ j ∈ A, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ E u j ∧ E v j)

def Obstruction (E : L → R → Prop) :=
  ∃ (S : Finset L) (A : Finset R),
    A.card + 1 = S.card ∧ Internal E S A ∧
    (∀ t, S.card + (senders E t).card ≤ (D E).card) ∧
    completes S A (outside E S A) (D (rev E)).card (firstSample E S A) (sample E)

theorem obstruction_of_witness {E H : L → R → Prop} {k : ℕ}
    (p : Peels E H k) (h : Terminal H) (w : ∃ S, Witness E H S) :
    Obstruction E := by
  obtain ⟨S,hs⟩ := w
  refine ⟨S, nbr H S, hs.rect.size, ⟨?_,?_⟩,hs.small,actual_completion p h hs⟩
  · intro i hi
    obtain ⟨v,hv,w,hw,ne,a,b⟩ := hs.rect.rows i hi
    exact ⟨v,hv,w,hw,ne,terminal_sub p _ _ a,terminal_sub p _ _ b⟩
  · intro j hj
    obtain ⟨u,hu,v,hv,ne,a,b⟩ := hs.rect.cols j hj
    exact ⟨u,hu,v,hv,ne,terminal_sub p _ _ a,terminal_sub p _ _ b⟩

/-- No probabilistic assumptions. Either the exact formula holds or each
orientation produces an obstruction on the original graph. -/
theorem failure_forces_both (E : L → R → Prop) (bal : Fintype.card L = Fintype.card R)
    (fail : nu E ≠ Fintype.card L - max (iso E) (iso (rev E))) :
    Obstruction E ∧ Obstruction (rev E) := by
  rw [iso_rev] at fail
  obtain ⟨p,h⟩ := run E
  obtain ⟨a,b⟩ := (exact_or_witnesses p h bal).resolve_left fail
  exact ⟨obstruction_of_witness p h a,obstruction_of_witness p.reverse h.reverse b⟩

open scoped Classical in
def doubleHits (E : L → R → Prop) (t : ℕ) : Finset R :=
  univ.filter fun v => ∃ u x, u ≠ x ∧ E u v ∧ E x v ∧
    KSWarning.msg E t u v ∧ KSWarning.msg E t x v

omit [DecidableEq R] in
theorem message_bound (E : L → R → Prop) (t : ℕ) :
    (senders E t).card + nu E ≤ Fintype.card L + (doubleHits E (t+1)).card := by
  classical
  apply (hallBound E (senders E t)).trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro v hv
  obtain ⟨u,hu,e⟩ := mem_nbr.mp hv
  obtain ⟨m,x,ne,ex,mx⟩ := KSWarning.twoSenders E t u v (mem_filter.mp hu).2 e
  exact mem_filter.mpr ⟨mem_univ _,u,x,ne.symm,e,ex,m,mx⟩

#print axioms canonical
#print axioms exact_iff
#print axioms failure_forces_both
#print axioms message_bound
end
end KS
