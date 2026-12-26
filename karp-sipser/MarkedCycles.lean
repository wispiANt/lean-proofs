module
public import KarpSipserParity
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Connected and internally 2-regular. In a finite simple graph each
such set determines one induced unoriented cycle. -/
def Circle (H : V → V → Prop) (S : Finset V) :=
  3 ≤ S.card ∧
  (∀ i ∈ S, (S.filter (H i)).card = 2) ∧
  ∀ T : Finset V, T ⊂ S → T.Nonempty → ∃ i ∈ T, ∃ j ∈ S \ T, H i j

/-- One record per isolated odd cycle, two per isolated 4k cycle, one per
other special cycle. The second field is the marked degree-two class. -/
def Recorded (H : V → V → Prop) (S A : Finset V) :=
  Circle H S ∧ A ⊆ S ∧ (∀ i ∈ A, (univ.filter (H i)).card = 2) ∧
  ((S.card % 2 = 1 ∧ A = S) ∨
   (4 ∣ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, H i j → (i ∈ A ↔ j ∉ A)))

def records (H : V → V → Prop) :=
  univ.filter fun q : Finset V × Finset V => Recorded H q.1 q.2

/-- Abstract effect of adding a fresh degree-three star at x. -/
structure Extension (H J : V → V → Prop) (x : V) : Prop where
  old : ∀ i j, H i j → J i j
  new : ∀ i j, J i j → ¬ H i j → i = x ∨ j = x
  iso : ∀ j, ¬ H x j
  high : 3 ≤ (univ.filter (J x)).card
  ends : ∀ i, J x i → 3 ≤ (univ.filter (H i)).card

variable {H J : V → V → Prop} {x : V} {S A : Finset V}
omit [DecidableEq V] in
theorem on_set (r : Extension H J x) (a : x ∉ S) :
    ∀ i ∈ S, ∀ j ∈ S, J i j ↔ H i j := by
  refine fun i hi j hj => ⟨fun e => ?_,r.old i j⟩
  by_contra no
  rcases r.new i j e no with rfl|rfl
  · exact a hi
  · exact a hj

theorem no_center (r : Extension H J x) (m : Recorded J S A) : x ∉ S := by
  intro h
  have notA : x ∉ A := by
    intro u
    have := m.2.2.1 x u
    have := r.high
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.filter (J x)).card by rw [m.1.2.1 x h]; decide)
  obtain ⟨s,e⟩ := mem_filter.mp hj
  have ja : j ∈ A := by
    rcases m.2.2.2 with ⟨_,eq⟩|⟨_,alt⟩
    · exact eq.symm ▸ s
    exact by_contra fun nj => notA ((alt x h j s e).mpr nj)
  have d := (r.ends j e).trans (card_le_card (show univ.filter (H j) ⊆ univ.filter (J j) from fun _ a => mem_filter.mpr ⟨mem_univ _,r.old j _ (mem_filter.mp a).2⟩))
  rw [m.2.2.1 j ja] at d
  omega

theorem records_eq (r : Extension H J x) (sym : ∀ i j, J i j → J j i) :
    records J = records H := by
  ext ⟨S,A⟩
  simp only [records,mem_filter,mem_univ,true_and]
  by_cases a : x ∈ S
  · refine iff_of_false (fun m => no_center r m a) (fun m => ?_)
    have := m.1.2.1 x a
    simp [r.iso] at this
  have eq := on_set r a
  have C : Circle J S ↔ Circle H S := by
    unfold Circle
    refine and_congr_right fun _ => and_congr ?_ ?_
    · refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [filter_congr (eq i hi)]
    refine forall_congr' fun T => forall_congr' fun t => forall_congr' fun _ =>
      exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right fun hj =>
        eq i (t.1 hi) j (mem_sdiff.mp hj).1
  unfold Recorded
  refine and_congr C (and_congr_right fun sub => and_congr ?_ ?_)
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    by_cases adj : J x i
    · have d := r.ends i adj
      have g := d.trans (card_le_card (show univ.filter (H i) ⊆ univ.filter (J i) from fun _ a => mem_filter.mpr ⟨mem_univ _,r.old i _ (mem_filter.mp a).2⟩))
      omega
    have row : J i = H i := by
      funext j
      refine propext ⟨fun e => ?_,r.old i j⟩
      by_contra no
      rcases r.new i j e no with rfl|rfl
      · exact a (sub hi)
      · exact adj (sym _ _ e)
    rw [row]
  refine or_congr_right <| and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [eq i hi j hj]

#print axioms records_eq
end
end Joint
