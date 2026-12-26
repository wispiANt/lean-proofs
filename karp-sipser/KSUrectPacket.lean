module
public import KSUrectSelect
@[expose] public section
namespace URect
open Finset KS KSLocal U
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} {P : Finset V} {t R B L : ℕ}
variable {a : Clock E P} {I : Finset V}

structure Packet (a : Clock E P) (t R L : ℕ) (I : Finset V) : Prop where
  clos : closed a t I
  sinks : ∃ T ⊆ I, T.card * R ≤ I.card ∧
    ∀ v ∈ I, v ∉ T → ∃ y ∈ I, a.dep y v
  components : ∀ X ⊆ I, X.Nonempty →
    (∀ i ∈ I, ∀ j ∈ I, a.dep i j → (i ∈ X ↔ j ∈ X)) → L ≤ X.card

theorem Packet.add (h : Packet a t R L I) {v : V} (hv : t < a.rank v)
    (hr : R ≤ (cone a t v \ I).card) (hl : L ≤ (cone a t v).card) :
    Packet a t R L (I ∪ cone a t v) := by
  let C := cone a t v
  have c := cone_closed a hv
  constructor
  · exact ⟨fun i hi => (mem_union.mp hi).elim (h.clos.1 i) (c.1 i),
      fun i hi j tj d => (mem_union.mp hi).elim
        (fun g => mem_union_left _ (h.clos.2 i g j tj d))
        (fun g => mem_union_right _ (c.2 i g j tj d))⟩
  · obtain ⟨T,sub,b,more⟩ := h.sinks
    refine ⟨insert v T,insert_subset (mem_union_right _ (cone_self _ _ _))
      (sub.trans subset_union_left),?_,?_⟩
    · have low := Nat.mul_le_mul_right R (card_insert_le v T)
      rw [Nat.add_mul,one_mul] at low
      have eq := card_sdiff_add_card (cone a t v) I
      rw [union_comm] at eq
      omega
    intro i hi out
    obtain ⟨ne,nt⟩ := not_or.mp (mt mem_insert.mpr out)
    rcases mem_union.mp hi with a' | b'
    · obtain ⟨y,hy,d⟩ := more i a' nt
      exact ⟨y,mem_union_left _ hy,d⟩
    obtain ⟨y,hy,d⟩ := cone_prev a hv b' ne
    exact ⟨y,mem_union_right _ hy,d⟩
  · intro X sub ne cl
    by_cases meet : ∃ y ∈ C, y ∈ X
    · have cm : C ⊆ X := cone_inside a hv
        (fun i hi j hj => cl i (mem_union_right _ hi) j (mem_union_right _ hj)) meet
      exact hl.trans (card_le_card cm)
    exact h.components X (fun y hy => (mem_union.mp (sub hy)).resolve_right
      (fun yc => meet ⟨y,yc,hy⟩)) ne
      (fun i hi j hj => cl i (mem_union_left _ hi) j (mem_union_left _ hj))

theorem cone_bound (a : Clock E P) {v : V} (hv : t < a.rank v)
    (small : ∀ w, t < a.rank w → a.dep v w → (cone a t w \ I).card ≤ L) :
    (cone a t v \ I).card ≤ 1 + (neigh E (a.activator v)).card * L := by
  classical
  let N := (neigh E (a.activator v)).filter fun w => t < a.rank w ∧ a.dep v w
  let D := fun w => cone a t w
  have kids (w) (h : w ∈ N) := (mem_filter.mp h).2
  have closed' : closed a t (insert v (N.biUnion D)) := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with rfl | old
      · assumption
      obtain ⟨w,hw,h⟩ := mem_biUnion.mp old
      exact (cone_closed a (kids w hw).1).1 _ h
    · intro i hi j tj d
      apply mem_insert_of_mem
      rcases mem_insert.mp hi with rfl | old
      · exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_neigh.mpr (.inl d.2.2),tj,d⟩,cone_self _ _ _⟩
      obtain ⟨w,hw,h⟩ := mem_biUnion.mp old
      exact mem_biUnion.mpr ⟨w,hw,(cone_closed a (kids w hw).1).2 i h j tj d⟩
  have sub : cone a t v \ I ⊆ insert v (N.biUnion fun w => D w \ I) := by
    intro i hi
    obtain ⟨ic,ii⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp ((mem_cone a).mp ic _ closed' (mem_insert_self _ _)) with rfl | old
    · exact mem_insert_self _ _
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp old
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨w,hw,mem_sdiff.mpr ⟨h,ii⟩⟩)
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  rw [add_comm]
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans ((sum_le_sum
    (fun w hw => small w (kids w hw).1 (kids w hw).2)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem packet (a : Clock E P) (t : ℕ) (r : 0 < R) (l : R ≤ L)
    (b : L ≤ B) (deg : ∀ x, 1 + (neigh E x).card * L ≤ B) :
    ∃ I : Finset V, Packet a t R L I ∧ I.card ≤ 2*B ∧
      (B ≤ I.card ∨ ∀ v, t+L ≤ a.rank v → ∃ i ∈ I, near E (2*R) v i) := by
  classical
  let F := univ.powerset.filter fun I => Packet a t R L I ∧ I.card ≤ 2*B
  have empty : Packet a t R L ∅ :=
    ⟨by simp [closed],⟨∅,by simp⟩,by simp⟩
  have test (I) : I ∈ F ↔ Packet a t R L I ∧ I.card ≤ 2*B := by simp [F]
  obtain ⟨I,hi,mx⟩ := exists_max_image F Finset.card ⟨∅,(test _).mpr ⟨empty,by simp⟩⟩
  obtain ⟨p,upper⟩ := (test _).mp hi
  refine ⟨I,p,upper,?_⟩
  by_cases large : B ≤ I.card
  · exact .inl large
  have forbid (v : V) (hv : t < a.rank v) (hr : R ≤ (cone a t v \ I).card)
      (hl : L ≤ (cone a t v).card) : B < (cone a t v \ I).card := by
    have eq := card_sdiff_add_card (cone a t v) I
    rw [union_comm] at eq
    by_contra! small
    have z := mx _ ((test _).mpr ⟨p.add hv hr hl,by omega⟩)
    omega
  right
  intro v hv
  apply cone_touch a r (show t+R ≤ a.rank v by omega)
  by_contra! big
  have high := forbid v (by omega) big (cone_large a hv)
  let X := univ.filter fun v => t < a.rank v ∧ L ≤ (cone a t v \ I).card
  have xt (y) : y ∈ X ↔ t < a.rank y ∧ L ≤ (cone a t y \ I).card := by simp [X]
  obtain ⟨x,hx,m⟩ := exists_min_image X a.rank ⟨v,(xt _).mpr ⟨by omega,by omega⟩⟩
  obtain ⟨tx,g⟩ := (xt _).mp hx
  have lg := forbid x tx (l.trans g) (g.trans (card_le_card sdiff_subset))
  apply lg.not_ge
  refine (cone_bound a tx ?_).trans (deg _)
  intro y ty d
  by_contra! z
  have h := m y ((xt _).mpr ⟨ty,z.le⟩)
  exact h.not_gt ((a.step x (by omega)).2.2.2 y d.1 d.2.1 d.2.2).2
end
end URect
