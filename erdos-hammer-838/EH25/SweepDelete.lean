module

public import EH25.SweepUniform

/-! Ordered restriction of configurations and chronological lists. -/

@[expose] public section
namespace EH25.SweepCodes
open SweepOrder SweepRamsey
variable {A D U : Type} {m n : Nat} {r s : Raw A D U}

abbrev Rule (A U : Type) := U → U → Pattern A

def diagonal (q : Rule A U) : U → Pattern A := fun u => q u u

/-- Stage requirements may read both refinement labels. -/
structure Orders (q : Rule A U) (n : Nat) (r : Raw A D U) : Prop where
  chron : Linear r.chron n
  sl : Linear r.sl n
  force : ∀ x y : Event A, x.1 < n → y.1 < n →
    rel (q (r.label x.1) (r.label y.1)) x y → rawRel r.chron x y

theorem Orders.proper {q : Rule A U} (h : Orders q n r) : Proper (diagonal q) n r := by
  refine ⟨h.chron,h.sl,?_⟩
  intro x y hx hy eq
  have p := h.force x y hx hy
  rw [← eq] at p
  exact p

theorem Orders.expand {q : Rule A U} {t : Table A D U}
    (h : Proper (diagonal q) n (expand t)) : Orders q n (expand t) :=
  ⟨h.chron,h.sl,fun x y hx hy => h.force x y hx hy rfl⟩

theorem compare_pos (e : Emb m n) {i j : Nat} (hi : i < m) (hj : j < m) :
    compare (e.atPos i) (e.atPos j) = compare i j := by
  rcases Nat.lt_trichotomy i j with p|rfl|p
  · rw [Nat.compare_eq_lt.mpr p,Nat.compare_eq_lt.mpr (e.inc i j p hj)]
  · simp
  · rw [Nat.compare_eq_gt.mpr p,Nat.compare_eq_gt.mpr (e.inc j i p hi)]

theorem inj_pos (e : Emb m n) {i j : Nat} (hi : i < m) (hj : j < m)
    (eq : e.atPos i = e.atPos j) : i = j :=
  Nat.compare_eq_eq.mp ((compare_pos e hi hj).symm.trans (Nat.compare_eq_eq.mpr eq))

theorem inj_event (e : Emb m n) {x y : Event A} (hx : x.1 < m) (hy : y.1 < m)
    (eq : liftPos e x = liftPos e y) : x = y :=
  Prod.ext (inj_pos e hx hy (congrArg Prod.fst eq)) (show (liftPos e x).2 = (liftPos e y).2 from congrArg Prod.snd eq)

theorem Linear.restrict {R S : Event A → Event A → Bool} (h : Linear R n) (e : Emb m n)
    (proj : ∀ x y : Event A, x.1 < m → y.1 < m →
      R (liftPos e x) (liftPos e y) = S x y) : Linear S m := by
  have inside (x : Event A) (hx : x.1 < m) : (liftPos e x).1 < n := e.inside _ hx
  constructor
  · intro x hx
    simpa only [rawRel,proj x x hx hx] using h.irrefl _ (inside x hx)
  · intro x y hx hy
    have p := h.total _ _ (inside x hx) (inside y hy)
    simp only [rawRel,proj x y hx hy,proj y x hy hx] at p
    exact p.imp_left (inj_event e hx hy)
  · intro x y z hx hy hz
    simpa only [rawRel,proj x y hx hy,proj y z hy hz,proj x z hx hz] using
      h.trans _ _ _ (inside x hx) (inside y hy) (inside z hz)

theorem Orders.restrict {q : Rule A U} (h : Orders q n r) {e : Emb m n} (p : Induced r s e) :
    Orders q m s := by
  refine ⟨h.chron.restrict e p.chron,h.sl.restrict e p.sl,?_⟩
  intro x y hx hy
  have f := h.force (liftPos e x) (liftPos e y) (e.inside _ hx) (e.inside _ hy)
  unfold rawRel at f
  rw [p.chron x y hx hy] at f
  simpa only [rel,liftPos,p.label _ hx,p.label _ hy,compare_pos e hx hy] using! f

/-- An inverse on retained repetitions. No values outside the image are read. -/
noncomputable def down (e : Emb m n) (x : Event A) : Option (Event A) := by
  classical
  exact if h : ∃ i, i < m ∧ e.atPos i = x.1 then some (h.choose,x.2) else none

theorem down_iff (e : Emb m n) (x y : Event A) :
    down e x = some y ↔ y.1 < m ∧ liftPos e y = x := by
  unfold down
  split
  next h =>
    have mem : h.choose < m := h.choose_spec.1
    have eq : liftPos e (h.choose,x.2) = x := Prod.ext h.choose_spec.2 rfl
    constructor
    · intro p
      cases Option.some.inj p
      exact ⟨mem,eq⟩
    · rintro ⟨hy,p⟩
      exact congrArg some (inj_event e mem hy (eq.trans p.symm))
  next h =>
    exact iff_of_false (by simp) (fun ⟨hy,p⟩ => h ⟨_,hy,congrArg Prod.fst p⟩)

theorem down_miss {e : Emb m n} {x : Event A} (p : down e x = none)
    {i : Nat} (hi : i < m) : e.atPos i ≠ x.1 := by
  intro eq
  have t := (down_iff e x (i,x.2)).mpr ⟨hi,Prod.ext eq rfl⟩
  rw [p] at t
  contradiction

structure Listing (R : Event A → Event A → Bool) (n : Nat) (xs : List (Event A)) : Prop where
  sorted : xs.Pairwise (rawRel R)
  all : ∀ x, x ∈ xs ↔ x.1 < n

theorem Listing.restrict {xs : List (Event A)} (h : Listing r.chron n xs)
    {e : Emb m n} (p : Induced r s e) :
    Listing s.chron m (xs.filterMap (down e)) := by
  constructor
  · apply h.sorted.filterMap
    intro x y xy a ha b hb
    obtain ⟨ma,rfl⟩ := (down_iff e x a).mp ha
    obtain ⟨mb,rfl⟩ := (down_iff e y b).mp hb
    exact (p.chron a b ma mb).symm.trans xy
  · intro x
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨y,_,hy⟩
      exact ((down_iff e y x).mp hy).1
    · intro hx
      exact ⟨liftPos e x,(h.all _).mpr (e.inside _ hx),(down_iff e _ _).mpr ⟨hx,rfl⟩⟩

end EH25.SweepCodes
