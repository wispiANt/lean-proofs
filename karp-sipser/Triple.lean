module
public import MarkedCycles
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {i j x y z w : Fin n}
def triple (s : Board n) (x y z w : Fin n) := insert (U.key x w) (add s x y z)
abbrev H (s : Board n) := core (U.net s)
def Hi (s : Board n) (i : Fin n) := i ∈ W s ∧ 3 ≤ (univ.filter (H s i)).card

theorem triple_W (h : x ∈ isoV (U.net s)) (a : y ∈ W s) (b : z ∈ W s)
    (d : y < z) (c : w ∈ W s) :
    W (triple s x y z w) = insert x (W s) := by
  have e : x ≠ w := fun eq => iso_out h (eq.symm ▸ c)
  have ac : x ∈ W (add s x y z) := by rw [add_W h a b d]; simp
  have bc : w ∈ W (add s x y z) := by rw [add_W h a b d]; exact mem_insert_of_mem c
  refine Eq.trans (Pin.add_edge ?_) (add_W h a b d)
  rcases e.lt_or_gt with l | l
  · rw [U.key,min_eq_left l.le,max_eq_right l.le]; exact ⟨l,ac,bc⟩
  rw [U.key,min_eq_right l.le,max_eq_left l.le]; exact ⟨l,bc,ac⟩

theorem triple_row (h : x ∈ isoV (U.net s)) (a : y ∈ W s) (b : z ∈ W s)
    (d : y < z) (c : w ∈ W s) (i : Fin n) :
    H (triple s x y z w) x i ↔ i = y ∨ i = z ∨ i = w := by
  unfold H
  rw [core_inside (U.sym _) (triple_W h a b d c)]
  constructor
  · rintro ⟨⟨ne,mm⟩,_⟩
    rcases mem_insert.mp mm with eq|a'
    · rw [URect.key_eq] at eq
      rcases eq with ⟨_,rfl⟩|⟨_,e⟩
      · simp
      exact (ne e.symm).elim
    rcases (add_row h a b i).mp ⟨ne,a'⟩ with rfl|rfl <;> simp
  rintro (rfl|rfl|rfl)
  · have e := (add_row h a b i).mpr (.inl rfl)
    exact ⟨⟨e.1,mem_insert_of_mem e.2⟩,mem_insert_self _ _,mem_insert_of_mem a⟩
  · have e := (add_row h a b i).mpr (.inr rfl)
    exact ⟨⟨e.1,mem_insert_of_mem e.2⟩,mem_insert_self _ _,mem_insert_of_mem b⟩
  exact ⟨⟨fun eq => iso_out h (eq.symm ▸ c),mem_insert_self _ _⟩,
    mem_insert_self _ _,mem_insert_of_mem c⟩

theorem triple_ext (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    Extension (H s) (H (triple s x y z w)) x := by
  have l := triple_W h a.1 b.1 d c.1
  have r := triple_row h a.1 b.1 d c.1
  constructor
  · intro i j
    unfold H
    rw [core_inside (U.sym s) (L:=W s) rfl,core_inside (U.sym _) l]
    rintro ⟨ed,p,q⟩
    have u := add_sub (x:=x) (y:=y) (z:=z) ed
    exact ⟨⟨u.1,mem_insert_of_mem u.2⟩,mem_insert_of_mem p,mem_insert_of_mem q⟩
  · intro i j
    unfold H
    rw [core_inside (U.sym s) (L:=W s) rfl,core_inside (U.sym _) l]
    rintro ⟨⟨ne,mm⟩,p,q⟩ no
    by_cases f : i = x
    · exact .inl f
    by_cases g : j = x
    · exact .inr g
    rcases mem_insert.mp mm with a'|a'
    · rcases (URect.key_eq _ _ _ _).mp a' with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp
    exact (no ⟨(add_old f g).mp ⟨ne,a'⟩,(mem_insert.mp p).resolve_left f,
      (mem_insert.mp q).resolve_left g⟩).elim
  · intro i u
    exact iso_out h (mem_live.mpr ⟨i,u⟩)
  · have eq : univ.filter (H (triple s x y z w) x) = {y,z,w} := by
      ext i; simp [r]
    rw [eq]
    simp [d.ne,e.ne,(d.trans e).ne]
  · intro i u
    rcases (r i).mp u with rfl|rfl|rfl
    · exact a.2
    · exact b.2
    · exact c.2

theorem triple_preserves (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    records (H (triple s x y z w)) = records (H s) :=
  records_eq (triple_ext h a b c d e) (core_sym (U.sym _))
#print axioms triple_preserves
end
end Joint
