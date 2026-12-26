module
public import Original
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s t s' : Board n} {i j x y z w y' z' w' : Fin n}

theorem triple_away {L : Finset (Fin n)} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (hw : w ∈ L) :
    SameAway (U.net s) (U.net (triple s x y z w)) L := by
  intro i j no
  refine (add_away hx hy hz _ _ no).trans ?_
  refine ⟨fun e => ⟨e.1,mem_insert_of_mem e.2⟩,fun e => ?_⟩
  rcases mem_insert.mp e.2 with he|m
  · rcases (URect.key_eq _ _ _ _).mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  exact ⟨e.1,m⟩

theorem triple_old (a : i ≠ x) (b : j ≠ x) :
    U.net (triple s x y z w) i j ↔ U.net s i j := by
  refine Iff.trans ?_ (add_old (y:=y) (z:=z) a b)
  refine ⟨fun e => ?_,fun e => ⟨e.1,mem_insert_of_mem e.2⟩⟩
  rcases mem_insert.mp e.2 with he|m
  · rcases (URect.key_eq _ _ _ _).mp he with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp_all
  exact ⟨e.1,m⟩

theorem triple_net_row (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (_e : z < w) (i : Fin n) :
    U.net (triple s x y z w) x i ↔ i = y ∨ i = z ∨ i = w := by
  constructor
  · intro e
    rcases mem_insert.mp e.2 with k|k
    · rcases (URect.key_eq _ _ _ _).mp k with ⟨_,rfl⟩|⟨_,k⟩
      · simp
      exact (e.1 k.symm).elim
    rcases (add_row h a.1 b.1 i).mp ⟨e.1,k⟩ with rfl|rfl <;> simp
  exact fun e => terminal_sub (run _).1 _ _ ((triple_row h a.1 b.1 d c.1 i).mpr e)

def rev3 (t : Board n) : Finset (Fin n) :=
  univ.filter fun x => ∃ s y z w, x ∈ isoV (U.net s) ∧ Hi s y ∧ Hi s z ∧ Hi s w ∧
    y < z ∧ z < w ∧ triple s x y z w = t

theorem triple_rev (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    x ∈ rev3 (triple s x y z w) :=
  mem_filter.mpr ⟨mem_univ _,s,y,z,w,h,a,b,c,d,e,rfl⟩

theorem triple_exists (h : x ∈ rev3 t) :
    ∃ s y z w, x ∈ isoV (U.net s) ∧ Hi s y ∧ Hi s z ∧ Hi s w ∧ y < z ∧ z < w ∧
      triple s x y z w = t := (mem_filter.mp h).2

theorem triple_inj (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w)
    (h' : x ∈ isoV (U.net s')) (a' : Hi s' y') (b' : Hi s' z') (c' : Hi s' w')
    (d' : y' < z') (e' : z' < w')
    (eq : triple s x y z w = triple s' x y' z' w') :
    s = s' ∧ y = y' ∧ z = z' ∧ w = w' := by
  have iff (i : Fin n) : (i = y ∨ i = z ∨ i = w) ↔ (i = y' ∨ i = z' ∨ i = w') := by
    rw [← triple_row h a.1 b.1 d c.1,← triple_row h' a'.1 b'.1 d' c'.1,eq]
  have ww : w = w' := by
    have l := (iff w).mp (.inr (.inr rfl))
    have r := (iff w').mpr (.inr (.inr rfl))
    omega
  subst w'
  have no {S : Board n} {u v : Fin n} (f : x ∈ isoV (U.net S)) (m : w ∈ W S)
      (g : u < v) (k : v < w) : U.key x w ∉ add S x u v := by
    simp [add, (add_diff (x:=x) (g.trans k)).symm, (add_diff (x:=x) k).symm, add_free f m]
  have small := congrArg (fun t : Board n => t.erase (U.key x w)) eq
  dsimp only [triple] at small
  rw [erase_insert (no h c.1 d e),erase_insert (no h' c'.1 d' e')] at small
  obtain ⟨rfl,rfl,rfl⟩ := add_inj h a.1 b.1 d h' a'.1 b'.1 d' small
  exact ⟨rfl,rfl,rfl,rfl⟩
end
end Joint
