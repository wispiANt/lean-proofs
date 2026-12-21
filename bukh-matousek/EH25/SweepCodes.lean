module

public import EH25.SweepBatch

@[expose] public section

/-! Explicit finite palettes for refinement labels and two order tables.
A and D index possible decision names and copies respectively. -/
namespace EH25.SweepCodes
open SweepOrder
variable {A D U V : Type}

def product (l : List U) (m : List V) : List (U × V) :=
  l.flatMap (fun a => m.map (Prod.mk a))

theorem prod_mem {l : List U} {m : List V} {a : U} {b : V} (ha : a ∈ l) (hb : b ∈ m) :
    (a,b) ∈ product l m :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def boolMaps [DecidableEq U] : List U → List (U → Bool)
  | [] => [fun _ => false]
  | a::as => [false,true].flatMap (fun b =>
      (boolMaps as).map (fun f x => if x = a then b else f x))

theorem maps_cover [DecidableEq U] (l : List U) (f : U → Bool) :
    ∃ g ∈ boolMaps l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [boolMaps]⟩
  | cons a as ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_, List.mem_flatMap.mpr ⟨f a,?_,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    · cases f a <;> simp
    intro x hx
    split
    next h => rw [h]
    next h => exact e x ((List.mem_cons.mp hx).resolve_left h)

theorem maps_full [DecidableEq U] (l : List U) (full : ∀ x, x ∈ l) (f : U → Bool) :
    f ∈ boolMaps l := by
  obtain ⟨g,hg,e⟩ := maps_cover l f
  rwa [← funext (fun x => e x (full x))]

abbrev Code (A D : Type) := ((A × A) → Bool) × ((D × D) → Bool)
abbrev Unary (A D U : Type) := U × Code A D
abbrev Edge (A D : Type) := Code A D × Code A D
abbrev Table (A D U : Type) := Unary A D U × Edge A D

def codes [DecidableEq A] [DecidableEq D] (as : List A) (ds : List D) : List (Code A D) :=
  product (boolMaps (product as as)) (boolMaps (product ds ds))

theorem codes_full [DecidableEq A] [DecidableEq D] {as : List A} {ds : List D}
    (ha : ∀ a, a ∈ as) (hd : ∀ d, d ∈ ds) (c : Code A D) : c ∈ codes as ds :=
  prod_mem (maps_full _ (fun x => prod_mem (ha x.1) (ha x.2)) c.1)
    (maps_full _ (fun x => prod_mem (hd x.1) (hd x.2)) c.2)

def tables [DecidableEq A] [DecidableEq D] (as : List A) (ds : List D) (us : List U) :
    List (Table A D U) :=
  let cs := codes as ds
  product (product us cs) (product cs cs)

def code (t : Table A D U) : Ordering → Code A D
  | .eq => t.1.2
  | .lt => t.2.1
  | .gt => t.2.2

def chrono (t : Table A D U) : Pattern A := fun o a b => (code t o).1 (a,b)
def slope (t : Table A D U) : Pattern D := fun o a b => (code t o).2 (a,b)
def noEdges (D : Type) : Pattern D := fun _ _ _ => false

def test [DecidableEq A] [DecidableEq D] (as : List A) (ds : List D)
    (req : U → Pattern A) (t : Table A D U) :=
  check as (chrono t) (req t.1.1) && check ds (slope t) (noEdges D)

theorem test_iff [DecidableEq A] [DecidableEq D] {as : List A} {ds : List D}
    (ha : ∀ a, a ∈ as) (hd : ∀ d, d ∈ ds) (req : U → Pattern A) (t : Table A D U) :
    test as ds req t = true ↔
    (∀ n, Valid (chrono t) (req t.1.1) n) ∧ (∀ n, Valid (slope t) (noEdges D) n) := by
  rw [test,Bool.and_eq_true,check_all _ ha,check_all _ hd]

/-- An arbitrary collection of repetitions before thinning. Both relations
are total functions, tested only on the repetitions present. -/
structure Raw (A D U : Type) where
  label : Nat → U
  chron : Event A → Event A → Bool
  sl : Event D → Event D → Bool

def Raw.pair (r : Raw A D U) (i j : Nat) : Code A D :=
  (fun p => r.chron (i,p.1) (j,p.2),fun p => r.sl (i,p.1) (j,p.2))

def Raw.single (r : Raw A D U) (i : Nat) : Unary A D U :=
  (r.label i, r.pair i i)

def Raw.cross (r : Raw A D U) (i j : Nat) : Edge A D :=
  (r.pair i j,r.pair j i)

def expand (t : Table A D U) : Raw A D U where
  label := fun _ => t.1.1
  chron := fun x y => chrono t (compare x.1 y.1) x.2 y.2
  sl := fun x y => slope t (compare x.1 y.1) x.2 y.2

end EH25.SweepCodes
