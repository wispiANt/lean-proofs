module

public import EH26.ProductAlternate

/-! The local predicates of Geometry. Times are ordered decision
nodes. A slot may contain several mutually exclusive such nodes. All
triangle offers in that slot are made before consulting the reply.
We check the local sign and separation clauses at the end, on the
archive of offers, so that each test occurs in just one definition. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt RealPlane

structure Calendar where
  stop : Nat
  level : Nat → Nat
  slots : Nat
  slot : Nat → Nat
  order : ∀ s t, s ≤ t → t < stop → level t ≤ level s
  mono : ∀ s t, s ≤ t → t < stop → slot s ≤ slot t
  bound : ∀ t < stop, slot t < slots

/-- Codes for pieces and their elements. The level is an explicit
argument of membership so codes at different levels may share a type.
Only reached codes need be used. Groups are indexed in increasing
slope order as in Game.Win. -/
structure System (D : Type) where
  groups : Nat
  member : Nat → D → D → Prop
  total : ∀ s d, ∃ e, member s d e
  point : D → Pt
  band : D → Nat → Interval
  apart : ∀ d i j, i < j → j < groups →
    Pos (fun n => ((band d j).atN n).lo - ((band d i).atN n).hi)

structure Copy where
  code : Code
  tree : Tree
  group : Nat

abbrev Leaves := Nat → Prop
abbrev ReplySlot := Nat → Nat

def blank : Moves := emptyArchive 0

variable {D : Type} (C : Calendar) (S : System D) (a : Copy)

def Copy.Valid (k : Nat) :=
  a.group < S.groups ∧ Refinement k C.stop C.level a.code a.tree

def Copy.leaves : Leaves := fun x => x ≤ a.code.last

def Copy.read (s x : Nat) : ReplySlot :=
  fun t => if C.slot t = s then a.tree t x else 0

def Copy.child (s : Nat) (L : Leaves) (b : ReplySlot) : Leaves :=
  fun x => L x ∧ a.read C s x = b

def Copy.Active (s : Nat) (L : Leaves) :=
  ∃ x, L x ∧ ∃ t, C.slot t = s ∧ 0 < a.tree t x

def Copy.Uses (s : Nat) := a.Active C s a.leaves

def Compatible (a b : Copy) :=
  a.group ≠ b.group ∧ ∀ s, a.Uses C s → ¬b.Uses C s

def patch (s : Nat) (M z : Moves) : Moves :=
  fun t => if C.slot t = s then z t else M t

/-- Q f s L M d starts at slot s with f slots left, possible leaves
L, earlier offers M and common datum d. At a split, for each reachable
answer vector one successor suffices for its entire child class.
At a passive address all successors must work. -/
def Q : Nat → Nat → Leaves → Moves → D → Prop
  | 0, _, L, M, d => ∀ x, L x →
      LegalPlay a.code a.tree x M (S.point d) (S.band d a.group)
  | f+1, s, L, M, d =>
    (a.Active C s L → ∃ z : Moves, ∀ x, L x → ∃ e, S.member s d e ∧
      Q f (s+1) (a.child C s L (a.read C s x)) (patch C s M z) e) ∧
    (¬a.Active C s L → ∀ e, S.member s d e → Q f (s+1) L M e)

def Copy.Ready (d : D) := Q C S a C.slots 0 a.leaves blank d

variable {C S a}

theorem passive_child {s : Nat} {L : Leaves} {x : Nat}
    (h : ¬a.Active C s L) (hx : L x) :
    a.child C s L (a.read C s x) = L := by
  funext y
  apply propext
  refine ⟨And.left,fun hy => ⟨hy,?_⟩⟩
  funext t
  unfold Copy.read
  split
  · next e =>
    have u : ¬0 < a.tree t x := fun p => h ⟨x,hx,t,e,p⟩
    have v : ¬0 < a.tree t y := fun p => h ⟨y,hy,t,e,p⟩
    omega
  · rfl

theorem patch_self (C : Calendar) (s : Nat) (M : Moves) : patch C s M M = M := by
  funext t
  simp [patch]

theorem active_step {f s : Nat} {L : Leaves} {M : Moves} {d : D}
    (q : Q C S a (f+1) s L M d) (p : a.Active C s L) :
    ∃ z : Moves, ∀ x, L x → ∃ e, S.member s d e ∧
      Q C S a f (s+1) (a.child C s L (a.read C s x)) (patch C s M z) e :=
  (show _ ∧ _ from q).1 p

theorem passive_step {f s : Nat} {L : Leaves} {M : Moves} {d e : D} {x : Nat}
    (q : Q C S a (f+1) s L M d) (p : ¬a.Active C s L) (hx : L x) (m : S.member s d e) :
    Q C S a f (s+1) (a.child C s L (a.read C s x)) (patch C s M M) e := by
  rw [passive_child p hx,patch_self]
  exact (show _ ∧ _ from q).2 p e m

end EH26.Geo.Words.Game.Marker
