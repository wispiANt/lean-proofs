module

public import EH26.MarkerBranches

/-! Backward construction of registers. Reading the entrance
prefix and the register number determines the actual piece. Only the
ordinary trajectory is used, so neither a sampled band nor any
auxiliary choices enter the definition. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker

variable {D P Ω : Type} {S : System D}

/-- The partitions may depend on the ordinary prefix. Index and piece
are total extensions. Only pieces selected by index are used. -/
structure Register (P Ω : Type) (S : System D) where
  prior : Nat → Ω → P
  start : P
  empty : ∀ w, prior 0 w = start
  terminal : Ω → D
  piece : Nat → P → Nat → D
  index : Nat → P → D → Nat
  cover : ∀ s p y, S.member s (piece s p (index s p y)) y

def Varies (S : System D) (s : Nat) (d : D) (f : D → Prop) :=
  ∃ u, S.member s d u ∧ ∃ v, S.member s d v ∧ ¬(f u ↔ f v)

namespace Register

variable (R : Register P Ω S)

def walk : Nat → Nat → Ω → D
  | 0, _, w => R.terminal w
  | f+1, s, w =>
    R.piece s (R.prior s w) (R.index s (R.prior s w) (walk f (s+1) w))

def datum (n s : Nat) (w : Ω) := R.walk (n-s) s w

def theta (n s : Nat) (w : Ω) :=
  R.index s (R.prior s w) (R.datum n (s+1) w)

theorem last (n : Nat) (w : Ω) : R.datum n n w = R.terminal w := by
  rw [datum,Nat.sub_self,walk]

theorem read {n s : Nat} (hs : s < n) (w : Ω) :
    R.datum n s w = R.piece s (R.prior s w) (R.theta n s w) := by
  rw [datum,show n - s = n - (s+1) + 1 by omega,walk]
  rfl

theorem next {n s : Nat} (hs : s < n) (w : Ω) :
    S.member s (R.datum n s w) (R.datum n (s+1) w) := by
  rw [R.read hs]
  exact R.cover s _ _

theorem first {n i : Nat} {w : Ω} (hn : 0 < n) (h : R.theta n 0 w = i) :
    R.datum n 0 w = R.piece 0 R.start i := by
  rw [R.read hn,R.empty,h]

variable {k : Nat} {H : Schedule k}

def data (H : Schedule k) (rep : Nat → Ω) (s x : Nat) := R.datum H.slots s (rep x)

/-- The old trajectory prefix and the new revealed register are
shared at each surviving entrance block. -/
def Revealed (B : Blocks H) (rep : Nat → Ω) :=
  ∀ s < H.slots, ∀ x ≤ B.last, ∀ y ≤ B.last, B.block s x = B.block s y →
    R.prior s (rep x) = R.prior s (rep y) ∧
    R.theta H.slots s (rep x) = R.theta H.slots s (rep y)

variable {R} {B : Blocks H} {rep : Nat → Ω} {s x y : Nat}

theorem Revealed.shared (h : R.Revealed B rep) (hs : s ≤ H.slots) (hx : B.copy.leaves x)
    (hy : B.copy.addr H.clock s x y) : R.data H rep s y = R.data H rep s x := by
  obtain ⟨bound,e⟩ := (Blocks.addr (B:=B) hx hs).mp hy
  rcases Nat.eq_or_lt_of_le hs with rfl|lt
  · rw [B.final _ bound _ hx e]
  · obtain ⟨p,q⟩ := h _ lt _ bound _ hx e
    rw [data,data,R.read lt,R.read lt,p,q]

/-- In a passive entrance, the local test uses earlier offers and
discrete labels. Its actual predicate index may be one of many
eligible readings of the same earlier records. -/
def bad (R : Register P Ω S) (s n : Nat) (w : Ω) (menu : List (D → Prop)) :=
  ∃ f ∈ menu, Varies S s (R.datum n s w) f

theorem stable {A : Drawing} {menu : Nat → Nat → List (D → Prop)}
    (eligible : ∀ s < H.slots, ∀ x ≤ B.last,
      ¬B.copy.Active H.clock s (B.copy.addr H.clock s x) →
        (A.path (R.data H rep)).test H.clock B.copy S s x ∈ menu s x)
    (safe : ∀ s < H.slots, ∀ x ≤ B.last, ¬R.bad s H.slots (rep x) (menu s x)) :
    (A.path (R.data H rep)).Stable H.clock B.copy S := by
  intro s hs x hx p e he u hu
  exact Classical.byContradiction fun z =>
    safe _ hs _ hx ⟨_,eligible _ hs _ hx p,e,he,u,hu,z⟩

end Register
end EH26.Geo.Words.Game.Marker
