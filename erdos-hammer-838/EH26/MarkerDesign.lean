module

public import EH26.MarkerCut

/-! Encode each sampled cover as a register. Overlap is harmless:
a deterministic choice of one incident piece defines the index.
The selected code still denotes its full piece, so the universal
successor clause always quantifies over that whole piece. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker

variable {A D P Ω : Type} {S : System D}

namespace Cover
variable {U : D → D → Prop} {G : D → Prop} {m : Nat} (C : Cover U G m)

def code (base : D) (i : Nat) := C.book.getD i base

theorem lookup (base y : D) :
    ∃ i < m, U (C.code base i) y ∧ G (C.code base i) := by
  obtain ⟨z,hz,u⟩ := C.covers y
  have g := C.rare _ hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  refine ⟨i,Nat.lt_of_lt_of_le hi C.length,?_⟩
  rw [code,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact ⟨u,g⟩

end Cover

/-- A description hypothesis for one prefix and slot, together with
the auxiliary law on its marker tests. -/
structure Design (A : Type) (S : System D) (s : Nat) where
  law : Dist A
  test : A → D → Prop
  rules : List (List A → D)
  n : Nat
  d : Nat
  error : Rat
  nonnegative : 0 ≤ error
  small : error ≤ 1
  room : (rules.length:Rat)*decay error n d < 1
  desc : Described law (fun a y => Varies S s y (test a)) (S.member s) n d rules

namespace Design
variable {s : Nat} (J : Design A S s)

def size := J.rules.length*(J.n+1)^J.d
noncomputable def mass (y : D) := J.law.rate (fun a z => Varies S s z (J.test a)) y

noncomputable def book : Cover (S.member s) (fun y => J.mass y ≤ J.error) J.size :=
  Classical.choice (cut J.desc J.nonnegative J.small J.room)

variable (F : ∀ s : Nat, P → Design A S s)

noncomputable def register (base : D) (prior : Nat → Ω → P) (start : P)
    (e : ∀ w, prior 0 w = start) (endData : Ω → D) : Register P Ω S where
  prior := prior
  start := start
  empty := e
  terminal := endData
  piece s p := (F s p).book.code base
  index s p y := ((F s p).book.lookup base y).choose
  cover s p y := ((F s p).book.lookup base y).choose_spec.2.1

structure Thin (R : Register P Ω S) : Prop where
  bounded : ∀ n s, s < n → ∀ w, R.theta n s w < (F s (R.prior s w)).size
  rare : ∀ n s, s < n → ∀ w,
    (F s (R.prior s w)).mass (R.datum n s w) ≤ (F s (R.prior s w)).error

theorem thin (base : D) (prior : Nat → Ω → P) (start : P)
    (e : ∀ w, prior 0 w = start) (endData : Ω → D) :
    Thin F (register F base prior start e endData) := by
  let R := register F base prior start e endData
  constructor
  · intro n s _ w
    exact ((F s (prior s w)).book.lookup base (R.datum n (s+1) w)).choose_spec.1
  · intro n s hs w
    rw [Register.read _ hs]
    exact ((F s (prior s w)).book.lookup base (R.datum n (s+1) w)).choose_spec.2.2

end Design
end EH26.Geo.Words.Game.Marker
