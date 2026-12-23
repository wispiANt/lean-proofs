module
public import FourHoles.Sharp.Rup
@[expose] public section
namespace Corner

/-- Immutable database. Each node consumes the low bit of the index.
    Each page begins with 32 offsets measured in bits, followed by clauses.
    A clause consists of the length and literals, all 16-bit words. -/
inductive Store where
  | leaf : Nat → Store
  | fork : Store → Store → Store

def Store.get : Store → Nat → Nat
  | .leaf n, i => n >>> ((n >>> ((i % 32) * 16)) % 65536)
  | .fork a b, i =>
    if i % 2 = 0 then a.get (i >>> 1) else b.get (i >>> 1)

def literals : Nat → Nat → Clause
  | 0, _ => []
  | n+1, x => x % 65536 :: literals n (x >>> 16)

def Store.row (s : Store) (i : Nat) : Clause :=
  let x := s.get i
  literals (x % 65536) (x >>> 16)

/-- A step may cite only the already proved prefix. An invalid index
    resolves to a tautology, even if the database has a clause there. -/
def prev (s : Store) (i j : Nat) : Clause :=
  if j < i then s.row j else [0,1]

def Prefix (v : Nat → Bool) (s : Store) (i : Nat) :=
  ∀ j, j < i → Sat v (s.row j)

theorem prevSat {v s i} (h : Prefix v s i) (j : Nat) : Sat v (prev s i j) := by
  unfold prev
  split
  · exact h _ ‹_›
  · cases e : v 0
    · exact ⟨1,by simp,by simp [Holds,e]⟩
    · exact ⟨0,by simp,by simp [Holds,e]⟩

/-- Each pair has an 18-bit reference followed by a 16-bit pivot literal. -/
def units (s : Store) (i : Nat) : Nat → Nat → List (Clause × Nat)
  | 0, _ => []
  | n+1, x => (prev s i (x % 262144), (x >>> 18) % 65536) :: units s i n (x >>> 34)

theorem unitsSat {v s i} (h : Prefix v s i) (n x : Nat) :
    ∀ p ∈ units s i n x, Sat v p.1 := by
  induction n generalizing x with
  | zero => simp [units]
  | succ n ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact prevSat h _
    · exact ih _ _ hp

def unpack (s : Store) (i w : Nat) : Step :=
  ⟨s.row i, units s i ((w >>> 18) % 65536) (w >>> 34), prev s i (w % 262144)⟩

def verify (s : Store) : Nat → List Nat → Bool
  | _, [] => true
  | i, w::ws => (unpack s i w).valid && verify s (i+1) ws

theorem block {s : Store} {i j : Nat} (ws : List Nat)
    (ok : verify s i ws = true) (size : i + ws.length = j)
    {v : Nat → Bool} (h : Prefix v s i) : Prefix v s j := by
  induction ws generalizing i with
  | nil => simp at size; subst j; exact h
  | cons w ws ih =>
    simp only [verify,Bool.and_eq_true] at ok
    apply ih ok.2 (by simp at size; omega)
    intro k hk
    by_cases he : k = i
    · subst k
      exact derived ok.1 ⟨unitsSat h _ _, prevSat h _⟩
    · exact h k (by omega)

theorem close {v s i} (h : Prefix v s (i+1)) (e : s.row i = []) : False := by
  have t := h i (Nat.lt_succ_self _)
  simp [e,Sat] at t

end Corner
