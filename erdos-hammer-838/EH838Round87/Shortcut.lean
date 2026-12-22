module

public import EH26.ComputeSearch

/-!
An initial segment of precision requests can use a known rational.
Prove this in the project's machine model, including the case where the
complete search is needed. The test inspects the unary input before
evaluating the expensive program.
-/

@[expose] public section
namespace EH838.Shortcut
open EH26.ComputeMachine EH26.ComputeSearch

def numeral : Nat → Code
  | 0 => .leaf
  | n+1 => .node (numeral n) .leaf

private theorem numeral_ev (e : Val) (n : Nat) : Ev e (numeral n) (num n) := by
  induction n with
  | zero => exact .leaf
  | succ _ ih => exact .node ih .leaf

def integer : Int → Code
  | .ofNat n => .node .leaf (.node (numeral n) .leaf)
  | .negSucc n => .node (numeral 1) (.node (numeral n) .leaf)

private theorem integer_ev (e : Val) (i : Int) : Ev e (integer i) (Data.code i) := by
  cases i with
  | ofNat n => exact .node .leaf (.node (numeral_ev e n) .leaf)
  | negSucc n => exact .node (numeral_ev e 1) (.node (numeral_ev e n) .leaf)

def answer (q : Rat) : Code :=
  .node (numeral 1) (.node
    (.node .leaf (.node (integer q.num) (.node (numeral q.den) .leaf))) .leaf)

private theorem answer_ev (e : Val) (q : Rat) : Ev e (answer q) (Data.code (some q)) :=
  .node (numeral_ev e 1) (.node
    (.node .leaf (.node (integer_ev e q.num) (.node (numeral_ev e q.den) .leaf))) .leaf)

/-- Return q for k < d and otherwise run the original test at its original budget. -/
def cached (d : Nat) (q : Rat) (f : Nat → Nat → Option Rat) (k fuel : Nat) :=
  if k < d then some q else f k fuel

/-- Each successful predecessor test binds two fields. At zero remaining tests,
the original precision and budget are at offsets i+2 and i. -/
def inspect (q : Rat) (c : Code) : Nat → Nat → Code → Code
  | 0, i, _ => .app (.app c (.var (i+2))) (.var i)
  | d+1, i, arg => .cse arg (answer q) (inspect q c d (i+2) (.var 0))

def program (d : Nat) (q : Rat) (c : Code) : Code :=
  .lam (.lam (inspect q c d 0 (.var 2)))

variable {f : Nat → Nat → Option Rat} {c : Code}

private theorem inspect_ev (h : Calls c f) (q : Rat) (k fuel d n i : Nat)
    (e : Val) (arg : Code) (a : Ev e arg (num n))
    (x : look e (i+2) = num k) (y : look e i = num fuel) :
    Ev e (inspect q c d i arg) (Data.code (if n < d then some q else f k fuel)) := by
  induction d generalizing n i e arg with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    have hx : Ev e (.var (i+2)) (num k) := x ▸ Ev.var (e:=e) (i+2)
    have hy : Ev e (.var i) (num fuel) := y ▸ Ev.var (e:=e) i
    exact h e _ _ k fuel hx hy
  | succ d ih =>
    cases n with
    | zero =>
      rw [ite_eq_left (Nat.zero_lt_succ d)]
      exact .onLeaf a (answer_ev e q)
    | succ n =>
      simp only [Nat.succ_lt_succ_iff]
      exact .onNode a (ih n (i+2) (.node (num n) (.node .leaf e)) (.var 0) (.var 0) x y)

theorem calls (h : Calls c f) (d : Nat) (q : Rat) :
    Calls (program d q c) (cached d q f) := by
  intro e a b k fuel ha hb
  exact .app (.app .lam ha .lam) hb (inspect_ev h q k fuel d k 0 _ (.var 2) (.var 2) rfl rfl)

end EH838.Shortcut
