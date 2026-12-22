module

/-! A model of computation in core Lean.

`Code` is the syntax of a small untyped functional language with binary
trees as data. `Ev e c w` says that program `c` evaluates to `w` in the
environment `e`. Everything is a finite first-order object, there is no
oracle and no rule that refers to a Lean function. A function is
`Computable` when one fixed program evaluates to the right answer on every
input. This is the untyped call-by-value lambda calculus with trees and
recursive functions, in the style of a closure machine. -/

@[expose] public section
namespace EH26.ComputeMachine

/-- Programs. In `lam b` index 0 is the argument and index 1 is the
function itself, so `lam` is a recursive function. In `cse s l n` the two
components of a node are bound at indices 0 and 1 in `n`. -/
inductive Code where
  | var (i : Nat)
  | lam (b : Code)
  | app (f a : Code)
  | leaf
  | node (a b : Code)
  | cse (s l n : Code)
deriving Repr, DecidableEq

/-- Results. An environment is a tree used as a list. -/
inductive Val where
  | leaf
  | node (a b : Val)
  | clo (env : Val) (b : Code)
deriving Repr, DecidableEq

/-- The entry at position `i` of an environment, `leaf` outside it. -/
def look : Val → Nat → Val
  | .node a _, 0 => a
  | .node _ e, i+1 => look e i
  | _, _ => .leaf

inductive Ev : Val → Code → Val → Prop where
  | var {e : Val} (i : Nat) : Ev e (.var i) (look e i)
  | lam {e : Val} {b : Code} : Ev e (.lam b) (.clo e b)
  | app {e d v w : Val} {f a b : Code} : Ev e f (.clo d b) → Ev e a v →
      Ev (.node v (.node (.clo d b) d)) b w → Ev e (.app f a) w
  | leaf {e : Val} : Ev e .leaf .leaf
  | node {e v w : Val} {a b : Code} : Ev e a v → Ev e b w → Ev e (.node a b) (.node v w)
  | onLeaf {e w : Val} {s l n : Code} : Ev e s .leaf → Ev e l w → Ev e (.cse s l n) w
  | onNode {e x y w : Val} {s l n : Code} : Ev e s (.node x y) →
      Ev (.node x (.node y e)) n w → Ev e (.cse s l n) w

/-- A program has at most one result. -/
theorem Ev.unique {e : Val} {c : Code} {v w : Val} (h : Ev e c v) (k : Ev e c w) : v = w := by
  induction h generalizing w with
  | var => cases k; rfl
  | lam => cases k; rfl
  | app _ _ _ hf ha hb =>
    cases k with
    | app kf ka kb =>
      cases hf kf; cases ha ka; exact hb kb
  | leaf => cases k; rfl
  | node _ _ ha hb =>
    cases k with
    | node ka kb => rw [ha ka,hb kb]
  | onLeaf _ _ hs hl =>
    cases k with
    | onLeaf _ kl => exact hl kl
    | onNode ks _ => cases hs ks
  | onNode _ _ hs hn =>
    cases k with
    | onLeaf ks _ => cases hs ks
    | onNode ks kn => cases hs ks; exact hn kn

/-! ## Mechanical evaluation

`exec` runs a program for a bounded number of nested steps. It is a
structurally recursive function on finite syntax, so `Ev` asks for nothing
beyond ordinary step by step evaluation. -/

def exec : Nat → Val → Code → Option Val
  | 0, _, _ => none
  | n+1, e, c => match c with
    | .var i => some (look e i)
    | .lam b => some (.clo e b)
    | .app f a => match exec n e f, exec n e a with
      | some (.clo d b), some v => exec n (.node v (.node (.clo d b) d)) b
      | _, _ => none
    | .leaf => some .leaf
    | .node a b => match exec n e a, exec n e b with
      | some v, some w => some (.node v w)
      | _, _ => none
    | .cse s l r => match exec n e s with
      | some .leaf => exec n e l
      | some (.node x y) => exec n (.node x (.node y e)) r
      | _ => none

theorem exec_sound {n : Nat} {e : Val} {c : Code} {w : Val} (h : exec n e c = some w) :
    Ev e c w := by
  induction n generalizing e c w with
  | zero => cases h
  | succ n ih =>
    cases c <;> simp only [exec] at h
    · cases h; exact .var _
    · cases h; exact .lam
    · split at h
      · rename_i kf ka
        exact .app (ih kf) (ih ka) (ih h)
      · cases h
    · cases h; exact .leaf
    · split at h
      · rename_i ka kb
        cases h
        exact .node (ih ka) (ih kb)
      · cases h
    · split at h
      · rename_i ks
        exact .onLeaf (ih ks) (ih h)
      · rename_i ks
        exact .onNode (ih ks) (ih h)
      · cases h

theorem exec_step {n : Nat} {e : Val} {c : Code} {w : Val} (h : exec n e c = some w) :
    exec (n+1) e c = some w := by
  induction n generalizing e c w with
  | zero => cases h
  | succ n ih =>
    cases c <;> rw [exec] at h ⊢
    · exact h
    · exact h
    · split at h
      · rename_i kf ka
        rw [ih kf,ih ka]
        exact ih h
      · cases h
    · exact h
    · split at h
      · rename_i ka kb
        rw [ih ka,ih kb]
        exact h
      · cases h
    · split at h
      · rename_i ks
        rw [ih ks]
        exact ih h
      · rename_i ks
        rw [ih ks]
        exact ih h
      · cases h

theorem exec_mono {n m : Nat} (le : n ≤ m) {e : Val} {c : Code} {w : Val}
    (h : exec n e c = some w) : exec m e c = some w := by
  induction le with
  | refl => exact h
  | step _ ih => exact exec_step ih

theorem Ev.exec {e : Val} {c : Code} {w : Val} (h : Ev e c w) : ∃ n, exec n e c = some w := by
  induction h with
  | var i => exact ⟨1,rfl⟩
  | lam => exact ⟨1,rfl⟩
  | app _ _ _ hf ha hb =>
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨max i (max j k)+1,?_⟩
    simp only [ComputeMachine.exec,exec_mono (Nat.le_max_left i (max j k)) hi,
      exec_mono (show j ≤ max i (max j k) by omega) hj]
    exact exec_mono (by omega) hk
  | leaf => exact ⟨1,rfl⟩
  | node _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j+1,?_⟩
    simp only [ComputeMachine.exec,exec_mono (Nat.le_max_left i j) hi,exec_mono (Nat.le_max_right i j) hj]
  | onLeaf _ _ hs hl =>
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := hl
    refine ⟨max i j+1,?_⟩
    simp only [ComputeMachine.exec,exec_mono (Nat.le_max_left i j) hi]
    exact exec_mono (Nat.le_max_right i j) hj
  | onNode _ _ hs hn =>
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := hn
    refine ⟨max i j+1,?_⟩
    simp only [ComputeMachine.exec,exec_mono (Nat.le_max_left i j) hi]
    exact exec_mono (Nat.le_max_right i j) hj

/-! ## Data and computable functions -/

/-- A finite data type written as trees. Different elements have different
trees, so no information is lost in the notation. -/
class Data (α : Type) where
  code : α → Val
  inj : ∀ {x y}, code x = code y → x = y

/-- Naturals in unary: `n` nested nodes. -/
def num : Nat → Val
  | 0 => .leaf
  | n+1 => .node (num n) .leaf

theorem num_inj {n m : Nat} (h : num n = num m) : n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [num]
  | succ n ih => cases m with
    | zero => simp [num] at h
    | succ m => simp only [num,Val.node.injEq,and_true] at h; rw [ih h]

/-- The tree of constructor `i` applied to listed fields. -/
def tup : List Val → Val
  | [] => .leaf
  | v::vs => .node v (tup vs)
def con (i : Nat) (vs : List Val) : Val := .node (num i) (tup vs)

theorem con_inj {i j : Nat} {vs ws : List Val} (h : con i vs = con j ws) :
    i = j ∧ tup vs = tup ws := by
  simp only [con,Val.node.injEq] at h
  exact ⟨num_inj h.1,h.2⟩

instance : Data Nat := ⟨num,num_inj⟩

instance : Data Int where
  code
    | .ofNat n => con 0 [num n]
    | .negSucc n => con 1 [num n]
  inj {x y} h := by
    cases x <;> cases y <;> have := con_inj h <;> simp only [tup,Val.node.injEq,and_true] at this
    · rw [num_inj this.2]
    · exact absurd this.1 (by decide)
    · exact absurd this.1 (by decide)
    · rw [num_inj this.2]
instance {α β : Type} [Data α] [Data β] : Data (α × β) where
  code x := con 0 [Data.code x.1,Data.code x.2]
  inj {x y} h := by
    have := (con_inj h).2
    simp only [tup,Val.node.injEq,and_true] at this
    exact Prod.ext (Data.inj this.1) (Data.inj this.2)
/-- A rational is its reduced numerator and denominator. -/
instance : Data Rat where
  code q := Data.code (q.num,q.den)
  inj h := by
    have := Prod.mk.inj (Data.inj h)
    exact Rat.ext this.1 this.2
instance {α : Type} [Data α] : Data (Option α) where
  code
    | none => con 0 []
    | some x => con 1 [Data.code x]
  inj {x y} h := by
    cases x <;> cases y <;> have := con_inj h <;> simp only [tup,Val.node.injEq,and_true] at this
    · rfl
    · exact absurd this.1 (by decide)
    · exact absurd this.1 (by decide)
    · rw [Data.inj this.2]

variable {α β γ : Type} [Data α] [Data β] [Data γ]

/-- Program `p` with one input. -/
def Eval (p : Code) (x : α) (w : Val) : Prop := Ev (.node (Data.code x) .leaf) p w

def Halts (p : Code) (x : α) : Prop := ∃ w, Eval p x w

/-- One program computes `f` on every input. -/
def Computable (f : α → β) : Prop := ∃ p : Code, ∀ x, Eval p x (Data.code (f x))

end EH26.ComputeMachine
