module

public import EH26.CellsCover
public import EH26.FieldEliminate

/-! Polynomial and semialgebraic families relative to specified real
coordinates. Even an infinite archive only contributes finitely many
coordinates to any one proof. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni
open scoped Classical

abbrev Basis (X : Type) := (X → R) → Prop
variable {X Y Z : Type}

inductive Alg (B : Basis X) : (X → R) → Prop
  | coord {f} (h : B f) : Alg B f
  | const (r : R) : Alg B (fun _ => r)
  | add {f g} (a : Alg B f) (b : Alg B g) : Alg B (fun x => f x + g x)
  | mul {f g} (a : Alg B f) (b : Alg B g) : Alg B (fun x => f x * g x)

inductive SA (B : Basis X) : (X → Prop) → Prop
  | fixed (p : Prop) : SA B (fun _ => p)
  | eq {f g} (a : Alg B f) (b : Alg B g) : SA B (fun x => f x = g x)
  | lt {f g} (a : Alg B f) (b : Alg B g) : SA B (fun x => f x < g x)
  | neg {p} (a : SA B p) : SA B (fun x => ¬p x)
  | both {p q} (a : SA B p) (b : SA B q) : SA B (fun x => p x ∧ q x)

inductive Join (B : Basis X) (C : Basis Y) : Basis (X × Y)
  | fst {f} (h : B f) : Join B C (fun x => f x.1)
  | snd {f} (h : C f) : Join B C (fun x => f x.2)

infixr:65 " ⊗ᵣ " => Join

def PolyMap (B : Basis X) (C : Basis Y) (u : X → Y) :=
  ∀ f, C f → Alg B (fun x => f (u x))

variable {B : Basis X} {C : Basis Y} {D : Basis Z}

theorem Alg.congr {f g} (h : Alg B f) (e : ∀ x, f x = g x) : Alg B g :=
  funext e ▸ h

theorem Alg.sub {f g} (h : Alg B f) (k : Alg B g) : Alg B (fun x => f x - g x) :=
  (h.add ((Alg.const (-1)).mul k)).congr (by intro x; grind)

theorem Alg.pull {f} (h : Alg C f) {u} (e : PolyMap B C u) :
    Alg B (fun x => f (u x)) := by
  induction h with
  | coord h => exact e _ h
  | const r => exact .const r
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem SA.pull {p} (h : SA C p) {u} (e : PolyMap B C u) :
    SA B (fun x => p (u x)) := by
  induction h with
  | fixed q => exact .fixed q
  | eq a b => exact .eq (a.pull e) (b.pull e)
  | lt a b => exact .lt (a.pull e) (b.pull e)
  | neg _ i => exact .neg i
  | both _ _ i j => exact .both i j

theorem PolyMap.fst : PolyMap (B ⊗ᵣ C) B Prod.fst := fun _ h => .coord (.fst h)
theorem PolyMap.snd : PolyMap (B ⊗ᵣ C) C Prod.snd := fun _ h => .coord (.snd h)
theorem PolyMap.id : PolyMap B B (fun x => x) := fun _ h => .coord h

theorem PolyMap.pair {u v} (h : PolyMap B C u) (k : PolyMap B D v) :
    PolyMap B (C ⊗ᵣ D) (fun x => (u x,v x)) := by
  rintro _ (p|p)
  · exact h _ p
  · exact k _ p

theorem PolyMap.comp {u v} (h : PolyMap C D u) (k : PolyMap B C v) :
    PolyMap B D (fun x => u (v x)) := fun f p => (h f p).pull k

namespace SA
theorem congr {p q} (h : SA B p) (e : ∀ x, p x ↔ q x) : SA B q :=
  (funext (fun x => propext (e x))) ▸ h

theorem imp {p q} (h : SA B p) (k : SA B q) : SA B (fun x => p x → q x) :=
  (h.both k.neg).neg.congr (by intro x; grind)

theorem either {p q} (h : SA B p) (k : SA B q) : SA B (fun x => p x ∨ q x) :=
  (h.neg.both k.neg).neg.congr (by intro x; grind)

theorem ite {p q t} (h : SA B p) (a : SA B q) (b : SA B t) :
    SA B (fun x => if p x then q x else t x) :=
  ((h.both a).either (h.neg.both b)).congr (by intro x; split <;> grind)

theorem every {I : Type} (l : List I) {p : I → X → Prop} (h : ∀ i ∈ l, SA B (p i)) :
    SA B (fun x => ∀ i ∈ l, p i x) := by
  induction l with
  | nil => simpa using (SA.fixed (B:=B) True)
  | cons i l ih =>
    exact ((h _ List.mem_cons_self).both (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).congr
      (by intro x; simp)

theorem range (n : Nat) {p : Nat → X → Prop} (h : ∀ i < n, SA B (p i)) :
    SA B (fun x => ∀ i < n, p i x) :=
  (every (List.range n) (p:=p) (fun i hi => h i (List.mem_range.mp hi))).congr
    (by intro x; simp)

end SA

/-- Arbitrary assignments of the listed coordinates can be realized.
For names we need only surjectivity onto the real quotient. -/
def Full (C : Basis Y) := ∀ r : (Y → R) → R, ∃ y, ∀ f, C f → f y = r f

inductive Pixels : Basis Data
  | atIndex (i j k : Nat) : Pixels (fun d => d i j k)

theorem pixels_full : Full Pixels := by
  intro r
  refine ⟨fun i j k => r (fun d => d i j k),?_⟩
  rintro _ ⟨i,j,k⟩
  rfl

end EH26.Cells
