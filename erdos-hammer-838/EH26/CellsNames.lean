module

public import EH26.CellsFormat
public import EH26.RenderIso

/-! Lifting real coordinates to the game's Cauchy names, preserving
constant rational data literally. Move coordinates can be quantified
independently, though each move is stored as three Cauchy points. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar Sweep.Scalar.Field.Uni Geo.Words.Game
open Geo.Words.Game.Render
open scoped Classical

def value (x : Name) := R.ofSeq ⟨x.val,x.property⟩

theorem rat_inj {a b : Rat} (e : R.rat a = R.rat b) : a = b := by
  have h := R.lt_rat a b
  have k := R.lt_rat b a
  grind

def present (x : R) : Name :=
  if h : ∃ q, R.rat q = x then Render.const h.choose else
    ⟨(R.rep x).choose.val,(R.rep x).choose.ok⟩

theorem value_present (x : R) : value (present x) = x := by
  unfold present
  split
  · next h => exact h.choose_spec
  · exact (R.rep x).choose_spec.symm

theorem present_rat (q : Rat) : present (R.rat q) = Render.const q := by
  have h : ∃ r, R.rat r = R.rat q := ⟨q,rfl⟩
  rw [present,dif_pos h,rat_inj h.choose_spec]

def brush (T : Triangle) : Nat → Name
  | 0 => (name T.a).1
  | 1 => (name T.a).2
  | 2 => (name T.b).1
  | 3 => (name T.b).2
  | 4 => (name T.d).1
  | _ => (name T.d).2

def sketch (r : Nat → R) : Triangle :=
  tri ((present (r 0),present (r 1)),(present (r 2),present (r 3)),(present (r 4),present (r 5)))

inductive Canvas : Basis Moves
  | read (t i j : Nat) : Canvas (fun M => value (brush (M t i) j))

theorem canvas_full : Full Canvas := by
  intro r
  refine ⟨fun t i => sketch (fun j => r (fun M => value (brush (M t i) j))),?_⟩
  rintro _ ⟨t,i,j⟩
  match j with
  | 0 | 1 | 2 | 3 | 4 | _+5 => exact value_present _

def offers : Offers := fun t i =>
  let v := fun j => Term.var (t+1) i j
  ((v 0,v 1),(v 2,v 3),(v 4,v 5))

def inputs (M : Moves) (p z : XY Name) : Env Name
  | 0, i, j =>
    let u := if i = 0 then p else z
    if j = 0 then u.1 else u.2
  | t+1, i, j => brush (M t i) j

variable {X : Type} {B : Basis X}

theorem form_sa {ρ : X → Env Name}
    (h : ∀ i j k, Alg B (fun x => value (ρ x i j k)))
    (p : Form) (free : Field.Free p.compile) :
    SA B (fun x => p.eval (ρ x)) := by
  let e : X → Env R := fun x => embedding.env (numbers (ρ x))
  have term (t : Term) : Alg B (fun x => t.eval target (e x)) := by
    induction t with
    | int => exact .const _
    | var i j k => exact h i j k
    | add _ _ i j => exact i.add j
    | mul _ _ i j => exact i.mul j
  have aux (q : Sentence) (a : Field.Free q) : SA B (fun x => q.holds target (e x)) := by
    induction q with
    | truth _ => exact .fixed _
    | equal t u => exact .eq (term t) (term u)
    | less t u => exact .lt (term t) (term u)
    | neg _ ih => exact (ih a).neg
    | both _ _ ih jh => exact (ih a.1).both (jh a.2)
    | ex => exact False.elim a
  apply (aux _ free).congr
  intro x
  exact (embedding.free_iff (numbers (ρ x)) _ free).trans (transfer _ _)

end EH26.Cells
