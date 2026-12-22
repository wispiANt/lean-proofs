module

public import EH26.Profile50Access

/-! Read a complete context through the W tuple. The finite list of
base addresses needed by a formula comes from its free slots, without
a global finiteness assumption on the minimized base array. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

variable (samples : List Index) (fixed : List (Nat × Nat))

variable {zone : Option Bool}

def Readable (zone : Option Bool) (e : Index → Env P.N.F) :=
  ∀ d i k, (i,k) ∈ fixed → Stored D samples fixed zone (fun a => e a d i k)

theorem readable (r : Support) (g : Index → Index → Index)
    (x : ∀ i ∈ positions r, ∀ k, Stored D samples fixed zone (fun a => P.N.r.X (g a i) k))
    (z : ∀ i ∈ r.zs, ∀ k, Stored D samples fixed zone (fun a => P.N.r.Z (g a i) k)) :
    Readable D samples fixed zone (fun a => ctx P.N.r (image (g a) r)) := by
  intro d i k m
  match d with
  | 0 | 1 | _+6 => exact stored_zero D samples fixed
  | 2 => exact stored_base D samples fixed m
  | 3 =>
    simp only [ctx,Data.ctx,image,Data.rows,List.getElem?_map]
    cases h : r.xs[i]? with
    | none => exact stored_zero D samples fixed
    | some t => exact x t (List.mem_append_left _ (List.mem_of_getElem? h)) k
  | 4 =>
    simp only [ctx,Data.ctx,image,Data.rows,List.getElem?_map]
    cases h : r.zs[i]? with
    | none => exact stored_zero D samples fixed
    | some t => exact x t (List.mem_append_right _ (List.mem_of_getElem? h)) k
  | 5 =>
    simp only [ctx,Data.ctx,image,Data.rows,List.getElem?_map]
    cases h : r.zs[i]? with
    | none => exact stored_zero D samples fixed
    | some t => exact z t (List.mem_of_getElem? h) k

theorem readable_basis (h : Profile (.play s l) T c v) :
    Readable D samples fixed none (fun _ => ctx P.N.r D.V.s) := by
  simpa only [image_id] using readable D samples fixed (zone:=none) D.V.s (fun _ => id)
    (fun _ m => stored_basisX D samples fixed h m)
    (fun _ m => stored_basisZ D samples fixed h m)

theorem readable_cell (h : Profile (.play s l) T c v) (init : Bool) :
    Readable D samples fixed (some init) (fun a =>
      ctx P.N.r (D.blocks.support (if init then none else some a))) :=
  readable D samples fixed D.blocks.template
    (fun a => (D.blocks.rename (if init then none else some a)).toFun)
    (fun _ m => stored_block D samples fixed h init m false)
    (fun _ m => stored_block D samples fixed h init (List.mem_append_right _ m) true)

def used (p : Sentence) : List (Nat × Nat) := (Fiber.used p).map Prod.snd

def Matches {K : Type} [Lean.Grind.Field K] [LT K] (zone : Option Bool)
    (j : Map P.N.F K) (a : Index) (w : Env K) : Prop :=
  ∀ k : Nat, allowed zone (packet D samples fixed)[k]? →
    w 0 0 k = j.map (word D (packet D samples fixed) a 0 k)

/-- The target environment may be arbitrary outside the permitted W
slots. In particular the B₀ slots cannot affect Bᵢ or basis tests. -/
theorem recode {e : Index → Env P.N.F} (h : Readable D samples fixed zone e)
    (p : Sentence) (m : used p ⊆ fixed) (n : Nat) :
    ∃ q : Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K] (j : Map P.N.F K)
      (a : Index) (w : Env K), Matches D samples fixed zone j a w → ∀ ys : List K, ys.length = n →
      (test q w ys ↔ test p (j.env (e a)) ys) := by
  let g : Env Term := fun d i k =>
    if u : (i,k) ∈ fixed then .var 0 0 (h d i k u).choose else .int 0
  refine ⟨Subst.apply (raise g n) p,?_⟩
  intro K _ _ j a w hw ys len
  let z : Env K := fun d i k => (g d i k).eval (ops K) w
  have real : Subst.Realizes g w z := fun _ _ _ => rfl
  rw [← len]
  refine (Subst.holds (raised real ys) p).trans (Fiber.formulas p ?_)
  intro d i k u
  have mem : (i,k) ∈ fixed := m (List.mem_map.mpr ⟨_,u,rfl⟩)
  clear u len
  induction ys generalizing d with
  | nil =>
    change (g d i k).eval (ops K) w = j.map (e a d i k)
    simp only [g,dif_pos mem]
    exact (hw _ (h d i k mem).choose_spec.1).trans
      (congrArg j.map ((h d i k mem).choose_spec.2 a))
  | cons y ys ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d

end EH26.Frame.Profile50
