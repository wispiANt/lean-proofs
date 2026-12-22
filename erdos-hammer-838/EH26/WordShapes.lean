module

public import EH26.FrameFiber
public import EH26.WordTargets

/-! Compile each bounded local sentence once. Retain the symbolic
coefficient lists of tests on every branch, before choosing a word. -/

@[expose] public section
namespace EH26.Frame.Word46
open Std EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field
open EH26.Sweep.Scalar.Field.Uni Gap45
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def coeffs (a : Term) := (Poly.collect (0,0) a).map Tree.lower

def tests : Tree Bool → List (List Term)
  | .leaf _ => []
  | .ask a f => coeffs a ::
      (tests (f .neg) ++ tests (f .zero) ++ tests (f .pos))

def shapes (cs : List C) (k : Nat) (ps : List Sentence) : List (Gap45.Shape C) :=
  (words cs k).flatMap fun colors =>
    ps.flatMap fun p => (tests (compile p)).map (Gap45.Shape.mk colors)

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem coeffs_ok (e : Env F) (a : Term) (x : F) :
    poly e (coeffs a) x = a.eval (ops F) (Data.withOne x e) := by
  have pad : Tree.pad (ops F) e = Cells.Fiber.push 0 e := by
    funext l i j
    cases l with
    | succ => rfl
    | zero =>
      simp only [Tree.pad,Cells.Fiber.push,extend]
      split
      · split
        · exact Subst.zero
        · rfl
      · rfl
  have eq : (coeffs a).map (Term.eval (ops F) e) =
      Poly.spec (ops F) (Tree.pad (ops F) e) (Poly.collect (0,0) a) := by
    rw [coeffs,List.map_map]
    exact List.map_congr_left fun t _ => Tree.lower_eval (ringOps F).toGround e t
  rw [poly,eq,P.val_H,ev,Poly.collect_eval _ (ringOps F),pad,Cells.Fiber.put_push]
  rfl

theorem same_run (iv : P.IVT F) (e : Env F) (t : Tree Bool) (x y : F)
    (h : ∀ l ∈ tests t, sg (poly e l x) = sg (poly e l y)) :
    Tree.run (P.library iv).laws.toGround (Data.withOne x e) t =
      Tree.run (P.library iv).laws.toGround (Data.withOne y e) t := by
  induction t with
  | leaf => rfl
  | ask a f ih =>
    have eq := P.sign_eq (h (coeffs a) List.mem_cons_self)
    rw [coeffs_ok,coeffs_ok] at eq
    rw [Tree.run_ask,Tree.run_ask]
    have s : (P.library iv).laws.sgn (a.eval (ops F) (Data.withOne x e)) =
        (P.library iv).laws.sgn (a.eval (ops F) (Data.withOne y e)) := eq
    rw [s]
    apply ih
    intro l m
    apply h
    generalize (P.library iv).laws.sgn (a.eval (ops F) (Data.withOne y e)) = b at m
    cases b <;> simp [tests,m]

theorem agree (iv : P.IVT F) {d : Data C F} (full : ∀ c, c ∈ d.colors)
    {k : Nat} {ps : List Sentence} {xs : List Index} {x y : F}
    (h : ∀ a ∈ shapes d.colors k ps, ∀ ys : List Index, ys.Sublist xs →
      ys.map d.color = a.colors → sg (a.atRows d ys x) = sg (a.atRows d ys y)) :
    Agree d xs k ps [x] [y] := by
  intro ys hy p hp
  obtain ⟨sub,bound⟩ := mem_rows.mp hy
  have m := covered full (l:=ys.map d.color) (n:=k) (by simpa using bound)
  have eq := same_run iv (d.ctx ⟨[],[]⟩ ys) (compile p) x y (fun l hl =>
    h ⟨ys.map d.color,l⟩ (List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr
      ⟨_,hp,List.mem_map.mpr ⟨_,hl,rfl⟩⟩⟩) ys sub rfl)
  rw [← compile_iff (P.library iv).laws,← compile_iff (P.library iv).laws]
  exact iff_of_eq (congrArg (· = true) eq)

/-- No field, word, profile or scalar value is used by this construction. -/
def compileShapes (cs : List C) (targets : List C → List Sentence) (m k : Nat) :=
  shapes cs (width m k) (lower m k
    (((words cs k).flatMap targets).map (Subst.apply (unpack m))))

def output (d : Data C F) (k : Nat) :=
  compileShapes d.colors d.targets d.m k

theorem correct (iv : P.IVT F)
    {d : Data C F} (full : ∀ c, c ∈ d.colors) {k : Nat} (b : Bounded d k) :
    Projection d (output d k) := by
  intro xs _ _ x y signs
  have h := agree iv full signs
  exact ⟨common iv full b h,common iv full b (fun ys m p t => (h ys m p t).symm)⟩

end EH26.Frame.Word46
