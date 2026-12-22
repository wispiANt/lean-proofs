module

public import EH26.Basis49
public import EH26.Cell48Shape

/-! Two evaluations of the same polynomial. The pure field type
supplies all comparisons using a finite pool of coefficients. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Std Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Lean.Grind.Field F] {A : F → Prop} {X Y γ : List F}
  {x y u v : F}

inductive Tracks (A : F → Prop) (X Y : List F) : F → F → Prop
  | const {x : _} : A x → Tracks A X Y x x
  | coord (i : Nat) : Tracks A X Y (X[i]?.getD 0) (Y[i]?.getD 0)
  | add {x y u v : _} : Tracks A X Y x y → Tracks A X Y u v → Tracks A X Y (x+u) (y+v)
  | mul {x y u v : _} : Tracks A X Y x y → Tracks A X Y u v → Tracks A X Y (x*u) (y*v)

namespace Tracks
theorem poly (p : Tracks A X Y x y) (z : A 0) : Poly A X x := by
  induction p with
  | const h => exact .const h
  | coord i =>
    cases e : X[i]? with
    | none => exact .const z
    | some x => exact .var (List.mem_of_getElem? e)
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

variable [LT F]

def pool (l : List F) : Env F := fun _ i _ => l[i]?.getD 0

def names (X Y : List F) (l : List F) (x y : F) :=
  ∃ t : Term, t.eval (ops F) (Cell48.binders (pool l) X) = x ∧
    t.eval (ops F) (Cell48.binders (pool l) Y) = y

theorem represent (p : Tracks A X Y x y) (len : X.length = Y.length) :
    ∃ s : List F, (∀ a ∈ s, A a) ∧ ∀ l, s ⊆ l → names X Y l x y := by
  induction p with
  | @const x hx =>
    refine ⟨[x],by simpa,fun l h => ?_⟩
    obtain ⟨i,e⟩ := List.getElem?_of_mem (h List.mem_cons_self)
    have k (Z : List F) : (Term.var Z.length i 0).eval (ops F) (Cell48.binders (pool l) Z) = x :=
      (Cell48.shifted (pool l) Z 0 i 0).trans (by simp [pool,e])
    exact ⟨.var X.length i 0,k _,by rw [len]; exact k _⟩
  | coord i =>
    refine ⟨[],by simp,fun l _ => ?_⟩
    by_cases h : i < X.length
    · exact ⟨.var i 0 0,Cell48.coord _ X i h,Cell48.coord _ Y i (by omega)⟩
    exact ⟨.int 0,by simp [Term.eval,Trajectory.Subst.zero,h],
      by simp [Term.eval,Trajectory.Subst.zero,← len,h]⟩
  | add _ _ a b | mul _ _ a b =>
    obtain ⟨s,hs,f⟩ := a
    obtain ⟨t,ht,g⟩ := b
    refine ⟨s++t,fun _ m => (List.mem_append.mp m).elim (hs _) (ht _),fun l h => ?_⟩
    obtain ⟨r,rx,ry⟩ := f l (fun _ m => h (List.mem_append_left _ m))
    obtain ⟨w,wx,wy⟩ := g l (fun _ m => h (List.mem_append_right _ m))
    solve
    | exact ⟨.add r w,by rw [Term.eval,rx,wx]; rfl,by rw [Term.eval,ry,wy]; rfl⟩
    | exact ⟨.mul r w,by rw [Term.eval,rx,wx]; rfl,by rw [Term.eval,ry,wy]; rfl⟩

end Tracks

structure Forced (A : F → Prop) (X Y : List F) [LT F] : Prop where
  zero : A 0
  negOne : A (-1)
  one : A 1
  lt : ∀ {x y u v}, Tracks A X Y x y → Tracks A X Y u v → (x < u ↔ y < v)

variable [LT F] {bs : List (Band F)}

theorem forced (z : A 0) (n : A (-1)) (o : A 1)
    (force : Forces (Fiber.language (fun _ => A)) 0 X bs)
    (m : Inside bs X) (m' : Inside bs Y) : Forced A X Y := by
  have len := (Cell48.inside_length m).trans (Cell48.inside_length m').symm
  refine ⟨z,n,o,fun {x y u v} a b => ?_⟩
  obtain ⟨s,hs,f⟩ := a.represent len
  obtain ⟨t,ht,g⟩ := b.represent len
  obtain ⟨r,rx,ry⟩ := f (s++t) (fun _ h => List.mem_append_left _ h)
  obtain ⟨w,wx,wy⟩ := g (s++t) (fun _ h => List.mem_append_right _ h)
  let e := Tracks.pool (s++t)
  have all (d i j : Nat) : A (e d i j) := by
    unfold e Tracks.pool
    cases eq : (s++t)[i]? with
    | none => exact z
    | some a => exact (List.mem_append.mp (List.mem_of_getElem? eq)).elim (hs _) (ht _)
  have lang := Cell48.language_env A e all (.less r w)
  have hh : Cell48.test (.less r w) e X ↔ Cell48.test (.less r w) e Y :=
    ⟨fun p => force _ lang p Y m',
      fun q => Classical.byContradiction fun p => force _ (Fiber.neg lang) p Y m' q⟩
  unfold Cell48.test e at hh
  rw [Sentence.holds,Sentence.holds,rx,ry,wx,wy] at hh
  exact hh

end EH26.Frame.Basis49
