module

public import EH26.Logic51

/-! Substitution of total scalar graphs in mixed predicates. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Trajectory Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K} {E : X → Env K}
  {G : Y → Env K} {p q : X → Prop} {f g : X → K}

theorem Def.congr (hp : Def A E p) (e : ∀ x, p x ↔ q x) : Def A E q :=
  (funext fun x => propext (e x)) ▸ hp

theorem Def.imp (hp : Def A E p) (hq : Def A E q) : Def A E (fun x => p x → q x) :=
  (hp.both hq.neg).neg.congr (by simp)

theorem Def.or (hp : Def A E p) (hq : Def A E q) : Def A E (fun x => p x ∨ q x) :=
  (hp.neg.imp hq).congr (by intro; grind)

theorem Def.truth : Def A E (fun _ => True) :=
  ⟨fun _ _ _ => 0,fun _ => 0,.pure (.truth true),fun _ _ _ => A.zero,fun _ => ⟨fun _ => rfl,fun _ => trivial⟩⟩

theorem allList {I : Type} (xs : List I) (p : X → I → Prop)
    (h : ∀ i ∈ xs, Def A E (fun x => p x i)) : Def A E (fun x => ∀ i ∈ xs, p x i) := by
  induction xs with
  | nil => simpa using (Def.truth (A:=A) (E:=E))
  | cons a xs ih =>
    exact ((h a (.head _)).both (ih fun i m => h i (.tail _ m))).congr
      (fun x => List.forall_mem_cons.symm)

theorem allFin {n : Nat} (p : X → Fin n → Prop)
    (h : ∀ i, Def A E (fun x => p x i)) : Def A E (fun x => ∀ i, p x i) :=
  (allList (List.finRange n) p (fun i _ => h i)).congr (by simp [List.finRange])

theorem Fn.reindex (hf : Fn A E f) (u : Y → X) (r : Nat → Nat)
    (h : ∀ y, Valued.Reads r (G y) (E (u y))) : Fn A G (fun y => f (u y)) := by
  refine Def.reindex (E':=push G) hf (fun y : Y × K => (u y.1,y.2)) (Valued.bump r) ?_
  intro y
  exact (h y.1).matrix (fun (_ _ : Fin 1) => y.2)

theorem Fn.up (hf : Fn A E f) : Fn A (push E) (fun x => f x.1) :=
  hf.reindex Prod.fst Nat.succ (fun _ _ => rfl)

theorem Fn.bind (hf : Fn A E f) (t : X → K → Prop)
    (ht : Def A (push E) (fun x => t x.1 x.2)) : Def A E (fun x => t x (f x)) :=
  (Def.ex (p:=fun x z => z = f x ∧ t x z) (Def.both hf ht)).congr (by simp)

theorem atom (φ : Valued.Formula) (u : Nat → Group K)
    (h : ∀ x, p x ↔ φ.holds (Natural.value K) (join (E x) (fun _ _ _ => 0)) u) : Def A E p :=
  ⟨_,u,φ,fun _ _ _ => A.zero,h⟩

theorem Fn.const (a : K) (ha : A.ok a) : Fn A E (fun _ => a) :=
  ⟨fun _ _ _ => a,fun _ => 0,.pure (.equal (.var 0 0 0) (.var 1 0 0)),fun _ _ _ => ha,fun _ => Iff.rfl⟩

theorem Fn.zero : Fn A E (fun _ => 0) := Fn.const _ A.zero

theorem Fn.int (z : Int) : Fn A E (fun _ => (ops K).int z) :=
  atom (.pure (.equal (.var 0 0 0) (.int z))) (fun _ => 0) (fun _ => Iff.rfl)

theorem Fn.slot (d i j : Nat) : Fn A E (fun x => E x d i j) := by
  apply atom (.pure (.equal (.var 0 0 0) (.var ((d+1)*2) i j))) (fun _ => 0)
  intro x
  change _ ↔ x.2 = join (push E x) (fun _ _ _ => 0) ((d+1)*2) i j
  simp [join,push,Fiber.push,extend]

theorem Fn.top : Fn A (push E) Prod.snd := Fn.slot 0 0 0

end EH26.Frame.Local51
