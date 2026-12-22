module

public import EH26.Cell48Shape

/-! The transported cell still forces the complete type over
the image of the old cut field in any ordered-field extension with
polynomial IVT. In particular the variable tuples need not descend. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Cells Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]

def join (e v : Env F) : Env F := fun d =>
  if d % 2 = 0 then e (d/2) else v (d/2)

def implies (n : Nat) (p q : Sentence) : Sentence :=
  let g : Env Term := fun d i j => .var (d*2) i j
  let u : Env Term := fun d i j => .var (d*2+1) i j
  all n (.neg (.both (Subst.apply (raise g n) p) (.neg (Subst.apply (raise u n) q))))

theorem implies_iff (n : Nat) (p q : Sentence) (e v : Env F) :
    (implies n p q).holds (ops F) (join e v) ↔ Imp n p q e v := by
  let g : Env Term := fun d i j => .var (d*2) i j
  let u : Env Term := fun d i j => .var (d*2+1) i j
  have a : Subst.Realizes g (join e v) e := by
    intro d i j
    simp [g,Term.eval,join]
  have b : Subst.Realizes u (join e v) v := by
    intro d i j
    simp [u,Term.eval,join,show (d*2+1)%2 = 1 by omega,show (d*2+1)/2 = d by omega]
  unfold implies Imp
  rw [all_iff]
  apply forall_congr'
  intro xs
  apply forall_congr'
  intro len
  rw [← len]
  simp only [test,Sentence.holds,not_and,Classical.not_not]
  exact imp_congr (Subst.holds (raised a xs) p) (Subst.holds (raised b xs) q)

def over (f : Map F K) (D : F → Prop) (z : K) := ∃ x, D x ∧ f.map x = z

theorem map_push (f : Map F K) (e : Env F) (xs : List F) :
    f.env (binders e xs) = binders (f.env e) (xs.map f.map) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,binders,binders,← ih]
    funext d i j
    cases d with
    | succ => rfl
    | zero =>
      simp only [Field.Embedding.env,Fiber.push,EH26.Sweep.Scalar.extend]
      split <;> simp [f.int,apply_ite f.map]

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (iv : P.IVT F) (iv' : P.IVT K) (f : Map F K)
include iv iv'

theorem map_test (e : Env F) (xs : List F) (p : Sentence) :
    test p (f.env e) (xs.map f.map) ↔ test p e xs := by
  rw [test,← map_push]
  exact f.holds_iff _ (P.library iv).laws (P.library iv').laws p

theorem map_imp (e v : Env F) (p q : Sentence) (n : Nat) :
    Imp n p q (f.env e) (f.env v) ↔ Imp n p q e v := by
  have pair : f.env (join e v) = join (f.env e) (f.env v) := by
    funext d i j
    simp only [Field.Embedding.env,join]
    split <;> rfl
  rw [← implies_iff,← implies_iff,← pair]
  exact f.holds_iff _ (P.library iv).laws (P.library iv').laws _

theorem map_shape {e : Env F} {p : Sentence} {n : Nat} {bs : List (Band F)}
    (rep : Represents n p e bs) :
    ∃ cs, Represents n p (f.env e) cs := by
  rw [← shape_iff,f.holds_iff _ (P.library iv).laws (P.library iv').laws,shape_iff]
  exact ⟨bs,rep⟩

theorem extension {e : Env F} {p : Sentence} {vs : List F} {bs : List (Band F)}
    (rep : Represents vs.length p e bs) (inside : Inside bs vs)
    {cs : List (Band K)} (copy : Represents vs.length p (f.env e) cs) :
    Inside cs (vs.map f.map) ∧
    ∀ D : F → Prop, D 0 → Forces (Fiber.language (fun _ => D)) 0 vs bs →
      Forces (Fiber.language (fun _ => over f D)) 0 (vs.map f.map) cs := by
  refine ⟨(copy.2.2 _ (List.length_map f.map)).mpr ((map_test iv iv' f e vs p).mpr
    ((rep.2.2 _ rfl).mp inside)),?_⟩
  intro D zero force E lang actual ys mem
  obtain ⟨pool,ok,get⟩ := lang vs.length
  obtain ⟨q,hq⟩ := get pool (fun _ m => m)
  let u := Fiber.read pool []
  have val (d i j : Nat) : over f D (u d i j) := by
    simp only [u,Fiber.read]
    cases h : pool[i]? with
    | some x => exact ok x (List.mem_of_getElem? h)
    | none => exact ⟨0,zero,by simpa only [Subst.zero] using! f.int 0⟩
  let v : Env F := fun d i j => (val d i j).choose
  have values (d i j : Nat) : D (v d i j) := (val d i j).choose_spec.1
  have eq : f.env v = u := by
    funext d i j
    exact (val d i j).choose_spec.2
  have read (xs : List K) : Fiber.read pool xs = binders u xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Fiber.push x) ih
  have defn (xs : List K) (len : xs.length = vs.length) : E xs ↔ test q (f.env v) xs := by
    rw [hq _ len,read,test,eq]
  have orig := (map_test iv iv' f v vs q).mp ((defn _ (List.length_map f.map)).mp actual)
  have imp : Imp vs.length p q e v := fun xs k w =>
    force _ (language_env D v values q) orig xs ((rep.2.2 _ k).mpr w)
  have len := (inside_length mem).trans copy.1
  exact (defn ys len).mpr ((map_imp iv iv' f e v p q _).mpr imp ys len
    ((copy.2.2 ys len).mp mem))

end EH26.Frame.Cell48
