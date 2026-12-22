module

public import EH26.Gap45Ramsey
public import EH26.TrajectoryFormula

/-! Pull back a finite indiscernibility diagram and the common
targets along an order-preserving copy of the original colored tuple.
Only the finite exterior and the coordinates preceding the one being
removed enter the type transfer. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {C F : Type} [Lean.Grind.Field F] [LT F]

structure Support where
  xs : List Index
  zs : List Index

def Support.Outside (s : Support) (J : Window) :=
  (∀ i ∈ s.xs, i ≤ J.a ∨ J.b ≤ i) ∧ ∀ i ∈ s.zs, i ≤ J.a

/-- Fixed entries include the earlier parameters. X and Z denote the
two separate (zero-padded) raw rows of a position. -/
structure Data (C F : Type) [Lean.Grind.Field F] where
  color : Index → C
  colors : List C
  X : Index → Nat → F
  Z : Index → Nat → F
  fixed : Nat → Nat → F
  y : F
  m : Nat
  later : Matrix F 1 m
  targets : List C → List Sentence
  p : Index → Prop
  q : Index → Prop
  Lp : F → Prop
  Lq : F → Prop

namespace Data
variable (d : Data C F)

def rows (v : Index → Nat → F) (xs : List Index) (i j : Nat) : F :=
  match xs[i]? with
  | some x => v x j
  | none => 0

/-- Depths 0,1 are X,Z on the selected word. Depths 2,3,4,5 are fixed
data, X on all X supports and X,Z on the completed (left) supports. -/
def ctx (s : Support) (xs : List Index) : Env F
  | 0 => rows d.X xs
  | 1 => rows d.Z xs
  | 2 => d.fixed
  | 3 => rows d.X s.xs
  | 4 => rows d.X s.zs
  | 5 => rows d.Z s.zs
  | _ => fun _ _ => 0

def withOne (x : F) (e : Env F) :=
  extend (ops F) (k:=1) (d:=1) (fun _ _ => x) e

def point (s : Support) (xs : List Index) (x : F) (w : Matrix F 1 d.m) :=
  extend (ops F) w (withOne x (d.ctx s xs))

def Target (xs : List Index) (x : F) (w : Matrix F 1 d.m) :=
  ∀ p ∈ d.targets (xs.map d.color), p.holds (ops F) (d.point ⟨[],[]⟩ xs x w)

def Test (s : Support) (x : F) (xs : List Index) (w : Matrix F 1 d.m) (p : Sentence) :=
  p.holds (ops F) (d.point s xs x w)

/-- No active positions are available in the defining graph. -/
def Defines (s : Support) (x : F) :=
  ∃ p : Sentence, ∀ z, p.holds (ops F) (withOne z (d.ctx s [])) ↔ z = x

def Same (s : Support) (J : Window) :=
  ∀ xs ys, J.On xs → J.On ys → xs.map d.color = ys.map d.color →
    ∀ p : Sentence, p.holds (ops F) (d.ctx s xs) ↔ p.holds (ops F) (d.ctx s ys)

def Good (s : Support) (x : F) (tests : List Sentence) (xs : List Index) (w : Matrix F 1 d.m) :=
  (∀ zs : List Index, zs.Sublist xs → d.Target zs x w) ∧
  ∀ us vs : List Index, us.Sublist xs → vs.Sublist xs → us.map d.color = vs.map d.color →
    ∀ a ∈ tests, d.Test s x us w a ↔ d.Test s x vs w a

def Projected (J : Window) (x : F) :=
  ∀ xs, J.On xs → ∃ w, ∀ zs : List Index, zs.Sublist xs → d.Target zs x w

def pull {n : Nat} (is : List (Fin n)) (keep : Bool) : Env Term := fun l i j =>
  if l < 2 then Checklist.project is l i j
  else if l = 2 ∨ keep then .var l i j else .int 0

def lookup {n : Nat} {xs : List Index} (h : n = xs.length) :=
  fun i : Fin n => xs[i.val]'(h ▸ i.isLt)

private theorem pull_row {n : Nat} {xs : List Index} (h : n = xs.length)
    (s : Support) (is : List (Fin n)) (l : Nat) (lt : l < 2) (i j : Nat) :
    (Checklist.project is l i j).eval (ops F) (d.ctx s xs) =
      d.ctx s (is.map (lookup h)) l i j := by
  simp only [Checklist.project]
  cases t : is[i]? with
  | none =>
    have h0 := Subst.zero (F:=F)
    match l with
    | 0 | 1 => simp [ctx,rows,t,Term.eval,h0]
    | _+2 => omega
  | some u =>
    have k : u.val < xs.length := h ▸ u.isLt
    match l with
    | 0 | 1 => simp [ctx,rows,t,Term.eval,lookup,List.getElem?_eq_getElem k]
    | _+2 => omega

theorem pull_ok {n : Nat} {xs : List Index} (h : n = xs.length)
    (s : Support) (is : List (Fin n)) (keep : Bool) :
    Subst.Realizes (pull is keep) (d.ctx s xs)
      (d.ctx (if keep then s else ⟨[],[]⟩) (is.map (lookup h))) := by
  intro l i j
  by_cases lt : l < 2
  · rw [pull,if_pos lt,d.pull_row h s is l lt]
    match l with
    | 0 | 1 => rfl
    | _+2 => omega
  rw [pull,if_neg lt]
  cases keep
  · match l with
    | 0 | 1 => omega
    | 2 => rfl
    | 3 | 4 | 5 | _+6 => exact Subst.zero
  · simp [Term.eval]
    match l with
    | 0 | 1 => omega
    | 2 | 3 | 4 | 5 | _+6 => rfl

theorem subst_ok {n : Nat} {xs : List Index} (h : n = xs.length)
    (s : Support) (is : List (Fin n)) (keep : Bool)
    (x : F) (w : Matrix F 1 d.m) (p : Sentence) :
    (Subst.apply (Subst.lift (Subst.lift (pull is keep))) p).holds (ops F) (d.point s xs x w) ↔
    p.holds (ops F) (d.point (if keep then s else ⟨[],[]⟩) (is.map (lookup h)) x w) :=
  Subst.holds (Subst.extend_ok (Subst.extend_ok (d.pull_ok h s is keep)
    (k:=1) (d:=1) (fun _ _ => x)) w) p

def equiv (p q : Sentence) := Sentence.both (.neg (.both p (.neg q))) (.neg (.both q (.neg p)))

theorem equiv_ok (p q : Sentence) (e : Env F) :
    (equiv p q).holds (ops F) e ↔ (p.holds (ops F) e ↔ q.holds (ops F) e) := by
  simp only [equiv,Sentence.holds]
  grind

def fragment (ws : List C) (tests : List Sentence) : Sentence :=
  let parts := Checklist.choices (List.finRange ws.length)
  let atRow := fun (is : List (Fin ws.length)) (keep : Bool) =>
    Subst.apply (Subst.lift (Subst.lift (pull is keep)))
  .all parts fun is => .both
    (.all (d.targets (is.map ws.get)) (atRow is false))
    (.all parts fun js =>
      if is.map ws.get = js.map ws.get then
        .all tests fun p => equiv (atRow is true p) (atRow js true p)
      else .truth true)

theorem fragment_ok (s : Support) (xs : List Index) (x : F)
    (w : Matrix F 1 d.m) (tests : List Sentence) :
    (d.fragment (xs.map d.color) tests).holds (ops F) (d.point s xs x w) ↔
      d.Good s x tests xs w := by
  let len : (xs.map d.color).length = xs.length := by simp
  let f := lookup len
  have e : (List.finRange (xs.map d.color).length).map f = xs := by
    apply List.ext_getElem <;> simp [f,lookup]
  have label : (xs.map d.color).get = d.color ∘ f := by funext i; simp [f,lookup]
  have atRow (is : List (Fin (xs.map d.color).length)) := d.subst_ok len s is
  have sub {is : List (Fin (xs.map d.color).length)}
      (h : is.Sublist (List.finRange (xs.map d.color).length)) :
      (is.map f).Sublist xs := by have m := h.map f; rw [e] at m; exact m
  simp only [fragment,Sentence.all_iff,Checklist.chosen,Sentence.holds,atRow,↓reduceIte,
    Bool.false_eq_true,label,← List.map_map]
  constructor
  · intro h
    constructor
    · intro zs hz
      rw [← e] at hz
      obtain ⟨is,hi,rfl⟩ := List.sublist_map_iff.mp hz
      exact (h is hi).1
    intro us vs hu hv eq p m
    rw [← e] at hu hv
    obtain ⟨is,hi,rfl⟩ := List.sublist_map_iff.mp hu
    obtain ⟨js,hj,rfl⟩ := List.sublist_map_iff.mp hv
    have u := (h is hi).2 js hj
    rw [if_pos eq,Sentence.all_iff] at u
    simpa only [equiv_ok,atRow,ite_true] using! u p m
  · intro h is hi
    refine ⟨h.1 _ (sub hi),?_⟩
    intro js hj
    split
    · rename_i eq
      rw [Sentence.all_iff]
      intro p hp
      simpa only [equiv_ok,atRow,ite_true] using! h.2 _ _ (sub hi) (sub hj) eq p hp
    · rfl

theorem same_defined {s : Support} {x : F} {J : Window}
    (same : d.Same s J) (defn : d.Defines s x)
    {xs ys} (hx : J.On xs) (hy : J.On ys) (eq : xs.map d.color = ys.map d.color)
    (p : Sentence) :
    p.holds (ops F) (withOne x (d.ctx s xs)) ↔ p.holds (ops F) (withOne x (d.ctx s ys)) := by
  obtain ⟨g,hg⟩ := defn
  let g' := Subst.apply (Subst.lift (pull ([] : List (Fin 0)) true)) g
  have graph (zs : List Index) (z : F) :
      g'.holds (ops F) (withOne z (d.ctx s zs)) ↔ z = x := by
    have a : Subst.Realizes (pull ([] : List (Fin 0)) true) (d.ctx s zs) (d.ctx s []) := by
      intro l i j
      match l with
      | 0 | 1 => exact Subst.zero
      | 2 | 3 | 4 | 5 | _+6 => rfl
    exact (Subst.holds (Subst.extend_ok a (k:=1) (d:=1) (fun _ _ => z)) g).trans (hg z)
  let q := Sentence.ex 1 1 (.both g' p)
  have eval (zs : List Index) : q.holds (ops F) (d.ctx s zs) ↔
      p.holds (ops F) (withOne x (d.ctx s zs)) := by
    constructor
    · rintro ⟨u,h,k⟩
      have r : u = (fun _ _ => u 0 0) := by
        funext i j
        rw [show i = 0 by omega, show j = 0 by omega]
      rw [r] at h k
      have t := (graph zs _).mp h
      rw [t] at k
      exact k
    · exact fun h => ⟨fun _ _ => x,(graph zs x).mpr rfl,h⟩
  exact (eval xs).symm.trans ((same xs ys hx hy eq q).trans (eval ys))

theorem rechoose_finite {s : Support} {x : F} {J : Window}
    (paint : Index.painted d.color) (full : ∀ a, a ∈ d.colors)
    (same : d.Same s J) (defn : d.Defines s x)
    (all : d.Projected J x) (tests : List Sentence) {xs} (hx : J.On xs) :
    ∃ w, d.Good s x tests xs w := by
  obtain ⟨ys,hy,eq,w,h⟩ := thin paint d.colors full J (xs.map d.color) tests
    (fun zs => d.Target zs x) (d.Test s x) all
  have t := (d.fragment_ok s ys x w tests).mpr h
  rw [eq] at t
  obtain ⟨z,r⟩ := (d.same_defined same defn hy hx eq
    (.ex 1 d.m (d.fragment (xs.map d.color) tests))).mp ⟨w,t⟩
  exact ⟨z,(d.fragment_ok s xs x z tests).mp r⟩

end Data
end EH26.Frame.Gap45
