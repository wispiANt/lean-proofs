module

public import EH26.Gap45Transfer

/-! Disjoint selections suffice to bound *all* lower (or upper)
roots of one polynomial shape. Instead of numbering roots, compare the
two finite sets by an ordered-field sentence. The zero polynomial has
empty root list, as in UniRoot. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Data
variable {C F : Type} [Lean.Grind.Field F] [LT F]

structure Shape (C : Type) where
  colors : List C
  coeff : List Term

def poly (e : Env F) (ts : List Term) : P F := P.H (ts.map (Term.eval (ops F) e))

def Shape.atRows (a : Shape C) (d : Data C F) (xs : List Index) :=
  poly (d.ctx ⟨[],[]⟩ xs) a.coeff

def horner : List Term → Term
  | [] => .int 0
  | t::ts => .add t.up (.mul (.var 0 0 0) (horner ts))

theorem eval_horner (ts : List Term) (e : Env F) (x : F) :
    (horner ts).eval (ops F) (withOne x e) = poly e ts x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [horner,Term.eval,ih]
    unfold withOne
    rw [Term.up_eval]
    rfl

theorem ex1 (p : Sentence) (e : Env F) :
    (Sentence.ex 1 1 p).holds (ops F) e ↔ ∃ x, p.holds (ops F) (withOne x e) := by
  constructor
  · rintro ⟨u,h⟩
    have r : u = (fun _ _ => u 0 0) := by
      funext i j
      rw [show i = 0 by omega,show j = 0 by omega]
    rw [r] at h
    exact ⟨_,h⟩
  · exact fun ⟨x,h⟩ => ⟨fun _ _ => x,h⟩

def atRoot (ts : List Term) : Sentence :=
  let p := Sentence.equal (horner ts) (.int 0)
  .both p (.ex 1 1 (.neg (.equal (horner (ts.map Term.up)) (.int 0))))

def precedes (b : Bool) (x y : Term) : Sentence := if b then .less y x else .less x y

theorem before_iff (b : Bool) (x y : Term) (e : Env F) :
    (precedes b x y).holds (ops F) e ↔ P.before b (x.eval (ops F) e) (y.eval (ops F) e) := by
  cases b <;> rfl

theorem up_poly (ts : List Term) (x : F) (e : Env F) :
    poly (withOne x e) (ts.map Term.up) = poly e ts := by
  simp [poly,withOne,List.map_map,Function.comp_def]

variable [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem atRoot_iff (ts : List Term) (e : Env F) (x : F) :
    (atRoot ts).holds (ops F) (withOne x e) ↔ x ∈ (poly e ts).roots := by
  rw [atRoot,Sentence.holds,ex1,P.mem]
  simp only [Sentence.holds,Term.eval,eval_horner,Subst.zero,up_poly]
  constructor
  · rintro ⟨h,z,k⟩
    exact ⟨fun eq => k (by rw [eq,P.val_zero]),h⟩
  · rintro ⟨nz,h⟩
    exact ⟨h,Classical.byContradiction fun t =>
      nz (P.ext fun z => Classical.byContradiction fun u => t ⟨z,u⟩)⟩

def Dominated (b : Bool) (y : F) (p q : P F) :=
  ∀ x ∈ p.roots, P.before b x y →
    ∃ z ∈ q.roots, P.before b z y ∧ ¬P.before b z x

theorem dom_total (b : Bool) (y : F) (p q : P F) :
    Dominated b y p q ∨ Dominated b y q p := by
  by_cases h : Dominated b y p q
  · exact .inl h
  right
  intro z hz u
  apply Classical.byContradiction
  intro r
  apply h
  intro x hx v
  have t := Classical.byContradiction (p:=P.before b x z) fun k => r ⟨x,hx,v,k⟩
  exact ⟨z,hz,u,fun a => P.irr b z (P.trans a t)⟩

def comparison (b : Bool) (y : Term) (ts us : List Term) : Sentence :=
  let x := Term.var 0 0 0
  .neg (.ex 1 1 (.both (.both (atRoot ts) (precedes b x y.up))
    (.neg (.ex 1 1 (.both (atRoot (us.map Term.up))
      (.both (precedes b x y.up.up) (.neg (precedes b x x.up))))))))

theorem comparison_iff (b : Bool) (y : Term) (ts us : List Term) (e : Env F) :
    (comparison b y ts us).holds (ops F) e ↔
    Dominated b (y.eval (ops F) e) (poly e ts) (poly e us) := by
  have neg (e : Env F) (p : Sentence) : p.neg.holds (ops F) e ↔ ¬p.holds (ops F) e := Iff.rfl
  have both (e : Env F) (p q : Sentence) : (p.both q).holds (ops F) e ↔ p.holds (ops F) e ∧ q.holds (ops F) e := Iff.rfl
  simp only [comparison,neg,both,ex1,atRoot_iff,before_iff,up_poly]
  unfold withOne
  simp only [Term.up_eval]
  change (¬∃ x, (x ∈ (poly e ts).roots ∧ P.before b x (y.eval (ops F) e)) ∧
    ¬∃ z, z ∈ (poly e us).roots ∧ P.before b z (y.eval (ops F) e) ∧ ¬P.before b z x) ↔ _
  unfold Dominated
  grind

omit [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem sub_poly {e e' : Env F} {f : Env Term} (h : Subst.Realizes f e e') (ts : List Term) :
    poly e (ts.map (Subst.term f)) = poly e' ts := by
  simp only [poly,List.map_map,Function.comp_def,Subst.eval h]

def part (start n : Nat) : Env Term := fun l i j =>
  if l < 2 then if i < n then .var (l+2) (start+i) j else .int 0
  else .var (l+2) i j

namespace Data
variable (d : Data C F)

/-- Full indiscernibility, expressed with a fixed common exterior
pattern. The exterior may include X to the right of the interval. -/
def Full :=
  ∀ (s : Support) (J : Window), s.Outside J →
  ∀ xs ys, J.On xs → J.On ys → xs.map d.color = ys.map d.color →
    ∀ p, d.Test s d.y xs d.later p ↔ d.Test s d.y ys d.later p

omit [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem Full.same {d : Data C F} (h : d.Full) {s : Support} {J : Window}
    (ext : s.Outside J) : d.Same s J := by
  let f : Env Term := fun l i j => .var (l+2) i j
  have u (xs : List Index) :
      Subst.Realizes f (d.point s xs d.y d.later) (d.ctx s xs) := fun _ _ _ => rfl
  intro xs ys hx hy eq p
  exact (Subst.holds (u xs) p).symm.trans
    ((h s J ext xs ys hx hy eq (Subst.apply f p)).trans (Subst.holds (u ys) p))

omit [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem part_ok (ls xs rs : List Index) :
    Subst.Realizes (part ls.length xs.length) (d.point ⟨[],[]⟩ (ls ++ (xs ++ rs)) d.y d.later)
      (d.ctx ⟨[],[]⟩ xs) := by
  intro l i j
  by_cases lt : l < 2
  · rw [part,if_pos lt]
    by_cases h : i < xs.length
    · rw [if_pos h]
      change d.ctx ⟨[],[]⟩ (ls ++ (xs ++ rs)) l (ls.length+i) j = _
      match l with
      | 0 | 1 => simp [ctx,rows,List.getElem?_append_right,List.getElem?_append_left h]
      | _+2 => omega
    · rw [if_neg h]
      match l with
      | 0 | 1 => simp [ctx,rows,h,Term.eval,Subst.zero]
      | _+2 => omega
  rw [part,if_neg lt]
  match l with
  | 0 | 1 => omega
  | 2 | 3 | 4 | 5 | _+6 => rfl

def pair (a : Shape C) (b : Bool) :=
  comparison b (.var 1 0 0) (a.coeff.map (Subst.term (part 0 a.colors.length)))
    (a.coeff.map (Subst.term (part a.colors.length a.colors.length)))

theorem pair_ok (a : Shape C) (b : Bool) (xs ys : List Index)
    (h : xs.map d.color = a.colors) (k : ys.map d.color = a.colors) :
    d.Test ⟨[],[]⟩ d.y (xs ++ ys) d.later (pair a b) ↔
      Dominated b d.y (a.atRows d xs) (a.atRows d ys) := by
  have p : xs.length = a.colors.length := by rw [← h,List.length_map]
  have q : ys.length = a.colors.length := by rw [← k,List.length_map]
  have i := d.part_ok [] xs ys
  have j := d.part_ok xs ys []
  simp only [List.nil_append,List.append_nil,List.length_nil,p,q] at i j
  rw [Test,pair,comparison_iff,sub_poly i,sub_poly j]
  rfl

theorem disjoint (full : d.Full) (a : Shape C) (b : Bool) (J : Window)
    (xs ys zs : List Index) (l : J.On (xs ++ ys)) (r : J.On (ys ++ zs))
    (x : xs.map d.color = a.colors) (y : ys.map d.color = a.colors)
    (z : zs.map d.color = a.colors) :
    Dominated b d.y (a.atRows d ys) (a.atRows d xs) ∨
      Dominated b d.y (a.atRows d ys) (a.atRows d zs) := by
  rcases dom_total b d.y (a.atRows d xs) (a.atRows d ys) with left | right
  · have h := full ⟨[],[]⟩ J (by simp [Support.Outside]) _ _ l r
      (by rw [List.map_append,List.map_append,x,y,z]) (pair a b)
    rw [d.pair_ok _ _ _ _ x y,d.pair_ok _ _ _ _ y z] at h
    exact .inr (h.mp left)
  exact .inl right

end Data
end EH26.Frame.Gap45
