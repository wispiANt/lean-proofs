module

public import Std

@[expose] public section

/-!
# Bukh–Matoušek, Question 2

Definition 1.3 and Question 2 of arXiv:1207.0705v2, pages 3–4.
A real coordinate is presented by a rational Cauchy sequence. Strict
comparison uses an eventual positive gap, so different presentations
of the same limit give the same result. No real number is input to the
algorithm. Its input consists solely of finite syntax.
-/
namespace BM.Rational

/-- A rational Cauchy sequence representing its real limit. The two
indices range independently, giving both signs of the difference. -/
structure RealCode where
  val : Nat → Rat
  cauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i ≥ N, ∀ j ≥ N, val i - val j < ε

/-- Rational polynomials in k points of dimension d. Coordinates are
indexed first by tuple position and then by coordinate within a point. -/
inductive Poly (k d : Nat) where
  | rat (q : Rat)
  | coord (row : Fin k) (col : Fin d)
  | add (p q : Poly k d)
  | mul (p q : Poly k d)

/-- Boolean combinations of polynomial comparisons. -/
inductive Formula (k d : Nat) where
  | eq (p q : Poly k d)
  | lt (p q : Poly k d)
  | le (p q : Poly k d)
  | neg (p : Formula k d)
  | both (p q : Formula k d)
  | either (p q : Formula k d)

/-- A semialgebraic predicate of positive arity predArity + 1. -/
structure Predicate (d : Nat) where
  predArity : Nat
  body : Formula (predArity+1) d

/-- The ambient dimension and a finite family, possibly empty. -/
structure Input where
  dim : Nat
  family : List (Predicate dim)

variable {k d : Nat}

/-- Number of points in one application of the predicate. -/
def Predicate.arity (p : Predicate d) := p.predArity + 1

/-- Evaluate at the nth rational approximants. A missing point defaults
to zero only to make the definition total. All tested tuples have length k. -/
def Poly.sample (xs : List (Fin d → RealCode)) (n : Nat) : Poly k d → Rat
  | .rat q => q
  | .coord i j => ((xs[i.val]?.map fun x => (x j).val n).getD 0)
  | .add p q => p.sample xs n + q.sample xs n
  | .mul p q => p.sample xs n * q.sample xs n

/-- The real value of p is strictly less than the real value of q. -/
def below (xs : List (Fin d → RealCode)) (p q : Poly k d) :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n ≥ N, δ ≤ q.sample xs n - p.sample xs n

/-- Truth on the limiting points. Equality means neither strict comparison holds. -/
def Formula.test (xs : List (Fin d → RealCode)) : Formula k d → Prop
  | .eq p q => ¬ below xs p q ∧ ¬ below xs q p
  | .lt p q => below xs p q
  | .le p q => ¬ below xs q p
  | .neg p => ¬ p.test xs
  | .both p q => p.test xs ∧ q.test xs
  | .either p q => p.test xs ∨ q.test xs

/-- Every requested length n has a forcing length N. Both selections
use strictly increasing indices. Point values may repeat. One predicate
is selected after the subsequence and applies to every tuple of its arity. -/
def Input.erdosSzekeres (a : Input) :=
  ∀ n : Nat, ∃ N : Nat, ∀ xs : List (Fin a.dim → RealCode), xs.length = N →
    ∃ is : List (Fin xs.length), is.Pairwise (· < ·) ∧ is.length = n ∧
      ∃ p ∈ a.family, ∀ js : List (Fin (is.map xs.get).length),
        js.Pairwise (· < ·) → js.length = p.arity →
          p.body.test (js.map (is.map xs.get).get)

end BM.Rational

namespace EH26.Sweep.Scalar
structure Ops (F : Type) where
  int : Int → F
  add : F → F → F
  mul : F → F → F
  lt : F → F → Prop
abbrev Vec (F : Type) (d : Nat) := Fin d → F
abbrev Env (F : Type) := Nat → Nat → Nat → F
variable {F : Type} (o : Ops F)
def empty : Env F := fun _ _ _ => o.int 0
inductive Term where
  | int (a : Int)
  | var (depth row col : Nat)
  | add (a b : Term)
  | mul (a b : Term)
namespace Term
def eval (e : Env F) : Term → F
  | int a => o.int a
  | var l i j => e l i j
  | add a b => o.add (eval e a) (eval e b)
  | mul a b => o.mul (eval e a) (eval e b)
def up : Term → Term
  | int a => int a
  | var l i j => var (l+1) i j
  | add a b => add a.up b.up
  | mul a b => mul a.up b.up
end Term
inductive Sentence where
  | truth (b : Bool)
  | equal (a b : Term)
  | less (a b : Term)
  | neg (p : Sentence)
  | both (p q : Sentence)
  | ex (rows cols : Nat) (p : Sentence)
namespace Sentence
def all {A : Type} (l : List A) (f : A → Sentence) :=
  l.foldr (fun a p => both (f a) p) (truth true)
end Sentence
end EH26.Sweep.Scalar

namespace EH26.Sweep.Scalar.Field
variable {F A B : Type}
inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, Repr
namespace Sign
def val : Sign → Int
  | neg => -1
  | zero => 0
  | pos => 1
def flip : Sign → Sign
  | neg => pos
  | zero => zero
  | pos => neg
def ofInt (z : Int) := if z < 0 then neg else if z = 0 then zero else pos
end Sign
def intOps : Ops Int := ⟨id,Int.add,Int.mul,Int.lt⟩
/-- Constant folding keeps sign tests with known results from generating
three separate continuations during repeated elimination. -/
def plus : Term → Term → Term
  | .int a, .int b => .int (a + b)
  | .int a, b => if a = 0 then b else .add (.int a) b
  | a, .int b => if b = 0 then a else .add a (.int b)
  | a, b => .add a b
def times : Term → Term → Term
  | .int a, .int b => .int (a * b)
  | .int a, b =>
    if a = 0 then .int 0 else if a = 1 then b else .mul (.int a) b
  | a, .int b =>
    if b = 0 then .int 0 else if b = 1 then a else .mul a (.int b)
  | a, b => .mul a b
def symbolic : Ops Term := ⟨.int, plus, times, fun _ _ => False⟩
inductive Tree (A : Type) where
  | leaf (a : A)
  | ask (p : Term) (next : Sign → Tree A)
namespace Tree
def read (o : Ops F) (s : F → Sign) (x : Env F) : Tree A → A
  | .leaf a => a
  | .ask p next => read o s x (next (s (p.eval o x)))
def branch (p : Term) (next : Sign → Tree A) : Tree A :=
  match p with
  | .int n => next (Sign.ofInt n)
  | t => .ask t next
def bind (t : Tree A) (f : A → Tree B) : Tree B :=
  match t with
  | .leaf a => f a
  | .ask p next => .ask p fun s => bind (next s) f
def choose (f : Sign → Tree Bool) :=
  (f .neg).bind fun b => if b then .leaf true else
    (f .zero).bind fun c => if c then .leaf true else f .pos
/-- After projection of a matrix block, the remaining depth-zero
coordinates are all interpreted as zero. -/
def lower : Term → Term
  | .int n => .int n
  | .var 0 _ _ => .int 0
  | .var (n+1) i j => .var n i j
  | .add a b => plus (lower a) (lower b)
  | .mul a b => times (lower a) (lower b)
def drop : Tree A → Tree A
  | .leaf a => .leaf a
  | .ask p f => branch (lower p) fun s => drop (f s)
def finish (t : Tree A) := t.read intOps Sign.ofInt (empty intOps)
end Tree
abbrev Cell := Nat × Nat
namespace Poly
def add (o : Ops F) : List F → List F → List F
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => o.add a b :: add o p q
def scale (o : Ops F) (a : F) (p : List F) := p.map (o.mul a)
def mul (o : Ops F) : List F → List F → List F
  | [], _ => []
  | a::p, q => add o (scale o a q) (o.int 0 :: mul o p q)
def diff (o : Ops F) (n : Nat) : List F → List F
  | [] => []
  | a::p => o.mul (o.int n) a :: diff o (n+1) p
def deriv (o : Ops F) (p : List F) := diff o 1 p.tail
/-- Collect a term in the selected coordinate. All other variables
remain symbolic coefficients. -/
def collect (u : Cell) : Term → List Term
  | .int n => [.int n]
  | .var l i j =>
    if l = 0 ∧ (i,j) = u then [.int 0,.int 1] else [.var l i j]
  | .add a b => add symbolic (collect u a) (collect u b)
  | .mul a b => mul symbolic (collect u a) (collect u b)
end Poly
open Poly Tree
namespace Euclid
/-- If a::p is the denominator and b::q the numerator, drop the leading
zero of a (b::q) - b X^(|q|-|p|) (a::p). -/
def cancel (o : Ops F) (a b : F) : List F → List F → List F
  | _, [] => []
  | [], c::q => scale o a (c::q)
  | d::p, c::q =>
    o.add (o.mul a c) (o.mul (o.int (-1)) (o.mul b d)) :: cancel o a b p q
def jump (s t : Sign) (m n : Nat) : Int :=
  if (m+n)%2 = 1 then s.val * t.val else 0
def step : Nat → List Term → List Term → Tree Int
  | 0, _, _ => .leaf 0
  | _+1, [], _ => .leaf 0
  | _+1, _::_, [] => .leaf 0
  | fuel+1, a::p, b::q =>
    branch a fun s =>
      if s = .zero then step fuel p (b::q) else
      branch b fun t =>
        if t = .zero then step fuel (a::p) q else
        if p.length ≤ q.length then
          (step fuel (a::p) (cancel symbolic a b p q)).bind fun z => .leaf (s.val * z)
        else
          (step fuel (b::q) (cancel symbolic b a q p)).bind fun z =>
            .leaf (jump s t p.length q.length - t.val * z)
/-- Input polynomials here revert to ascending order. -/
def compute (p q : List Term) : Tree Int :=
  step (p.length + q.length) p.reverse q.reverse
end Euclid
abbrev Tests (F : Type) := List (List F × Sign)
namespace Moments
/-- Use the first power as the second query except when testing zero. -/
def second (s : Sign) (q u : List F) := if s = .zero then q else u
def combine : Sign → Int → Int → Int
  | .neg, a, b => a - b
  | .zero, a, b => b - a
  | .pos, a, b => a + b
def expand (p q : List Term) : Tests Term → Tree Int
  | [] => Euclid.compute p (mul symbolic (deriv symbolic p) q)
  | (u,s)::c =>
    let v := mul symbolic q u
    (expand p (mul symbolic v u) c).bind fun a =>
      (expand p (second s q v) c).bind fun b => .leaf (combine s a b)
def positive (p : List Term) (c : Tests Term) :=
  (expand p [.int 1] c).bind fun z => .leaf (decide (0 < z))
end Moments
namespace Line
def orient (left : Bool) (n : Nat) (s : Sign) : Sign :=
  if left && n%2 = 1 then s.flip else s
def see (left : Bool) : List Term → Tree Sign
  | [] => .leaf .zero
  | a::p => branch a fun s => if s = .zero then see left p else .leaf (orient left p.length s)
def build : Tests Term → Tree (List Term)
  | [] => .leaf [.int 1]
  | (p,_)::c =>
    (see false p.reverse).bind fun s =>
      if s = .zero then build c else
        (build c).bind fun q => .leaf (mul symbolic p q)
def atEnd (left : Bool) : Tests Term → Tree Bool
  | [] => .leaf true
  | (p,s)::c =>
    (see left p.reverse).bind fun t => if t = s then atEnd left c else .leaf false
def sample (o : Ops F) (p : List F) := mul o p (deriv o p)
def general (c : Tests Term) : Tree Bool :=
  (atEnd false c).bind fun b => if b then .leaf true else
  (atEnd true c).bind fun d => if d then .leaf true else
  (build c).bind fun p => Moments.positive (sample symbolic p) c
/-- A common base case. For a single affine constraint, the only
exception to surjectivity is a vanishing slope. -/
def affine (a b : Term) (s : Sign) : Tree Bool :=
  branch a fun t => if t = .zero then
    branch b fun u => .leaf (decide (u = s))
  else .leaf true
def check (c : Tests Term) : Tree Bool :=
  match c with
  | [([b,a],s)] => affine a b s
  | c => general c
end Line
namespace Tree
def same : Term → Term → Bool
  | .int a, .int b => a == b
  | .var i j k, .var u v w => i == u && j == v && k == w
  | .add a b, .add c d | .mul a b, .mul c d => same a c && same b d
  | _, _ => false
abbrev Known := Term → Option Sign
def insert (m : Known) (a : Term) (s : Sign) : Known :=
  fun p => if same a p then some s else m p
def prune {A : Type} (m : Known) : Tree A → Tree A
  | .leaf a => .leaf a
  | .ask p f =>
    match m p with
    | some s => prune m (f s)
    | none => .ask p fun s => prune (insert m p s) (f s)
end Tree
/-- Tests independent of the eliminated cell can stay on the outside.
This prevents long lists of unrelated tests entering the sign sum. -/
def uses (u : Cell) : Term → Bool
  | .int _ => false
  | .var n i j => decide (n = 0 ∧ (i,j) = u)
  | .add a b | .mul a b => uses u a || uses u b
def path (u : Cell) (c : Tests Term) : Tree Bool → Tree Bool
  | .leaf b => if b then Line.check c else .leaf false
  | .ask a next =>
    if uses u a then choose fun s => path u ((collect u a,s)::c) (next s)
    else branch a fun s => path u c (next s)
def project (u : Cell) (t : Tree Bool) := path u [] (prune (fun _ => none) t)
def projectList (l : List Cell) (t : Tree Bool) := l.foldr project t
def cells (k d : Nat) : List Cell :=
  (List.range k).flatMap fun i => (List.range d).map fun j => (i,j)
def block (k d : Nat) (t : Tree Bool) := (projectList (cells k d) t).drop
def atom (a b : Term) (want : Sign) : Tree Bool :=
  branch (plus a (times (.int (-1)) b)) fun s => .leaf (decide (s = want))
def compile : Sentence → Tree Bool
  | .truth b => .leaf b
  | .equal a b => atom a b .zero
  | .less a b => atom a b .neg
  | .neg p => (compile p).bind fun b => .leaf (!b)
  | .both p q => (compile p).bind fun b => if b then compile q else .leaf false
  | .ex k d p => block k d (compile p)
def check (p : Sentence) : Bool := (compile p).finish
end EH26.Sweep.Scalar.Field

namespace EH26.Frame.Linear
abbrev Row := List Int
def sum : Row → Row → Row
  | [], q => q
  | i::p, [] => i::p
  | i::p, j::q => (i+j) :: sum p q
def times (n : Int) (p : Row) := p.map (n * ·)
end EH26.Frame.Linear

namespace EH26.Frame
variable {R : Type}
abbrev Key (dim : R → Nat) := (r : R) → Fin (dim r)
variable [DecidableEq R] {dim : R → Nat}
def put {V : R → Type} (x : (r : R) → V r) (i : R) (y : V i) : (r : R) → V r :=
  fun r => if h : i = r then h ▸ y else x r
def enumerate : List R → Key dim → List (Key dim)
  | [], k => [k]
  | r::rs, k => (List.finRange (dim r)).flatMap fun i => enumerate rs (put k r i)
end EH26.Frame

namespace EH25.SweepOnline
variable {C I : Type}
def maps [DecidableEq I] [Inhabited C] (palette : List C) : List I → List (I → C)
  | [] => [fun _ => default]
  | i::is => palette.flatMap fun c =>
      (maps palette is).map fun g x => if x = i then c else g x
end EH25.SweepOnline

namespace EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Frame.Linear
variable {A B : Type}
inductive Lin where
  | zero
  | var (i : Nat)
  | val (a : Term)
  | plus (x y : Lin)
  | scale (n : Int) (x : Lin)
def Lin.sub (x y : Lin) := x.plus (.scale (-1) y)
inductive Test (A : Type) where
  | leaf (a : A)
  | ask (a : Term) (f : Sign → Test A)
  | lt (x : Lin) (yes no : Test A)
namespace Test
def bind (p : Test A) (f : A → Test B) : Test B :=
  match p with
  | .leaf a => f a
  | .ask a k => .ask a (fun s => bind (k s) f)
  | .lt x y n => .lt x (bind y f) (bind n f)
def less (x y : Lin) (a b : Test A) := lt (x.sub y) a b
def either (a b : Test Bool) := a.bind fun z => if z then .leaf true else b
def both (a b : Test Bool) := a.bind fun z => if z then b else .leaf false
def flip (a : Test Bool) := a.bind fun z => .leaf (!z)
def ofTree : Tree A → Test A
  | .leaf a => .leaf a
  | .ask a f => .ask a fun s => ofTree (f s)
end Test
open Test
structure Bound where
  den : Nat
  num : Lin
  strict : Bool
namespace Bound
def cmp (p q : Bound) : Test Bool :=
  let a := Lin.scale (q.den+1 : Nat) p.num
  let b := Lin.scale (p.den+1 : Nat) q.num
  if p.strict || q.strict then less a b (.leaf true) (.leaf false)
    else less b a (.leaf false) (.leaf true)
def all (l : List A) (f : A → Test Bool) := l.foldr (fun x a => both (f x) a) (.leaf true)
def test (l r : List Bound) := all l fun p => all r (cmp p)
end Bound
def splitLin : Lin → Int × Lin
  | .zero => (0,.zero)
  | .var 0 => (1,.zero)
  | .var (i+1) => (0,.var i)
  | .val a => (0,.val a)
  | .plus a b =>
    let (i,x) := splitLin a
    let (j,y) := splitLin b
    (i+j,x.plus y)
  | .scale n a =>
    let (i,x) := splitLin a
    (n*i,x.scale n)
abbrev Cont := List Bound → List Bound → Test Bool
def branch (l r : List Bound) (a b : Cont) : Int → Lin → Test Bool
  | .ofNat 0, y => .lt y (a l r) (b l r)
  | .ofNat (n+1), y =>
    either (a l (⟨n,.scale (-1) y,true⟩::r)) (b (⟨n,.scale (-1) y,false⟩::l) r)
  | .negSucc n, y => either (a (⟨n,y,true⟩::l) r) (b l (⟨n,y,false⟩::r))
def project (p : Test Bool) : Cont :=
  match p with
  | .leaf z => fun l r => if z then Bound.test l r else .leaf false
  | .ask a f => fun l r => .ask a fun s => project (f s) l r
  | .lt y a b => fun l r => branch l r (project a) (project b) (splitLin y).1 (splitLin y).2
def group (p : Test Bool) := project p [] []
def headStep (a : Term) (g : Lin) (tail : Sign × Lin) : Test (Sign × Lin) :=
  .ask a fun s =>
    let c := if s = .zero then Lin.zero else .val a
    let h := g.plus tail.2
    if tail.1 = .zero then .leaf (s,c)
    else if s = .zero then .leaf (tail.1,h)
    else .less h c (.leaf (s,c)) (.leaf (tail.1,h))
def lead (g : Lin) : List Term → Test (Sign × Lin)
  | [] => .leaf (.zero,.zero)
  | a::p => (lead g p).bind (headStep a g)
def observe (g : Lin) (a : Term) :=
  lead g ((Poly.collect (0,0) a).map Tree.lower)
def rewriteLin (g : Lin) : Lin → Test Lin
  | .zero => .leaf .zero
  | .var i => .leaf (.var i)
  | .val a => (observe g a).bind fun r => .leaf r.2
  | .plus a b => (rewriteLin g a).bind fun x =>
      (rewriteLin g b).bind fun y => .leaf (.plus x y)
  | .scale n a => (rewriteLin g a).bind fun x => .leaf (.scale n x)
def cofinal (g : Lin) : Test A → Test A
  | .leaf a => .leaf a
  | .ask a f => (observe g a).bind fun r => cofinal g (f r.1)
  | .lt l y n => (rewriteLin g l).bind fun x => .lt x (cofinal g y) (cofinal g n)
def covers (a r s : Term) : Sentence :=
  .both (.neg (.less r a)) (.neg (.less (.mul s a) (.int 1)))
def box (a r s : Term) : Sentence :=
  .neg (.both (.neg (covers a r s)) (.neg (covers (.mul (.int (-1)) a) r s)))
def shift (d : Nat) : Term → Term
  | .int i => .int i
  | .var k i j => .var (if k < d then k else k+2) i j
  | .add a b => .add (shift d a) (shift d b)
  | .mul a b => .mul (shift d a) (shift d b)
def insert (d : Nat) : Sentence → Sentence
  | .truth b => .truth b
  | .equal a b => .equal (shift d a) (shift d b)
  | .less a b => .less (shift d a) (shift d b)
  | .neg p => .neg (insert d p)
  | .both p q => .both (insert d p) (insert d q)
  | .ex k l p => .ex k l (insert (d+1) p)
def addBox (p : Sentence) (t : Term) :=
  (insert 1 p).both (box (shift 1 t) (.var 2 0 0) (.var 1 0 0))
def vanish (i : Nat) :=
  Test.lt (.var i) (.leaf false) (.lt (.scale (-1) (.var i)) (.leaf false) (.leaf true))
def fiber (i : Nat) (p : Sentence) (ts : List Term) : Test Bool :=
  match ts with
  | [] => ofTree (compile (.ex 1 1 p))
  | t::ts =>
    either (both (vanish i) (fiber (i+1) (.both p (.equal t (.int 0))) ts))
      (cofinal (.var i) (cofinal (.scale (-1) (.var i))
        (fiber (i+1) (addBox p t) (ts.map (shift 1)))))
termination_by ts.length
decreasing_by all_goals simp
def groups : Nat → Test Bool → Test Bool
  | 0, p => p
  | n+1, p => groups n (group p)
def Lin.terms : Lin → List Term
  | .val t => [t]
  | .plus a b => a.terms ++ b.terms
  | .scale _ a => a.terms
  | _ => []
def Lin.label (n i : Nat) : Lin → Lin
  | .zero => .zero
  | .var j => .var (n+j)
  | .val _ => .var i
  | .plus a b => .plus (label n i a) (label n (i+a.terms.length) b)
  | .scale k a => .scale k (label n i a)
abbrev Literals := List (Lin × Bool)
def terms (l : Literals) := l.flatMap (fun p => p.1.terms)
def labels (n i : Nat) : Literals → Test Bool
  | [] => .leaf true
  | (a,b)::l => both (.lt (a.label n i) (.leaf b) (.leaf (!b)))
      (labels n (i+a.terms.length) l)
def solve (p : Sentence) (l : Literals) : Test Bool :=
  let ts := terms l
  groups ts.length (both (fiber 0 p ts) (labels ts.length 0 l))
def require (t : Term) : Sign → Sentence
  | .zero => .equal t (.int 0)
  | .pos => .less (.int 0) t
  | .neg => .less t (.int 0)
def choose (f : Sign → Test Bool) := either (f .neg) (either (f .zero) (f .pos))
def paths : Test Bool → Sentence → Literals → Test Bool
  | .leaf b, p, l => if b then solve p l else .leaf false
  | .ask t f, p, l => choose fun s => paths (f s) (.both p (require t s)) l
  | .lt a y n, p, l => either (paths y p ((a,true)::l)) (paths n p ((a,false)::l))
def field (p : Test Bool) := paths p (.truth true) []
inductive Formula where
  | pure (p : Sentence)
  | cmp (a b : Lin)
  | neg (p : Formula)
  | both (p q : Formula)
  | exF (p : Formula)
  | exG (p : Formula)
namespace Formula
def reduce : Formula → Test Bool
  | .pure p => ofTree (compile p)
  | .cmp a b => less a b (.leaf true) (.leaf false)
  | .neg p => p.reduce.flip
  | .both p q => p.reduce.both q.reduce
  | .exF p => field p.reduce
  | .exG p => group p.reduce
end Formula
def slot (t : Term) : List Term → Nat
  | [] => 0
  | a::ts => if Tree.same t a then 0 else slot t ts + 1
def unit : Nat → Row
  | 0 => [1]
  | n+1 => 0 :: unit n
def Lin.row (ts : List Term) : Lin → Row
  | .zero => []
  | .var i => unit (ts.length+i)
  | .val a => unit (slot a ts)
  | .plus a b => sum (row ts a) (row ts b)
  | .scale n a => times n (row ts a)
def Test.polys : Test A → List Term
  | .leaf _ => []
  | .ask t f => t :: ((f .neg).polys ++ (f .zero).polys ++ (f .pos).polys)
  | .lt a y n => a.terms ++ y.polys ++ n.polys
inductive Menu (A : Type) where
  | leaf (a : A)
  | signAt (t : Term) (f : Sign → Menu A)
  | query (p : Row) (y n : Menu A)
namespace Menu
def run (s : Term → Sign) (c : Row → Bool) : Menu A → A
  | .leaf a => a
  | .signAt t f => run s c (f (s t))
  | .query p y n => if c p then run s c y else run s c n
def ofTest (ts : List Term) : Test A → Menu A
  | .leaf a => .leaf a
  | .ask t f => .signAt t fun s => ofTest ts (f s)
  | .lt a y n => .query (a.row ts) (ofTest ts y) (ofTest ts n)
end Menu
namespace Formula
open Menu
def observations (p : Formula) := p.reduce.polys
def menu (p : Formula) := ofTest p.observations p.reduce
end Formula
end EH26.Valued

namespace BM.Joint
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Valued
def prescribe (s : Term → Sign) : List Term → Nat → Formula
  | [], _ => .pure (.truth true)
  | t::ts, i => .both (.pure (require t (s t))) (.both
      (.neg (.cmp (.val t) (.var i))) (.both
      (.neg (.cmp (.var i) (.val t))) (prescribe s ts (i+1))))
def bindFields : Nat → Formula → Formula
  | 0, p => p
  | n+1, p => .exF (bindFields n p)
def common (n : Nat) (s : Term → Sign) (ts : List Term) :=
  bindFields n (prescribe s ts 0)
def constSign (t : Term) := Sign.ofInt (t.eval intOps (empty intOps))
def signsList : List Term → List (Term → Sign)
  | [] => [fun _ => .zero]
  | t::ts => (signsList ts).flatMap fun s =>
      [Sign.neg,.zero,.pos].map fun a x => if Tree.same x t then a else s x
end BM.Joint

namespace BM
variable {d k : Nat}
inductive Poly (k d : Nat) where
  | int (a : Int)
  | coord (row : Fin k) (col : Fin d)
  | add (p q : Poly k d)
  | mul (p q : Poly k d)
inductive Formula (k d : Nat) where
  | eq (p q : Poly k d)
  | lt (p q : Poly k d)
  | neg (p : Formula k d)
  | both (p q : Formula k d)
structure Predicate (d : Nat) where
  predArity : Nat
  body : Formula (predArity+1) d
structure Input where
  dim : Nat
  family : List (Predicate dim)
def Predicate.arity (p : Predicate d) := p.predArity + 1
end BM

namespace BM.Rational
variable {k d : Nat}
/-- Numerator and common positive integer denominator of a polynomial. -/
def Poly.clear : Poly k d → BM.Poly k d × Nat
  | .rat q => (.int q.num,q.den)
  | .coord i j => (.coord i j,1)
  | .add a b =>
    let (p,m) := a.clear
    let (q,n) := b.clear
    (.add (.mul p (.int n)) (.mul q (.int m)),m*n)
  | .mul a b =>
    let (p,m) := a.clear
    let (q,n) := b.clear
    (.mul p q,m*n)
def Poly.cross (a b : Poly k d) : BM.Poly k d :=
  .mul a.clear.1 (.int b.clear.2)
def Formula.clear : Formula k d → BM.Formula k d
  | .eq a b => .eq (a.cross b) (b.cross a)
  | .lt a b => .lt (a.cross b) (b.cross a)
  | .le a b => .neg (.lt (b.cross a) (a.cross b))
  | .neg p => .neg p.clear
  | .both p q => .both p.clear q.clear
  | .either p q => .neg (.both (.neg p.clear) (.neg q.clear))
def Predicate.clear (p : Predicate d) : BM.Predicate d := ⟨p.predArity,p.body.clear⟩
def Input.clear (a : Input) : BM.Input := ⟨a.dim,a.family.map Predicate.clear⟩
end BM.Rational

namespace BM.Directions
open EH26.Frame.Linear EH26.Valued EH26.Valued.Test EH26.Sweep.Scalar.Field
def form : Row → Nat → Lin
  | [], _ => .zero
  | a::as, i => .plus (.scale a (.var i)) (form as (i+1))
abbrev Constraint := List Row × Sign
def lex (s : Sign) : List Row → Test Bool
  | [] => .leaf (decide (s = .zero))
  | r::rs => .lt (form r 0) (.leaf (decide (s = .neg)))
      (less .zero (form r 0) (.leaf (decide (s = .pos))) (lex s rs))
def system : List Constraint → Test Bool
  | [] => .leaf true
  | (rs,s)::cs => both (lex s rs) (system cs)
def check (n : Nat) (cs : List Constraint) :=
  let t := groups n (system cs)
  Menu.run Joint.constSign (fun _ => false) (Menu.ofTest t.polys t)
end BM.Directions

namespace BM.Scale
open EH26.Frame.Linear EH26.Sweep.Scalar.Field
structure Test where
  common : Row
  each : List Row
  sign : Sign
  deriving DecidableEq
end BM.Scale

namespace BM
open EH26.Sweep.Scalar
variable {d k m : Nat}
def Poly.code (rows : List (Fin m)) : Poly k d → Term
  | .int a => .int a
  | .coord i j => match rows[i.val]? with
    | none => .int 0
    | some r => .var 0 r.val j.val
  | .add p q => .add (p.code rows) (q.code rows)
  | .mul p q => .mul (p.code rows) (q.code rows)
def Formula.code (rows : List (Fin m)) : Formula k d → Sentence
  | .eq p q => .equal (p.code rows) (q.code rows)
  | .lt p q => .less (p.code rows) (q.code rows)
  | .neg p => .neg (p.code rows)
  | .both p q => .both (p.code rows) (q.code rows)
end BM

namespace BM.Lift
open EH26.Frame EH26.Sweep.Scalar
variable {d k r : Nat}
abbrev Word (d : Nat) := List (Fin d)
abbrev Piece (k d : Nat) := Int × (Fin k → Word d)
def times (a b : Piece k d) : Piece k d :=
  (a.1*b.1,fun r => a.2 r ++ b.2 r)
def expand : Poly k d → List (Piece k d)
  | .int n => [(n,fun _ => [])]
  | .coord i j => [(1,fun r => if r = i then [j] else [])]
  | .add p q => expand p ++ expand q
  | .mul p q => (expand p).flatMap fun a => (expand q).map (times a)
def needed (p : Poly k d) :=
  (expand p).flatMap fun a => (List.finRange k).map a.2
def slot (w : Word d) : (ws : List (Word d)) → Fin (ws.length+1)
  | [] => 0
  | u::us => if w = u then 0 else (slot w us).succ
def entry (ws : List (Word d)) (j : Fin (ws.length+1)) := ws[j.val]?.getD []
def atoms : Formula k d → List (Poly k d)
  | .lt p q | .eq p q => [.add p (.mul (.int (-1)) q)]
  | .both p q => atoms p ++ atoms q
  | .neg p => atoms p
def basis (ps : List (Predicate d)) : List (Word d) :=
  ps.flatMap fun p => (atoms p.body).flatMap needed
def symbol (ws : List (Word d)) (p : Poly k d)
    (C : Fin r → Vec Term (ws.length+1)) (j : Fin k → Fin r) : Term :=
  (expand p).foldr (fun a z => .add
    (.mul (.int a.1) ((List.finRange k).foldr
      (fun i t => .mul (C (j i) (slot (a.2 i) ws)) t) (.int 1))) z) (.int 0)
abbrev KeyAt (k r : Nat) := Key (fun _ : Fin k => r)
end BM.Lift

namespace BM.Local
open EH26 EH26.Sweep.Scalar EH26.Valued BM.Lift
variable {d r : Nat}
def raiseTerm : Nat → Term → Term
  | 0, t => t
  | n+1, t => (raiseTerm n t).up
def varAt {n : Nat} (i : Fin n) := Term.var i.val 0 0
def all {A : Type} (xs : List A) (p : A → Valued.Formula) :=
  xs.foldr (fun i b => Valued.Formula.both (p i) b) (.pure (.truth true))
def positive (i : Fin r) : Valued.Formula :=
  .both (.pure (.less (.int 0) (varAt i)))
    (.both (.neg (.cmp (.val (varAt i)) (.var i.val)))
      (.neg (.cmp (.var i.val) (.val (varAt i)))))
def equation (ws : List (Word d)) (C : Fin r → Vec Term (ws.length+1))
    (j : Fin (ws.length+1)) : Valued.Formula :=
  .pure (.equal
    ((entry ws j).foldr (fun i t => .mul (raiseTerm r (varAt i)) t) (.int 1))
    ((List.finRange r).foldr (fun i t =>
      .add (.mul (varAt i) (raiseTerm r (raiseTerm d (C i j)))) t) (.int 0)))
def liftTest (ws : List (Word d)) (C : Fin r → Vec Term (ws.length+1)) : Valued.Formula :=
  Joint.bindFields d (Joint.bindFields r (.both
    (all (List.finRange r) positive)
    (all (List.finRange (ws.length+1)) (equation ws C))))
def slots (r d : Nat) := (List.finRange r).flatMap fun i =>
  (List.finRange d).map (fun j => (i,j))
def matrix (r d : Nat) (i : Fin r) (j : Fin d) : Term :=
  .var ((slots r d).idxOf (i,j)) 0 0
end BM.Local

namespace BM.Compile
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Frame EH26.Frame.Linear BM.Scale BM.Joint EH25.SweepOnline
open EH26.Valued (Menu unit slot)
variable {k c r d : Nat}
def diff (a b : Nat) := Linear.sum (unit a) (times (-1) (unit b))
def cheaper (a b : Nat) (u v : Fin k → Fin r) : Test :=
  ⟨diff a b, (List.finRange k).map (fun i => diff (u i).val (v i).val), .neg⟩
abbrev Literal := Row × Sign
def paths (s : Term → Sign) : Menu Bool → List (List Literal)
  | .leaf true => [[]]
  | .leaf false => []
  | .signAt t k => paths s (k (s t))
  | .query r y n => (paths s y).map ((r,.neg) :: ·) ++
      (paths s n).map ((r,.zero) :: ·) ++ (paths s n).map ((r,.pos) :: ·)
def globalAtom (q : Nat) (a : Literal) : Test := ⟨a.1.drop q,[],a.2⟩
def unaryAtom (q : Nat) (a : Literal) : Test := ⟨a.1.take q,[a.1.drop q],a.2⟩
abbrev Options := List Sign → List (List Test)
def combined (n : Nat) (p : EH26.Valued.Formula) (extra : List Term)
    (s : Term → Sign) (ps : List Test) (gs us : List Literal) :=
  let ts := p.observations ++ extra
  ps ++ gs.map (globalAtom (common n s ts).observations.length) ++
    us.map (unaryAtom p.observations.length)
def branches (n : Nat) (p : EH26.Valued.Formula) (extra : List Term)
    (opts : Options) (s : Term → Sign) :=
  let ts := p.observations ++ extra
  (opts (ts.map s)).flatMap fun ps =>
    (paths constSign (common n s ts).menu).flatMap fun gs =>
      (paths s p.menu).map fun us => combined n p extra s ps gs us
def generated (n : Nat) (p : EH26.Valued.Formula) (extra : List Term) (opts : Options) :=
  (signsList (p.observations ++ extra)).flatMap (branches n p extra opts)
open BM.Lift
def polyTerms (ws : List (Word d)) (p : Poly k d) (seed : KeyAt k r) :=
  (enumerate (List.finRange k) seed).map (symbol ws p (Local.matrix r _))
def keyEq (a b : KeyAt k r) := (List.finRange k).all (fun i => decide (a i = b i))
def candidates (js : List (KeyAt k r)) (s : Sign) (read : KeyAt k r → Sign)
    (idx : KeyAt k r → Nat) : List (List Test) :=
  (if s = .zero ∧ js.all (fun j => decide (read j = .zero)) then [[]] else []) ++
  (js.filter fun j => decide (read j ≠ .zero ∧ read j = s)).map fun j =>
    (js.filter fun a => !(keyEq a j) && decide (read a ≠ .zero)).map fun a =>
      cheaper (idx a) (idx j) a j
def poly (ws : List (Word d)) (p : Poly k d) (seed : KeyAt k r)
    (s : Sign) (ts : List Term) : Options :=
  let idx := fun j => slot (symbol ws p (Local.matrix r _) j) ts
  fun ss => candidates (enumerate (List.finRange k) seed) s
    (fun j => ss[idx j]?.getD .zero) idx
abbrev Label (c r : Nat) := Fin c ⊕ Fin r
abbrev Name (c r : Nat) := Fin c ⊕ (Fin r × Nat)
abbrev Table (c r : Nat) := (Label c r × Label c r × Ordering) → Bool
def label : Name c r → Label c r
  | .inl i => .inl i
  | .inr (j,_) => .inr j
def ord : Name c r → Name c r → Ordering
  | .inr (_,i), .inr (_,j) => compare i j
  | _,_ => .eq
def above (t : Table c r) (a b : Name c r) : Bool := t (label a,label b,ord a b)
def names (c r n : Nat) : List (Name c r) :=
  (List.finRange c).map Sum.inl ++
    (List.finRange r).flatMap fun j => (List.range n).map fun i => Sum.inr (j,i)
def addName (t : Table c r) (x : Name c r) : List (Name c r) → List (Name c r)
  | [] => [x]
  | y::ys => if above t x y then x::y::ys else if x = y then y::ys else y::addName t x ys
def sorted (t : Table c r) (n : Nat) := (names c r n).foldr (addName t) []
def labels (c r : Nat) : List (Label c r) :=
  (List.finRange c).map Sum.inl ++ (List.finRange r).map Sum.inr
def cells (c r : Nat) : List (Label c r × Label c r × Ordering) :=
  (labels c r).flatMap fun a => (labels c r).flatMap fun b =>
    [Ordering.lt,.eq,.gt].map fun k => (a,b,k)
def testOrder (t : Table c r) :=
  let e := names c r 3
  e.all fun a => e.all fun b => e.all fun z =>
    decide (above t a a = false ∧ (a = b ∨ above t a b ∨ above t b a) ∧
      (above t a b → above t b z → above t a z))
abbrev Cell (c r : Nat) := Label c r × Label c r × Ordering
def number : Label c r → Nat
  | .inl i => i.val
  | .inr i => c + i.val
def keep : Cell c r → Bool
  | (a,b,.eq) => decide (number a < number b)
  | (.inr _,.inr _,.lt) => true
  | _ => false
def swapCell : Cell c r → Cell c r
  | (a,b,o) => (b,a,o.swap)
def readTable (t : Table c r) : Table c r := fun x =>
  if keep x then t x else if keep (swapCell x) then !t (swapCell x) else false
def reduced (c r : Nat) : List (Table c r) :=
  (maps [true,false] ((cells c r).filter keep)).map readTable
abbrev Slot (c r : Nat) := (Fin c × Nat) ⊕ (Fin c × Nat) ⊕ (Fin r × Nat)
local instance (priority := high) slotBEq : BEq (Slot c r) := instBEqOfDecidableEq
def yKeys (r d : Nat) (i : Fin c) : List (Slot c r) :=
  (List.range d).map fun j => .inl (i,j)
def bKeys (r k : Nat) (i : Fin c) : List (Slot c r) :=
  (List.range k).map fun j => .inr (.inl (i,j))
def wKeys (c k : Nat) (i : Fin r) : List (Slot c r) :=
  (List.range k).map fun j => .inr (.inr (i,j))
def keys (c r d k : Nat) :=
  (List.finRange c).flatMap (yKeys r d) ++
  (List.finRange c).flatMap (bKeys r k) ++
  (List.finRange r).flatMap (wKeys c k)
def row {A : Type} [BEq A] (ks : List A) : List A → Row → Row
  | _, [] => []
  | [], _ => []
  | a::as, i::is => sum (times i (unit (ks.idxOf a))) (row ks as is)
def offset (ks l : List (Slot c r)) : List Row → Row
  | [] => []
  | r::rs => sum (row ks l r) (offset ks l rs)
def coeffRow (d k : Nat) (p : Test) : Name c r → Row
  | .inl i => sum (row (keys c r d k) (yKeys r d i) p.common)
      (offset (keys c r d k) (bKeys r k i) p.each)
  | .inr (j,i) => row (keys c r d k) (wKeys c k j) (p.each[i]?.getD [])
def constraints (t : Table c r) (d k : Nat) (ps : List Test) : List Directions.Constraint :=
  ps.map fun p => ((sorted t p.each.length).map (coeffRow d k p), p.sign)
def check (c r d k : Nat) (ps : List Test) : Bool :=
  (reduced c r).any fun t => testOrder t &&
    Directions.check (keys c r d k).length (constraints t d k ps)
def search (d k : Nat) (ps : List Test) :=
  (List.range (ps.length+1)).any fun c =>
    (List.range ((ps.flatMap Test.each).length+1)).any fun r => check c r d k ps
def run (n k : Nat) (p : EH26.Valued.Formula) (extra : List Term) (opts : Options) :=
  (generated n p extra opts).any (search (p.observations ++ extra).length k)
def conjoin (p q : Options) : Options :=
  fun ss => (p ss).flatMap fun xs => (q ss).map fun ys => xs ++ ys
def disjoin (p q : Options) : Options := fun ss => p ss ++ q ss
def every {A : Type} (xs : List A) (o : A → Options) : Options :=
  xs.foldr (fun x rest => conjoin (o x) rest) (fun _ => [[]])
def bySign (o : Sign → Options) (target : Sign) (b : Bool) : Options :=
  fun ss => ([Sign.neg,.zero,.pos].filter (fun s => decide (s = target) == b)).flatMap
    (fun s => o s ss)
def difference (p q : Poly k d) : Poly k d := .add p (.mul (.int (-1)) q)
def formula (o : Poly k d → Sign → Options) : Formula k d → Bool → Options
  | .eq p q, b => bySign (o (difference p q)) .zero b
  | .lt p q, b => bySign (o (difference p q)) .neg b
  | .neg p, b => formula o p (!b)
  | .both p q, true => conjoin (formula o p true) (formula o q true)
  | .both p q, false => disjoin (formula o p false) (formula o q false)
end BM.Compile

namespace BM.Program
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field BM.Compile BM.Lift BM.Joint
variable {k : Nat}
def seed (n k : Nat) : KeyAt k (n+1) := fun _ => 0
def localTest (a : Input) (n : Nat) :=
  Local.liftTest (basis a.family) (Local.matrix (n+1) _)
def count (a : Input) (n : Nat) :=
  (Local.slots (n+1) ((basis a.family).length+1)).length
def extra (a : Input) (n : Nat) :=
  a.family.flatMap fun p => (atoms p.body).flatMap fun q =>
    polyTerms (basis a.family) q (seed n p.arity)
def terms (a : Input) (n : Nat) := (localTest a n).observations ++ extra a n
def alternatives (a : Input) (n : Nat) (q : Poly k a.dim) (s : Sign) :=
  poly (basis a.family) q (seed n k) s (terms a n)
def options (a : Input) (n : Nat) :=
  every a.family fun p => formula (alternatives a n) p.body false
def runAt (a : Input) (n : Nat) :=
  run (count a n) (n+1) (localTest a n) (extra a n) (options a n)
def counterexamples (a : Input) :=
  (List.range ((basis a.family).length+1)).any (runAt a)
end BM.Program

namespace BM
def Input.constantTest (a : Input) :=
  EH26.Sweep.Scalar.Field.check <| .ex 1 a.dim <|
    EH26.Sweep.Scalar.Sentence.all a.family fun p =>
      .neg (p.body.code (List.replicate p.arity (0 : Fin 1)))
/-- A terminating finite search. The valued field occurs only in its proof. -/
def decideES (a : Input) : Bool := !Program.counterexamples a
/-- Question 2 with rational coefficients. Use the shorter constant
sequence criterion in dimension zero and for all-unary inputs. -/
def Rational.decideES (a : Rational.Input) : Bool :=
  let x := a.clear
  if x.dim == 0 || x.family.all (fun p => p.arity == 1) then
    !x.constantTest
  else BM.decideES x
end BM

namespace BM.Rational

/-- Question 2. The algorithm answers yes exactly for Erdős–Szekeres families. -/
theorem decidability (a : Input) : decideES a = true ↔ a.erdosSzekeres := by sorry

end BM.Rational
