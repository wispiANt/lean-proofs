module

public import EH26.FieldMoments

/-! Whole-line sign determination. Drop the identically zero inputs
after specialization. For the product P of the others, sample the roots
of P P' and the two signs at infinity. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field
open Poly Tree
namespace Line

variable {F : Type} {o : Ops F} (g : Ground o) (e : Env F)

def orient (left : Bool) (n : Nat) (s : Sign) : Sign :=
  if left && n%2 = 1 then s.flip else s

/-- Leading sign after stripping vanished coefficients. Input descending. -/
def lead (g : Ground o) (left : Bool) : List F → Sign
  | [] => .zero
  | a::p => if g.sgn a = .zero then lead g left p else orient left p.length (g.sgn a)

def see (left : Bool) : List Term → Tree Sign
  | [] => .leaf .zero
  | a::p => branch a fun s => if s = .zero then see left p else .leaf (orient left p.length s)

theorem see_eq (left : Bool) (p : List Term) :
    run g e (see left p) = lead g left (spec o e p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [see,run_branch,spec_cons,lead,spec_length]
    split <;> simp [ih]

def product (g : Ground o) : Tests F → List F
  | [] => [o.int 1]
  | (p,_)::c =>
    if lead g false p.reverse = .zero then product g c else mul o p (product g c)

def build : Tests Term → Tree (List Term)
  | [] => .leaf [.int 1]
  | (p,_)::c =>
    (see false p.reverse).bind fun s =>
      if s = .zero then build c else
        (build c).bind fun q => .leaf (mul symbolic p q)

theorem build_eq (c : Tests Term) :
    spec o e (run g e (build c)) = product g (specialize o e c) := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    rcases t with ⟨p,s⟩
    rw [build,run_bind,see_eq,spec_rev,specialize_cons,product]
    split <;> simp [spec_mul g,ih]

def AtEnd (g : Ground o) (left : Bool) (c : Tests F) : Prop :=
  ∀ t ∈ c, lead g left t.1.reverse = t.2

def atEnd (left : Bool) : Tests Term → Tree Bool
  | [] => .leaf true
  | (p,s)::c =>
    (see left p.reverse).bind fun t => if t = s then atEnd left c else .leaf false

theorem atEnd_iff (left : Bool) (c : Tests Term) :
    run g e (atEnd left c) = true ↔ AtEnd g left (specialize o e c) := by
  induction c with
  | nil => simp [atEnd,AtEnd,specialize]
  | cons t c ih =>
    rcases t with ⟨p,s⟩
    rw [atEnd,run_bind,see_eq,spec_rev,specialize_cons]
    split <;> simp_all [AtEnd]

def sample (o : Ops F) (p : List F) := mul o p (deriv o p)

/-- The remaining geometric identity is the univariate sampling theorem
for ordered real closed fields. Neither sample locations nor even a
decision of equality in F are used by the algorithm. -/
structure Laws {F : Type} (o : Ops F) extends toMoments : Moments.Laws o where
  divide : ∀ a b, a ≠ o.int 0 → ∃ x, o.mul x a = b
  line : ∀ c : Tests F, (∃ x, Meets toGround x c) ↔
    AtEnd toGround false c ∨ AtEnd toGround true c ∨
      ∃ x ∈ roots (sample o (product toGround c)), Meets toGround x c

def general (c : Tests Term) : Tree Bool :=
  (atEnd false c).bind fun b => if b then .leaf true else
  (atEnd true c).bind fun d => if d then .leaf true else
  (build c).bind fun p => Moments.positive (sample symbolic p) c

theorem general_iff (h : Laws o) (c : Tests Term) :
    run h.toGround e (general c) = true ↔ ∃ x, Meets h.toGround x (specialize o e c) := by
  rw [h.line,← atEnd_iff,← atEnd_iff,general,run_bind]
  split
  · simp_all
  rw [run_bind]
  split
  · simp_all
  rw [run_bind,Moments.positive_iff h.toMoments]
  simp_all [sample,spec_mul h.toGround,spec_deriv h.toGround,build_eq]

/-- A common base case. For a single affine constraint, the only
exception to surjectivity is a vanishing slope. -/
def affine (a b : Term) (s : Sign) : Tree Bool :=
  branch a fun t => if t = .zero then
    branch b fun u => .leaf (decide (u = s))
  else .leaf true

theorem affine_iff (h : Laws o) (a b : Term) (s : Sign) :
    run h.toGround e (affine a b s) = true ↔
      ∃ x, Meets h.toGround x (specialize o e [([b,a],s)]) := by
  simp only [affine,run_branch,specialize_cons,spec_cons,spec_nil,meets_cons,
    Poly.eval,h.mul_zero,h.add_zero]
  have hn : ∀ x, Meets h.toGround x (specialize o e []) := by simp [Meets,specialize]
  split
  · rename_i ha
    simp [(h.toGround.sgn_zero _).mp ha,h.mul_zero,h.add_zero,hn]
    exact ⟨fun hs => ⟨o.int 0,hs⟩,fun ⟨_,hs⟩ => hs⟩
  · rename_i ha
    have ha' : a.eval o e ≠ o.int 0 := fun he => ha ((h.toGround.sgn_zero _).mpr he)
    obtain ⟨x,hx⟩ := h.divide _ (o.add (o.int s.val) (o.mul (o.int (-1)) (b.eval o e))) ha'
    refine ⟨fun _ => ⟨x,?_,hn _⟩,fun _ => rfl⟩
    rw [hx,h.toRing.add_comm, h.toRing.add_assoc, h.toRing.add_comm (o.mul _ _),
        h.toRing.sub_self,h.add_zero,h.sign]
    cases s <;> rfl

def check (c : Tests Term) : Tree Bool :=
  match c with
  | [([b,a],s)] => affine a b s
  | c => general c

theorem check_iff (h : Laws o) (c : Tests Term) :
    run h.toGround e (check c) = true ↔ ∃ x, Meets h.toGround x (specialize o e c) := by
  unfold check
  split
  · exact affine_iff e h _ _ _
  · exact general_iff e h _

end Line
end EH26.Sweep.Scalar.Field
