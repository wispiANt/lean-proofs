module

public import EH26.ValuedRoots

/-! Every linear test has a fixed free-group offset and a piecewise
nonzero ratio. The two extra scalar slots inserted by shift are reserved
for evaluating this ratio at a varying scale. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Variation
open Trajectory
abbrev Pair := Term × Term

def unit : Pair := (.int 1,.int 1)
def prod (p q : Pair) : Pair := (.mul p.1 q.1,.mul p.2 q.2)

def pow (p : Pair) : Nat → Pair
  | 0 => unit
  | n+1 => prod (pow p n) p

def scale (p : Pair) : Int → Pair
  | .ofNat n => pow p n
  | .negSucc n => (pow p (n+1)).swap

def ratio : Lin → Tree Pair
  | .zero | .var _ => .leaf unit
  | .val a => .ask (a) fun s =>
    if s = .zero then .leaf unit else .leaf (a,.int 1)
  | .plus a b => (ratio a).bind fun p => (ratio b).bind fun q => .leaf (prod p q)
  | .scale n a => (ratio a).bind fun p => .leaf (scale p n)

def offset (u : Nat → G) : Lin → G
  | .zero | .val _ => 0
  | .var i => u i
  | .plus a b => offset u a + offset u b
  | .scale n a => n • offset u a

def Realizes (v : Valuation F G) (e : Env F) (p : Pair) (g : G) :=
  p.1.eval (ops F) e ≠ 0 ∧ p.2.eval (ops F) e ≠ 0 ∧
    v.val (p.1.eval (ops F) e) - v.val (p.2.eval (ops F) e) = g

variable {e f : Env F} {p q : Pair} {a b : G}

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Realizes.unit : Realizes v e unit 0 := by
  simp only [Realizes,Variation.unit,Term.eval,ops,Lean.Grind.Ring.intCast_one]
  exact ⟨Lean.Grind.Field.zero_ne_one.symm,Lean.Grind.Field.zero_ne_one.symm,by grind⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Realizes.prod (k : Realizes v e p a) (l : Realizes v e q b) :
    Realizes v e (prod p q) (a+b) := by
  have h : (ops F).mul = (· * ·) := rfl
  simp only [Realizes,Variation.prod,Term.eval,h]
  refine ⟨fun z => l.1 ((Lean.Grind.Field.of_mul_eq_zero z).resolve_left k.1),
    fun z => l.2.1 ((Lean.Grind.Field.of_mul_eq_zero z).resolve_left k.2.1),?_⟩
  rw [v.mul k.1 l.1,v.mul k.2.1 l.2.1,← k.2.2,← l.2.2]
  grind

theorem Realizes.pow (k : Realizes v e p a) (n : Nat) :
    Realizes v e (pow p n) (n • a) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul]; exact unit
  | succ n ih => rw [NatModule.add_one_nsmul]; exact ih.prod k

theorem Realizes.scale (k : Realizes v e p a) (n : Int) :
    Realizes v e (scale p n) (n • a) := by
  cases n with
  | ofNat n =>
    change Realizes v e (Variation.pow p n) ((n:Int) • a)
    rw [IntModule.zsmul_natCast_eq_nsmul]; exact k.pow n
  | negSucc n =>
    change Realizes v e (Variation.pow p (n+1)).swap (-((n+1:Nat):Int) • a)
    rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    obtain ⟨m,t,w⟩ := k.pow (n+1)
    exact ⟨t,m,by simp only [Prod.fst_swap,Prod.snd_swap]; grind⟩

theorem ratio_eq (v : Valuation F G) (e : Env F) (u : Nat → G) (l : Lin) :
    Realizes v e (Tree.run (ringOps F).toGround e (ratio l))
      (l.eval v e u - offset u l) := by
  induction l with
  | zero | var =>
    rw [Lin.eval,offset,AddCommGroup.sub_self]
    exact .unit
  | val t =>
    rw [ratio,Tree.run_ask,Lin.eval,offset,show ∀ z : G, z - 0 = z by intro z; grind]
    change Realizes _ _ (Tree.run _ _ (if sign _ = _ then _ else _)) _
    split
    · rename_i z
      rw [value,if_pos ((sign_zero _).mp z)]
      exact .unit
    · rename_i z
      have n := mt (sign_zero _).mpr z
      simp only [Tree.run_leaf,Realizes,Term.eval,
        show (ops F).int 1 = 1 from Lean.Grind.Ring.intCast_one,v.one,value,if_neg n]
      exact ⟨n,Lean.Grind.Field.zero_ne_one.symm,by grind⟩
  | plus a b ha hb =>
    rw [ratio,Tree.run_bind,Tree.run_bind,Tree.run_leaf,Lin.eval,offset,
      show a.eval v e u + b.eval v e u - (offset u a + offset u b) =
        (a.eval v e u - offset u a) + (b.eval v e u - offset u b) by grind]
    exact ha.prod hb
  | scale n a ha =>
    rw [ratio,Tree.run_bind,Tree.run_leaf,Lin.eval,offset,← IntModule.zsmul_sub]
    exact ha.scale n

end Variation
end EH26.Valued
