module

public import EH26.Cert50Answered
public import EH26.Option50Marks
public import EH26.Option50String

/-! Coordinate columns in the two aligned copies. Earlier columns are
corrected back to their original values by the correction identity. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable {V : Type} [Lean.Grind.Field V] [LT V] [LE V] [LawfulOrderLT V]
  [IsLinearOrder V] [Lean.Grind.OrderedRing V]

open Cert50 Natural
variable (D : Ready P) (f : Map P.N.F K)

def weights (x : Index) (a : B) := values (Natural.value K) (coords D f a x)
def localU (x : Index) := weights D f (D.blocks.plan.visit x) (P.N.r.color x)
def earlierU (ps : List Index) := ps.reverse.flatMap (fun x => vector (localU D f x))
def optionU (i : Index) (b : B) := weights D f (D.blocks.plan.alt i b) b

theorem map_inv (g : Map K V) (x : K) : g.map x⁻¹ = (g.map x)⁻¹ := by
  by_cases z : x = 0
  · rw [z,Lean.Grind.Field.inv_zero,Review49.map_zero,Lean.Grind.Field.inv_zero]
  have e : g.map x⁻¹ * g.map x = 1 := by
    rw [← show g.map (x⁻¹*x) = g.map x⁻¹ * g.map x from g.mul x⁻¹ x,Lean.Grind.Field.inv_mul_cancel z]
    exact (Basis49.mapped g).one
  have t := congrArg (· * (g.map x)⁻¹) e
  rwa [Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel
    ((Basis49.mapped_nz g).mpr z),Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.one_mul] at t

theorem map_weight (g : Map K V) (x : K) :
    (Cert50.embedded g).apply (val x) = val (g.map x) := by
  by_cases z : x = 0
  · rw [z,Review49.map_zero]
    have t (E : Type) [Lean.Grind.Field E] [LT E] [LE E] [LawfulOrderLT E] [IsLinearOrder E]
        [Lean.Grind.OrderedRing E] : val (0:E) = 0 := by
      simp [Natural.val,Lean.Grind.AddCommGroup.neg_zero,Lean.Grind.Preorder.lt_irrefl]
    rw [t,t,(Cert50.embedded g).zero]
  exact Cert50.lift_val g z

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V] in
theorem map_numerator (g : Map K V) (x : Index) (a : B) (r : Fin (P.layout.dim a)) :
    let num := fun (E : Type) [Lean.Grind.Field E] [LT E] (j : Map P.N.F E) =>
      applyMat (P.layout.readD a (table D j)) (P.layout.vector (rows P j) x) r
    g.map (num K f) = num V (chainMap f g) := by
  intro num
  have t := g.term (env (transport f P.N.r []) (List.ofFn (table D f)) [x]) (P.layout.U a 0 r)
  have e : (List.ofFn (table D f)).map g.map = List.ofFn (table D (chainMap f g)) := by
    apply List.ext_getElem <;> simp [table,chainMap]
  rw [map_env,e] at t
  exact (congrArg g.map (P.layout.U_ok a (rows P f) (table D f) P.N.r.goals [x] 0 x rfl r).symm).trans
    (t.symm.trans (P.layout.U_ok a (rows P (chainMap f g)) (table D (chainMap f g))
      P.N.r.goals [x] 0 x rfl r))

theorem map_coords (g : Map K V) (x : Index) (a : B) (r : Fin (P.layout.dim a)) :
    g.map (coords D f a x r) = coords D (chainMap f g) a x r := by
  unfold coords readD
  rw [divide_eval,divide_eval,show ∀ u v, g.map (u*v) = g.map u * g.map v from g.mul,map_inv]
  unfold divisors
  rw [map_numerator D f g _ a r,map_numerator D f g x a r]

theorem map_vector (g : Map K V) (x : Index) (a : B) :
    (vector (weights D f x a)).map (Cert50.embedded g).apply =
    vector (weights D (chainMap f g) x a) := by
  rw [vector,vector,List.map_map]
  apply List.map_congr_left
  intro r _
  exact (map_weight g _).trans (congrArg val (map_coords D f g x a r))

namespace Comparison
variable {D f} {L R xs ys : List Index} {i : Index} {b : B}
  {φ : Map P.N.F K} {g h : Map K V} (m : Comparison D L R xs ys i b f φ g h)
include m

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V] in
theorem raw {x y : Index}
    (a : (x,y) ∈ (expanded D L R xs (altered D i b)).zip (expanded D L R ys D.blocks.plan.visit)) :
    P.layout.vector (rows P (chainMap φ g)) x = P.layout.vector (rows P (chainMap f h)) y := by
  have u : (rows P (chainMap φ g)).X x = (rows P (chainMap f h)).X y :=
    funext (m.paired.X _ _ a)
  have w : (rows P (chainMap φ g)).Z x = (rows P (chainMap f h)).Z y :=
    funext (m.paired.Z _ _ a)
  funext j
  simp only [Seed48.Layout.vector,u,w]

theorem weights_eq (refs : ∀ a, D.blocks.plan.ref a ∈ L)
    {x y : Index} (z : (x,y) ∈ xs.zip ys) (a : B) :
    (vector (weights D φ (altered D i b x) a)).map (Cert50.embedded g).apply =
      (vector (weights D f (D.blocks.plan.visit y) a)).map (Cert50.embedded h).apply := by
  have lp : (Profile50.blocks D xs).length = (Profile50.blocks D ys).length :=
    by simpa using congrArg List.length (Profile50.blocks_color D m.len)
  have ref := m.raw (x:=D.blocks.plan.ref a) (y:=D.blocks.plan.ref a) (by
    rw [past_zip D m.len,Profile50.past,Profile50.past,List.zip_append (by simp [lp]),
      List.zip_append rfl]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (Profile50.diag (refs a)))))
  have u := m.raw (x:=altered D i b x) (y:=D.blocks.plan.visit y) (by
    rw [past_zip D m.len]
    exact List.mem_append_right _ (List.mem_append_left _ (Profile50.zipMap _ _ z)))
  rw [map_vector,map_vector]
  unfold weights coords readD divisors
  rw [u,ref,m.paired.matrix]

theorem old_eq (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (refs : ∀ a, D.blocks.plan.ref a ∈ L)
    {x y : Index} (z : (x,y) ∈ xs.zip ys) (lt : x < i) (eq : P.N.r.color x = P.N.r.color y) :
    (vector (localU D f x)).map (Cert50.embedded g).apply =
      (vector (localU D f y)).map (Cert50.embedded h).apply := by
  let t : String D i (P.N.r.color x) :=
    ⟨_,past.visit D lt,D.blocks.plan.label x⟩
  have e := (preserve _ (onString D f ivK t).2 (m.shift.protects ivK t)).2
  rw [m.shift.action ivK t] at e
  have w := m.weights_eq refs z (P.N.r.color x)
  have a : altered D i b x = D.blocks.plan.visit x := by
    rw [altered,if_neg (Lean.Grind.Preorder.ne_of_lt lt)]; rfl
  rw [a] at w
  unfold localU
  rw [← eq]
  rw [show weights D f (D.blocks.plan.visit x) (P.N.r.color x) =
    weights D φ (D.blocks.plan.visit x) (P.N.r.color x) from e.symm]
  exact w

end Comparison

end EH26.Frame.Option50
