module

public import EH26.Coeff50
public import EH26.Option50Values
public import EH26.Profile50Packet

/-! The common list may contain every polynomial in the normalized
inverse entries and all basis representatives. Its value at an option
uses that option's parameters. The fixed basis supports do not move. -/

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

open scoped Classical
open Move49 Natural Cert50
abbrev Polys (P : Placed s l c v iv J deg) :=
  List (Env (Coeff50.Entry P.layout) × Term)

def poly (D : Ready P) (a : Env (Coeff50.Entry P.layout) × Term) :=
  a.2.eval (ops P.N.F) (Coeff50.entries D.blocks.plan.ref a.1 P.N.r D.a)

def slots (D : Ready P) (ps : Polys P) :=
  D.V.es.map (Expr.apply P.N.vs) ++ ps.map (poly D)

def qValues (D : Ready P) (ps : Polys P) (f : Map P.N.F K) :=
  (slots D ps).map (fun z => val (f.map z))

theorem ref_mem (D : Ready P) (samples : List Index) (a : B) :
    D.blocks.plan.ref a ∈ Profile50.left D samples :=
  Profile50.tidy_mem.mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨a,P.N.good.full a,rfl⟩)))

section
omit [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V]

theorem context_eq {α β : Map P.N.F V} {s : Support}
    (base : ∀ i j, α.map (P.N.r.base i j) = β.map (P.N.r.base i j))
    (hx : ∀ i ∈ positions s, ∀ k, α.map (P.N.r.X i k) = β.map (P.N.r.X i k))
    (hz : ∀ i ∈ s.zs, ∀ k, α.map (P.N.r.Z i k) = β.map (P.N.r.Z i k)) :
    α.env (ctx P.N.r s) = β.env (ctx P.N.r s) := by
  have zero : α.map 0 = β.map 0 := (Review49.map_zero _).trans (Review49.map_zero _).symm
  funext d i j
  simp only [Field.Embedding.env,ctx,Data.ctx,data]
  match d with
  | 0 | 1 | _+6 => exact zero
  | 2 => exact base i j
  | 3 | 4 | 5 =>
    simp only [Data.rows]
    split
    all_goals first
      | exact zero
      | exact hx _ (List.mem_append_left _ (List.mem_of_getElem? (by assumption))) _
      | exact hx _ (List.mem_append_right _ (List.mem_of_getElem? (by assumption))) _
      | exact hz _ (List.mem_of_getElem? (by assumption)) _

theorem basis_left (D : Ready P) (samples : List Index)
    {x : Index} (m : x ∈ positions D.V.s) (e : D.V.start x) :
    x ∈ Profile50.left D samples :=
  Profile50.tidy_mem.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨m,decide_eq_true e⟩))

theorem eval_eq {α β : Map P.N.F V}
    (pointEq : point P α = point P β) (e : Expr P.N.F)
    (coeff : ∀ x ∈ e.coeffs, α.map x = β.map x) :
    α.map (e.apply P.N.vs) = β.map (e.apply P.N.vs) := by
  induction e with
  | coeff x => exact coeff x (.head _)
  | coord n =>
    have a (j : Map P.N.F V) :
        j.map ((Expr.coord n).apply P.N.vs) = (point P j)[n]?.getD 0 := by
      rw [Expr.apply,point,List.getElem?_map]
      cases P.N.vs[n]? with
      | none => exact Review49.map_zero j
      | some => rfl
    rw [a,a,pointEq]
  | add _ _ u w =>
    rw [Expr.apply,show ∀ x y, α.map (x+y) = α.map x + α.map y from α.add,
      show ∀ x y, β.map (x+y) = β.map x + β.map y from β.add,
      u (fun _ h => coeff _ (List.mem_append_left _ h)),
      w (fun _ h => coeff _ (List.mem_append_right _ h))]
  | mul _ _ u w =>
    rw [Expr.apply,show ∀ x y, α.map (x*y) = α.map x * α.map y from α.mul,
      show ∀ x y, β.map (x*y) = β.map x * β.map y from β.mul,
      u (fun _ h => coeff _ (List.mem_append_left _ h)),
      w (fun _ h => coeff _ (List.mem_append_right _ h))]

end

theorem basis_coeff (D : Ready P) (ivV : EH26.Sweep.Scalar.Field.Uni.P.IVT V)
    {α β : Map P.N.F V} (same : α.env (ctx P.N.r D.V.s) = β.env (ctx P.N.r D.V.s))
    {z : P.N.F} (m : z ∈ D.V.es.flatMap Expr.coeffs) : α.map z = β.map z := by
  obtain ⟨p,h⟩ := D.V.defs z m
  have named (f : Map P.N.F V) :
      Fiber.Unique p (f.env (ctx P.N.r D.V.s)) (f.map z) := by
    exact (Fiber.unique_ok _ _ _).mp ((map_test P.N.iv ivV f (ctx P.N.r D.V.s)
      [z] (Fiber.uniqueTest p)).mpr ((Fiber.unique_ok _ _ _).mpr h))
  have a := named α
  rw [same] at a
  exact (named β _).mp ((a _).mpr rfl)

namespace Comparison
variable {D : Ready P} {samples xs ys : List Index} {i : Index} {b : B}
  {f φ : Map P.N.F K} {g h : Map K V}
  (m : Comparison D (Profile50.left D samples) (Profile50.right D) xs ys i b f φ g h)
include m

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V] in
theorem left_pair {x : Index} (a : x ∈ Profile50.left D samples) :
    (x,x) ∈ (expanded D (Profile50.left D samples) (Profile50.right D) xs (altered D i b)).zip
      (expanded D (Profile50.left D samples) (Profile50.right D) ys D.blocks.plan.visit) := by
  have lp : (Profile50.blocks D xs).length = (Profile50.blocks D ys).length :=
    by simpa using congrArg List.length (Profile50.blocks_color D m.len)
  rw [past_zip D m.len,Profile50.past,Profile50.past,List.zip_append (by simp [lp]),
    List.zip_append rfl]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (Profile50.diag a)))

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V] in
theorem basis :
    (chainMap φ g).env (ctx P.N.r D.V.s) = (chainMap f h).env (ctx P.N.r D.V.s) := by
  apply context_eq m.paired.base
  · intro x hx
    rcases D.V.avoid _ hx with a|a
    · exact m.paired.X _ _ (m.left_pair (basis_left D samples hx a))
    have r : x ∈ Profile50.right D :=
      Profile50.tidy_mem.mpr (List.mem_filter.mpr ⟨hx,decide_eq_true a⟩)
    exact m.paired.X _ _ (by rw [past_zip D m.len]
                             exact List.mem_append_right _ (List.mem_append_right _ (Profile50.diag r)))
  exact fun x hx => m.paired.Z _ _ (m.left_pair
    (basis_left D samples (List.mem_append_right _ hx) (D.V.guard _ hx)))

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V] in
theorem coeff (a : Env (Coeff50.Entry P.layout) × Term) :
    (chainMap φ g).map (poly D a) = (chainMap f h).map (poly D a) := by
  have named (j : Map P.N.F V) (e : Coeff50.Entry P.layout) :
      j.map (e.get D.blocks.plan.ref P.N.r D.a) =
        writeC D j e.b e.i e.j := by
    obtain ⟨k,u⟩ := List.getElem?_of_mem (l.allB e.b)
    rw [← Coeff50.named _ l.new e _ _ k u,← j.term,map_env]
    have eq : (List.ofFn D.a).map j.map = List.ofFn (table D j) := by
      apply List.ext_getElem <;> simp [table]
    rw [eq]
    exact Coeff50.named _ l.new e _ _ k u
  unfold poly
  rw [← (chainMap φ g).term,← (chainMap f h).term]
  apply congrArg (a.2.eval _)
  funext d u k
  simp only [Field.Embedding.env,Coeff50.entries,named]
  unfold writeC divisors
  rw [m.paired.matrix,m.raw (m.left_pair (ref_mem D samples _))]

theorem q (ivV : EH26.Sweep.Scalar.Field.Uni.P.IVT V) (ps : Polys P) :
    (qValues D ps φ).map (Cert50.embedded g).apply =
    (qValues D ps f).map (Cert50.embedded h).apply := by
  rw [qValues,qValues,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply,map_weight]
  apply congrArg val
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨e,u,rfl⟩ := List.mem_map.mp hz
    exact eval_eq (P:=P) m.paired.params e (fun x hx =>
      basis_coeff D ivV m.basis (List.mem_flatMap.mpr ⟨e,u,hx⟩))
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
  exact m.coeff e

end Comparison

end EH26.Frame.Option50
