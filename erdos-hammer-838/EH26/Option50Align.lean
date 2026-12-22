module

public import EH26.Option50Table
public import EH26.Profile50Words

/-! For each pair of selections, align two copies of the field
in a further extension. This is only used to prove identities of types
in the original option field. -/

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

section
omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V]

def chainMap {E : Type} [Lean.Grind.Field E] [LT E] (f : Map E K) (g : Map K V) : Map E V where
  map x := g.map (f.map x)
  int n := by rw [f.int,g.int]
  add x y := by rw [f.add,g.add]
  mul x y := by rw [f.mul,g.mul]
  lt x y := (g.lt _ _).trans (f.lt x y)
  eq x y := (g.eq _ _).trans (f.eq x y)

theorem compareEnv {e f : Env K} (same : Same e f) :
    ∃ U : Ultra (Diagrams K), ∃ g : Map K (U.Power K), g.env e = (diagonal U).env f := by
  let r (x y : K) := ∃ t : Term, t.eval (ops K) e = x ∧ t.eval (ops K) f = y
  have h : Elementary r := by
    intro xs rel a b ok p
    apply Profile50.finite_subst same
    intro d i k _
    rcases ok d i k with ⟨m,n⟩|z
    · exact ⟨.int 0,Subst.zero.trans m.symm,Subst.zero.trans n.symm⟩
    exact rel _ z
  obtain ⟨U,u⟩ := common K
  obtain ⟨g,m⟩ := u _ h
  exact ⟨U,g,funext fun d => funext fun i => funext fun k =>
    m _ _ ⟨.var d i k,rfl,rfl⟩⟩

end

structure Align (D : Ready P) (us vs : List Index) (α β : Map P.N.F V) : Prop where
  base : ∀ a k, α.map (P.N.r.base a k) = β.map (P.N.r.base a k)
  params : point P α = point P β
  matrix : table D α = table D β
  X : ∀ x y, (x,y) ∈ us.zip vs → ∀ k, α.map (P.N.r.X x k) = β.map (P.N.r.X y k)
  Z : ∀ x y, (x,y) ∈ us.zip vs → ∀ k, α.map (P.N.r.Z x k) = β.map (P.N.r.Z y k)

theorem align (D : Ready P) (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (φ f : Map P.N.F K) {us vs : List Index} (x : Increasing us) (y : Increasing vs)
    (eq : us.map P.N.r.color = vs.map P.N.r.color) :
    ∃ U : Ultra (Diagrams K), ∃ g : Map K (U.Power K),
      Align D us vs (chainMap φ g) (chainMap f (diagonal U)) := by
  have same : Same (φ.env (env P.N.r P.N.vs us)) (f.env (env P.N.r P.N.vs vs)) := by
    intro p
    have n := (EH26.Sweep.Scalar.Field.Uni.P.library P.N.iv).laws
    have k := (EH26.Sweep.Scalar.Field.Uni.P.library ivK).laws
    rw [φ.holds_iff _ n k,f.holds_iff _ n k]
    exact P.N.good.same us vs x y eq p
  obtain ⟨U,g,m⟩ := compareEnv same
  let α := chainMap φ g
  let β := chainMap f (diagonal U)
  have a : α.env (env P.N.r P.N.vs us) = β.env (env P.N.r P.N.vs vs) := m
  have val (d i j : Nat) := congrFun (congrFun (congrFun a d) i) j
  have b (i j : Nat) : α.map (P.N.r.base i j) = β.map (P.N.r.base i j) := val 3 i j
  have e : point P α = point P β := by
    apply List.map_congr_left
    intro z mz
    obtain ⟨k,t⟩ := List.getElem?_of_mem mz
    simpa only [Field.Embedding.env,env,t,Option.getD_some] using val 0 0 k
  refine ⟨U,g,b,e,?_,?_,?_⟩
  · have base : env (transport α P.N.r []) (point P α) [] =
        env (transport β P.N.r []) (point P β) [] := by
      rw [e]
      funext d i j
      match d with
      | 0 | 1 | 2 | _+4 => rfl
      | 3 => exact b i j
    funext j
    have t := named D α (U.ivt ivK) j
    rw [base] at t
    exact (named D β (U.ivt ivK) j _).mp ((t _).mpr rfl)
  · intro p q pq k
    obtain ⟨i,t,u⟩ := Profile50.lookup pq
    simpa only [Field.Embedding.env,env,Data.rows,t,u] using val 1 i k
  intro p q pq k
  obtain ⟨i,t,u⟩ := Profile50.lookup pq
  simpa only [Field.Embedding.env,env,Data.rows,t,u] using val 2 i k

end EH26.Frame.Option50
