module

public import EH26.Initial54

/-! A mixed atom for either cell. At an arbitrary incoming or
outgoing point, recover exactly the region, matrix tuple and q values. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Initial54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

local notation "cs" => Profile50.coeffs D
local notation "m" => P.m
local notation "d" => P.N.vs.length

def pointBody (ps : Polys P) (init : Bool) (n : Nat) : Valued.Formula :=
  .both (.pure (graphFor w init)) (matchQ (terms w ps) n)

theorem pointBody_iff (ps : Polys P) (init : Bool) (f : Map P.N.F K)
    (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (i : Index) (ys : List K)
    (len : ys.length = d) (t : Fin m → K) (b : Fin (cs).length → K)
    (u : Nat → Group K) (n : Nat) :
    let e := Profile50.physical D w.samples.positions f i
    (pointBody w ps init n).holds (Natural.value K) (setup (D:=D) e ys t b) u ↔
      region D f (if init then none else some i) ys ∧
      t = Chart50.read D f ys ∧ b = constants (D:=D) f ∧ atSlots u n (readQ D f ps ys) := by
  intro e
  let k := if init then none else some i
  obtain ⟨bs,cells⟩ := D.cells ivK f
  obtain ⟨rep,_,dec,_⟩ := cells k
  have own := w.auxiliary.cell_eq init f i e
    (Profile50.matches_physical D w.samples.positions f i _) _ rep
  have eq : test (w.auxiliary.cell init) e ys ↔ region D f k ys := by
    unfold region
    rw [← own.2.2 ys len,← rep.2.2 ys len,and_iff_right len]
  have named (h : region D f k ys) :
      (∀ j, test (w.auxiliary.matrix j) e (t j::ys)) ↔ t = Chart50.read D f ys := by
    obtain ⟨v',hv,_⟩ := dec ys ((rep.2.2 ys len).mpr h.2)
    rw [funext_iff]
    apply forall_congr'
    intro j
    exact (w.auxiliary.matrix_eq j f i e
      (Profile50.matches_physical D w.samples.positions f i _) ys len _).trans
      ((hv j _).trans (by rw [Chart50.read,Fiber.value (hv j)]))
  have basis : (∀ j, Fiber.Eval (basisName w j) e (b j)) ↔ b = constants (D:=D) f := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    exact w.auxiliary.basis_eq _ ivK f i e
      (Profile50.matches_physical D w.samples.positions f i _) _
  rw [pointBody,Valued.Formula.holds,Valued.Formula.holds,graphFor_iff w init e ys len,
    matchQ_iff,eq,basis]
  constructor
  · rintro ⟨⟨h,g,rfl⟩,v⟩
    obtain rfl := (named h).mp g
    exact ⟨h,rfl,rfl,by rwa [values_eq w ps f i ys len] at v⟩
  rintro ⟨h,rfl,rfl,v⟩
  exact ⟨⟨h,(named h).mpr rfl,rfl⟩,by rwa [values_eq w ps f i ys len]⟩

def existsTuple : Nat → Valued.Formula → Valued.Formula
  | 0,p => p
  | n+1,p => .exF (existsTuple n p)

theorem existsTuple_iff (n : Nat) (p : Valued.Formula) (e : Env K) (u : Nat → Group K) :
    (existsTuple n p).holds (Natural.value K) e u ↔ ∃ t : Fin n → K,
      p.holds (Natural.value K) (binders e (List.ofFn t)) u := by
  have aux (k : Nat) (r : Env K) :
      (existsTuple k p).holds (Natural.value K) r u ↔ ∃ ys : List K, ys.length = k ∧
        p.holds (Natural.value K) (binders r ys) u := by
    induction k generalizing r with
    | zero => simp [existsTuple,binders]
    | succ k ih =>
      rw [existsTuple,Valued.Formula.holds]
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨zs,len,t⟩ := (ih _).mp h
        exact ⟨zs++[x],by simp [len],by rw [binders_append]; exact t⟩
      rintro ⟨ys,len,h⟩
      rcases split_last ys with rfl|⟨zs,x,rfl⟩
      · simp at len
      rw [binders_append] at h
      exact ⟨x,(ih _).mpr ⟨zs,by simpa using len,h⟩⟩
  rw [aux]
  constructor
  · rintro ⟨ys,rfl,h⟩
    have hlist : List.ofFn ys.get = ys := by apply List.ext_getElem <;> simp
    exact ⟨ys.get,by rwa [hlist]⟩
  exact fun ⟨t,h⟩ => ⟨_,List.length_ofFn,h⟩

def pointTest (ps : Polys P) (init : Bool) (n : Nat) :=
  existsTuple m (existsTuple (cs).length (pointBody w ps init n))

theorem pointTest_iff (ps : Polys P) (init : Bool) (f : Map P.N.F K)
    (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (i : Index) (ys : List K)
    (len : ys.length = d) (pre qs post : List (Group K))
    (size : qs.length = D.V.es.length + ps.length) :
    let e := Profile50.physical D w.samples.positions f i
    (pointTest w ps init pre.length).holds (Natural.value K) (binders e ys)
      (Valued.coordinate (pre ++ qs ++ post)) ↔
      region D f (if init then none else some i) ys ∧ readQ D f ps ys = qs := by
  intro e
  have h := pointBody_iff w ps init f ivK i ys len
  unfold setup at h
  have z : (readQ D f ps ys).length = qs.length := by simp [readQ,size]
  unfold e
  dsimp only at h
  simp only [pointTest,existsTuple_iff,h,atSlots_iff pre qs post _ z]
  simp

end EH26.Frame.Initial54
