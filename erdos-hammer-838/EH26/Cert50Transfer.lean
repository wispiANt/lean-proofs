module

public import EH26.Cert50Answered

/-! Universal-input direction. The matrix test may be any
mixed formula over the image of the current cut field. Its parameters
can include all earlier reference samples, even if no position occurs
in the local support. The incoming support is never needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Trajectory Gap45 Min47 Place49 Sweep49 Move49 Cell48 Cells Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F K Z : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  {s : Schedule A} {l : Round A B} {v : Index → Tape F} {iv : P.IVT F} {J : Window}
  {deg : Nat} {c : Index → B} {P : Placed s l c v iv J deg} (D : Ready P) (f : Map P.N.F K)

def region (k : Option Index) (y : List K) :=
  y.length = P.N.vs.length ∧
    Cell48.test D.blocks.formula (f.env (ctx P.N.r (D.blocks.support k))) y

def available (i : Index) :=
  over f (cutField P.N.r (fun x => x ≤ (D.blocks.plan.block (some i)).b))

def Expressed (i : Index) (R : List K → Prop) :=
  ∃ (e : Env K) (u : Nat → Group K) (φ : Valued.Formula),
    (∀ d a j, available D f i (e d a j)) ∧
    ∀ y, y.length = P.N.vs.length →
      (R y ↔ φ.holds (Natural.value K) (binders e y) u)

variable (ik : EH26.Sweep.Scalar.Field.Uni.P.IVT K)

include ik in
theorem at_center (k : Option Index) : region D f k (P.N.vs.map f.map) :=
  ⟨List.length_map _,(map_test P.N.iv ik f _ _ _).mpr
    (((D.blocks.copy k).rep.2.2 _ rfl).mp (D.blocks.copy k).inside)⟩

include ik in
theorem universal {i : Index} {k : Option Index} (inc : Incoming i k) {y : List K}
    (mem : region D f k y) (stable : D.V.agrees f y) {R : List K → Prop}
    (expr : Expressed D f i R) : R (P.N.vs.map f.map) ↔ R y := by
  obtain ⟨e,u,φ,params,defn⟩ := expr
  rw [defn _ (List.length_map _),defn _ mem.1]
  obtain ⟨p,g,a,b⟩ := gap ⟨_,_,D.blocks.order i k inc⟩
  have left := (D.blocks.plan.reserved (some i)).trans D.blocks.plan.bIn
  have right := (D.blocks.plan.reserved k).trans D.blocks.plan.bIn
  have w : Within p D.V.J :=
    ⟨fun x m => a x (le_trans m (le_of_lt (Lean.Grind.Preorder.lt_trans left.1 (D.blocks.plan.block _).lt))),
      fun x m => Lean.Grind.Preorder.lt_trans (b x m) (Lean.Grind.Preorder.lt_trans (D.blocks.plan.block k).lt right.2)⟩
  have before : Earlier (D.blocks.plan.block k) p := fun x h => le_of_lt (b x h)
  obtain ⟨cs,rep,_,transfer⟩ := Basis49.mixed_extension (D.blocks.copy k) ik f
  apply transfer p before _ (D.V.basis p g w) y ((rep.2.2 y mem.1).mpr mem.2) _ e _ u φ
  rotate_left
  · intro d h j
    obtain ⟨x,hx,t⟩ := params d h j
    exact ⟨x,Field47.nested (data P.N.r) a x hx,t⟩
  · intro z hz
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hz
    obtain ⟨t,r,rfl⟩ := List.mem_map.mp m
    refine ⟨_,t.along f _ _ ?_,stable t r⟩
    exact fun x hx => Field47.nested (data P.N.r)
      (fun j k => w.1 j (le_of_lt (D.V.early j k))) x
      (D.V.coeff x (List.mem_flatMap.mpr ⟨t,r,hx⟩))

variable (S : Scheme K A B (Group K) Z (List K))

/-- The remaining interface to the actual option construction. The
formula expresses just the existential part, with the current block
as the last available completed position. -/
structure Realized : Prop where
  cells : S.cell = region D f
  frame : ∀ k y, region D f k y → S.frame y
  start : S.readQ (P.N.vs.map f.map) = S.q
  gamma : ∀ k y, region D f k y → S.readQ y = S.q → D.V.agrees f y
  options : ∀ i, ∃ z out, S.offered (Natural.value K) i z out ∧
    ∀ h, h < i → S.safe (Natural.value K) i (P.N.vs.map f.map) out h
  mixed : ∀ i hs, (∀ h ∈ hs, h < i) → hs.length ≤ bound S.dim S.colors →
    Expressed D f i (fun y => S.Move (Natural.value K) i y hs)

include ik in
theorem Realized.bounded (h : Realized D f S) : S.Bounded (Natural.value K) := by
  intro i k inc y m q hs past len
  rw [h.cells] at m
  apply (universal D f ik inc m (h.gamma k y m q) (h.mixed i hs past len)).mp
  obtain ⟨z,out,a,b⟩ := h.options i
  exact ⟨z,out,a,fun j n => b j (past j n)⟩

include ik in
theorem Realized.answered (h : Realized D f S) {lower : List Index → Marks (Group K)}
    (p : S.Pivots lower) : Answered S (Natural.value K) lower := by
  refine ⟨?_,⟨_,?_,h.start⟩,Realized.bounded D f ik S h,p⟩
  · rw [h.cells]
    exact h.frame
  rw [h.cells]
  exact at_center D f ik _

end EH26.Frame.Cert50
