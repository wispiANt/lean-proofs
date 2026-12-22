module

public import EH26.Decode49Copy
public import EH26.Growth49
public import EH26.Place49
public import EH26.Value49Cell

/-! Assemble the minimized frame, a single family of
polynomial representatives and an arrangement inside its working range.
The quantification over extensions and incoming points comes last. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep49
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Move49 Basis49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat}

structure Ready (P : Placed s l c v iv J deg) where
  θ : Fin P.m → Sentence
  a : Fin P.m → P.N.F
  unique : ∀ i, Fiber.Unique (θ i) (env P.N.r P.N.vs []) (a i)
  works : ∀ W, Seed48.Works (data P.N.r) P.layout a W
  V : Move49.Range P.N
  blocks : Arrangement P.N V.J

namespace Ready
variable {P : Placed s l c v iv J deg} (D : Ready P)

theorem normalized :
    let d := data P.N.r
    let ref := D.blocks.plan.ref
    let u := divisors d P.layout D.a ref
    (∀ b i, 0 < u b i) ∧ Normalized d P.layout D.V.J ref
      (fun b => divideRows (u b) (P.layout.readD b D.a))
      (fun b => scaleCols (u b) (P.layout.readB b D.a)) :=
  normalize D.blocks.plan (D.works _)

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Decoding uses no value restrictions. Only completed rows before
the block enter the column assertions. -/
def Decoded (f : Map P.N.F K) (k : Option Index) (ys : List K) :=
  ∃ a : Fin P.m → K, (∀ i, Fiber.Unique (D.θ i) (env (transport f P.N.r []) ys []) (a i)) ∧
    TableType P.N (D.blocks.plan.block k) f D.a a ∧
    (∀ b, EH26.Frame.compose (P.layout.readD b a) (P.layout.readB b a) = delta K) ∧
    ∀ W : Window, W.b ≤ (D.blocks.plan.block k).a →
      Seed48.Works (data (transport f P.N.r [])) P.layout a W

theorem cells (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (f : Map P.N.F K) :
    ∃ bs : Option Index → List (Band K), ∀ k,
      Represents P.N.vs.length D.blocks.formula (f.env (ctx P.N.r (D.blocks.support k))) (bs k) ∧
      Inside (bs k) (P.N.vs.map f.map) ∧
      (∀ ys, Inside (bs k) ys → D.Decoded f k ys) ∧
      ∀ i, Incoming i k → ∃ p, Gap p ∧ Within p D.V.J ∧
        (∀ x ∈ positions (D.blocks.support (some i)), p x) ∧
        (∀ b, p (D.blocks.plan.ref b)) ∧
        ∀ ys, Inside (bs k) ys → D.V.agrees f ys → Transfers P.N f p ys := by
  obtain ⟨bs,h⟩ := incoming D.V D.blocks ivK f
  refine ⟨bs,fun k => ⟨(h k).1,(h k).2.1,?_,(h k).2.2⟩⟩
  intro ys m
  have len := (inside_length m).trans (h k).1.1
  exact (D.blocks.copy k).matrices ivK f ys len (((h k).1.2.2 ys len).mp m) D.unique D.works

end Ready

end EH26.Frame.Sweep49
