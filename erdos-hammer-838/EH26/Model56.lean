module

public import EH26.Model56Distribute
public import EH26.Observe52

/-! One coefficient code per key, valid for all fields and
all families of proposed inverse columns. No field transfer is used. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Model56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural Lead52
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} (P : Placed s l c v iv J deg)
  {n : Nat} (b : Fin n → B)

structure Input (s : Schedule A) (n : Nat) where
  K : Type
  field : Lean.Grind.Field K
  lt : LT K
  tape : Fin n → Tape K
  typed : ∀ i, @Typed K field A s (tape i)

attribute [local instance] Input.field Input.lt

variable {K : Type} [Lean.Grind.Field K] [LT K]
def readCode (E : Coeff50.Entry P.layout → K) (p : Code P) :=
  p.2.eval (ops K) (fun d i j => E (p.1 d i j))

def inverse (E : Coeff50.Entry P.layout → K) :
    Inverse K (fun r => P.layout.dim (b r)) (fun _ => width (.play s l) deg) :=
  fun r j i => E ⟨b r,i,j⟩

def rawCol (u : Fin n → Tape K) : Columns K (fun _ : Fin n => width (.play s l) deg) :=
  fun r i => (P.layout.terms i).eval (ops K) (row s (u r))

abbrev Sample (s : Schedule A) (n : Nat) := (x : Input s n) → x.K

def Represents (f : Sample (.play s l) n)
    (p : Key (fun r => P.layout.dim (b r)) → Code P) :=
  ∀ (K : Type) [Lean.Grind.Field K] [LT K],
    ∃ T, Multilinear T ∧
      (∀ E : Coeff50.Entry P.layout → K, readCode P E ∘ p = coefficient T (inverse P b E)) ∧
      ∀ u : Fin n → Tape K, ∀ hu : ∀ r, Typed (.play s l) (u r),
        T (rawCol P u) = f ⟨K,inferInstance,inferInstance,u,hu⟩

def Valid (t : Term) := Represents P b (observe (F:=Input.K) Input.tape t)

end EH26.Frame.Model56
