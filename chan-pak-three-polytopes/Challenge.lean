module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Analysis.Convex.Basic

/- Adapted from PaperLib a83cc06f548cf3e81555fba2de928e8d66fbe8e5, Apache-2.0.
The following excerpts retain the definitions of the mixed volume, machines and
hierarchy. Imports, sections, comments and names were adjusted.
See README.md for the source files. -/
@[expose] public section
open MeasureTheory
open scoped Pointwise
namespace Turing

open Computability StateTransition
namespace OracleTM2

/-- Statements of a multi-stack Turing machine with a binary decision oracle reading stack `kq`. -/
inductive Stmt {K : Type} (Γ : K → Type) (Λ σ : Type) (kq : K) : Type
  /-- Push `f v` onto stack `k` and continue with `q`. -/
  | push (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ kq)
  /-- Peek top of stack `k`, update state with `f`, and continue with `q`. -/
  | peek (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq)
  /-- Pop top of stack `k`, update state with `f`, and continue with `q`. -/
  | pop (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq)
  /-- Update internal state via `a` and continue with `q`. -/
  | load (a : σ → σ) (q : Stmt Γ Λ σ kq)
  /-- Branch on `c v` to `q₁` (`true`) or `q₂` (`false`). -/
  | branch (c : σ → Bool) (q₁ q₂ : Stmt Γ Λ σ kq)
  /-- Jump to label `l v`. -/
  | goto (l : σ → Λ)
  /-- Halt execution. -/
  | halt
  /-- Query decision oracle on stack `kq`, update state via `f v b`, and continue with `q`. -/
  | query (f : σ → Bool → σ) (q : Stmt Γ Λ σ kq)

/-- Default statement is `Stmt.halt`. -/
instance Stmt.instInhabited {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    Inhabited (Stmt Γ Λ σ kq) := ⟨.halt⟩

end OracleTM2

/-- Bundled finite multi-stack Turing machine equipped with a designated binary query stack `kq`. -/
structure BoolOracleFinTM2 where
  /-- Index type of stacks. -/ {K : Type}
  /-- Decidable equality on stack indices. -/ [KDecidableEq : DecidableEq K]
  /-- Finiteness of stack indices. -/ [KFin : Fintype K]
  /-- Input stack index. -/ k₀ : K
  /-- Output stack index. -/ k₁ : K
  /-- Oracle query stack index. -/ kq : K
  /-- Type of symbols on each stack. -/ Γ : K → Type
  /-- Finiteness of the input stack alphabet. -/ [Γk₀Fin : Fintype (Γ k₀)]
  /-- Binary encoding equivalence for the query stack alphabet. -/ queryAlpha : Γ kq ≃ Bool
  /-- Type of program labels. -/ Λ : Type
  /-- Finiteness of program labels. -/ [ΛFin : Fintype Λ]
  /-- Entry label of the machine. -/ main : Λ
  /-- Type of finite internal states. -/ σ : Type
  /-- Finiteness of internal states. -/ [σFin : Fintype σ]
  /-- Initial (and halting) internal state. -/ initialState : σ
  /-- Transition program mapping each label to an `OracleTM2.Stmt`. -/
  m : Λ → OracleTM2.Stmt Γ Λ σ kq

namespace BoolOracleFinTM2

instance instDecidableEqK (tm : BoolOracleFinTM2) : DecidableEq tm.K := tm.KDecidableEq

instance instInhabitedσ (tm : BoolOracleFinTM2) : Inhabited tm.σ := ⟨tm.initialState⟩

/-- Configuration type of an `BoolOracleFinTM2`. -/
abbrev Cfg (tm : BoolOracleFinTM2) : Type := TM2.Cfg tm.Γ tm.Λ tm.σ

/-- Initial configuration of `tm : BoolOracleFinTM2` loaded with input list `s` on stack `k₀`. -/
def initList (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := some tm.main; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₀) (tm.KDecidableEq k tm.k₀) (fun h ↦ h ▸ s) (fun _ ↦ [])
/-- Halted configuration of `tm : BoolOracleFinTM2` holding output list `s` on stack `k₁`. -/
def haltList (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := none; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₁) (tm.KDecidableEq k tm.k₁) (fun h ↦ h ▸ s) (fun _ ↦ [])
end BoolOracleFinTM2
end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)
def InP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolyTime ea encodeBool d
variable {α αΓ : Type}
noncomputable def setOracle (A : Set (List Bool)) : List Bool → Bool := by
  classical exact fun w ↦ decide (w ∈ A)
end Computability

/- Oracle transitions and hierarchy from PaperLib, Apache-2.0.
Expose the recursive matchers under stable names for the independent kernels. -/
namespace ChanPak.Statement
open Turing Turing.OracleTM2 Computability StateTransition
/-- Single-statement execution with decision oracle `O` and query-stack alphabet `qA`. -/
def localStepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) :
    Stmt Γ Λ σ kq → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  | .push k f q, v, S => localStepAux O qA q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => localStepAux O qA q (f v (S k).head?) S
  | .pop k f q, v, S => localStepAux O qA q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => localStepAux O qA q (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (localStepAux O qA q₁ v S) (localStepAux O qA q₂ v S)
  | .goto l, v, S => ⟨some (l v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩
  | .query f q, v, S => localStepAux O qA q (f v (O ((S kq).map qA))) S
def localStep {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (M : Λ → Stmt Γ Λ σ kq) :
    TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
  | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some (localStepAux O qA (M l) v S)

def runStep (tm : BoolOracleFinTM2) (O : List Bool → Bool) : tm.Cfg → Option tm.Cfg :=
  localStep O tm.queryAlpha tm.m

/-- Proof that `tm : BoolOracleFinTM2` with decision oracle `O` outputs `L'` on `L` in `≤ t`
steps. -/
def localBoolOracleTM2OutputsInTime (O : List Bool → Bool) (tm : BoolOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (t : ℕ) : Type :=
  EvalsToInTime (runStep tm O) (tm.initList L) (Option.map tm.haltList L') t
structure localBoolOracleTM2ComputableInPolyTime (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) where
  /-- Underlying decision-oracle multi-stack machine. -/ tm : BoolOracleFinTM2
  /-- Input stack alphabet equivalence. -/ inputAlphabet : tm.Γ tm.k₀ ≃ αΓ
  /-- Output stack alphabet equivalence. -/ outputAlphabet : tm.Γ tm.k₁ ≃ βΓ
  /-- Polynomial step-count bound. -/ time : Polynomial ℕ
  /-- Correctness and time bound on every input `a : α`. -/
  outputsFun : ∀ a, localBoolOracleTM2OutputsInTime O tm
    (List.map inputAlphabet.invFun (ea a))
    (some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

/-- Polynomial-time computability with decision oracle `O : List Bool → Bool`. -/
def localOracleComputableInPolyTime (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  Nonempty (localBoolOracleTM2ComputableInPolyTime O ea eb f)
variable {α αΓ : Type}
def localInNPOracle (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    localOracleComputableInPolyTime O (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ V (x, w) = true
def localInSigmaP : ∀ {α αΓ : Type}, (α → List αΓ) → ℕ → Set α → Prop
  | _, _, ea, 0, L => InP ea L
  | _, _, ea, k + 1, L =>
    ∃ A : Set (List Bool), localInSigmaP (id : List Bool → List Bool) k A ∧ localInNPOracle ea (setOracle A) L
def localInPH (ea : α → List αΓ) (L : Set α) : Prop := ∃ k : ℕ, localInSigmaP ea k L

end ChanPak.Statement

open Computability Set
noncomputable section
open scoped Classical
namespace ChanPak
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
namespace Wire
variable {n : ℕ}
structure Row (n : ℕ) where
  pos : Option (Fin n)
  neg : Option (Fin n)
  rhs : Fin 4

abbrev Bundle (α : Type) := Fin 3 → Bool → α
abbrev Out (n : ℕ) := List (Bundle (Row n))
abbrev Dst := Bundle (Fin 4) ⊕ Bundle (Bool × Bool)
def bit (a : Option (Fin n)) (j : Fin n) : Bool := decide (a = some j)
def outputRow (r : Bundle (Row n)) : List Dst :=
  .inl (fun i l => (r i l).rhs) :: List.ofFn fun j : Fin n =>
    .inr (fun i l => (bit (r i l).pos j, bit (r i l).neg j))
def encode (T : Out n) : List Dst := T.flatMap outputRow
def readAt (f : E n) : Option (Fin n) → ℝ
  | none => 0
  | some j => f j

def holds (r : Row n) (f : E n) : Prop :=
  readAt f r.pos - readAt f r.neg ≤ (r.rhs.val : ℝ)

def poly (T : Out n) (k : Fin 3) : Set (E n) :=
  {f | ∀ r ∈ T, ∀ l, holds (r k l) f}

def support : Option (Fin n) → Set (Fin n)
  | none => ∅
  | some j => {j}

def matrix (T : Out n) (k : Fin 3) : Matrix (Fin T.length × Bool) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (support (T.get i.1 k i.2).pos).indicator 1 j -
    (support (T.get i.1 k i.2).neg).indicator 1 j
end Wire
open Wire

namespace Statement
open MeasureTheory Set
open scoped Pointwise Classical
noncomputable section
/-- The Minkowski mixed volume of an `n`-tuple of subsets of `EuclideanSpace ℝ (Fin n)`,
defined by polarization of `volume.real`. -/
noncomputable def mixedVolume {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ *
    ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * volume.real (∑ i ∈ I, K i)
def mixed {n : ℕ} (K L C : Set (E n)) : ℝ :=
  mixedVolume (fun i : Fin n => if i.val = 0 then K else if i.val = 1 then L else C)
def promise {n : ℕ} (T : Out n) : Prop :=
  let K := poly T 0
  let L := poly T 1
  let C := poly T 2
  4 ≤ n ∧ Even n ∧ (∀ k, (matrix T k).IsTotallyUnimodular ∧
    0 ∈ poly T k ∧ IsCompact (poly T k) ∧ Convex ℝ (poly T k)) ∧
  K ≠ L ∧ K ≠ C ∧ L ≠ C ∧
  Module.finrank ℝ (vectorSpan ℝ K) = n ∧ Module.finrank ℝ (vectorSpan ℝ L) = n ∧
  Module.finrank ℝ (vectorSpan ℝ C) = n - 1 ∧
  0 < mixed K K C ∧ 0 < mixed K L C ∧ 0 < mixed L L C

def equalAF {n : ℕ} (T : Out n) : Prop :=
  let K := poly T 0
  let L := poly T 1
  let C := poly T 2
  mixed K L C ^ 2 = mixed K K C * mixed L L C
def rhsBits (a : Fin 4) : Bool × Bool := (decide (a.val % 2 = 1), decide (2 ≤ a.val))

def payload (g : Bundle (Bool × Bool)) : List Bool :=
  [(g 0 false).1, (g 0 false).2, (g 0 true).1, (g 0 true).2,
   (g 1 false).1, (g 1 false).2, (g 1 true).1, (g 1 true).2,
   (g 2 false).1, (g 2 false).2, (g 2 true).1, (g 2 true).2]

def bits : Dst → List Bool
  | .inl f => true :: payload (fun k l => rhsBits (f k l))
  | .inr g => false :: payload g
def DecidesBits (c : Dst → List Bool) (A : Set (List Bool)) : Prop :=
  ∀ {n : ℕ} (T : Out n), promise T → ((encode T).flatMap c ∈ A ↔ equalAF T)
end
end Statement

/-- Chan and Pak, arXiv:2309.05764v3, §10.8, p. 29. -/
theorem three_polytope {A : Set (List Bool)} (correct : Statement.DecidesBits Statement.bits A)
    (algorithm : Statement.localInPH id A) :
    ∃ j : ℕ, ∀ {α Γ : Type} {ea : α → List Γ} {L : Set α},
      Statement.localInPH ea L ↔ Statement.localInSigmaP ea j L := by
  sorry

end ChanPak
