module

public import ChanPak.Hardness
public import ChanPak.BinaryWire

import all PaperLib.Computability.CountingComplexity.OracleClasses
import all PaperLib.Computability.CountingComplexity.Oracle
import all PaperLib.Geometry.Convex.MixedVolume.Basic

@[expose] public section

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

namespace ChanPak.Statement
open Computability
variable {α β αΓ βΓ : Type}

open Turing Turing.OracleTM2

theorem aux_eq {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (q : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    localStepAux O qA q v S = stepAux O qA q v S := by
  induction q generalizing v S <;> simp_all only [localStepAux, stepAux]

theorem run_eq (tm : BoolOracleFinTM2) (O : List Bool → Bool) :
    runStep tm O = tm.step O := by
  funext c
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · exact congrArg some (aux_eq O tm.queryAlpha (tm.m l) v S)

theorem oracle_iff (O : List Bool → Bool) (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    localOracleComputableInPolyTime O ea eb f ↔ OracleComputableInPolyTime O ea eb f := by
  constructor <;> rintro ⟨⟨tm, i, o, t, h⟩⟩ <;> refine ⟨⟨tm, i, o, t, ?_⟩⟩
  · unfold localBoolOracleTM2OutputsInTime at h
    rw [run_eq] at h
    exact h
  · unfold localBoolOracleTM2OutputsInTime
    rw [run_eq]
    exact h

theorem np_iff (ea : α → List αΓ) (O : List Bool → Bool) (L : Set α) :
    localInNPOracle ea O L ↔ InNPOracle ea O L := by
  simp only [localInNPOracle, InNPOracle, oracle_iff]

theorem level_iff (k : ℕ) (ea : α → List αΓ) (L : Set α) :
    localInSigmaP ea k L ↔ InSigmaP ea k L := by
  induction k generalizing α αΓ with
  | zero => rfl
  | succ k ih => simp only [localInSigmaP, inSigmaP_succ, ih, np_iff]

theorem ph_iff (ea : α → List αΓ) (L : Set α) :
    localInPH ea L ↔ InPH ea L := by
  simp only [localInPH, InPH, level_iff]

end ChanPak.Statement

/-! The canonical binary language and the promise version of the Chan–Pak
three-polytope question. See also three_polytope_hardness for arbitrary
fixed serializations and explicit_reduction for the geometry alone. -/
open Computability
namespace ChanPak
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

theorem statement_iff (A : Set (List Bool)) :
    Statement.DecidesBits Statement.bits A ↔ Wire.DecidesBits Wire.bits A := by
  rfl

/-- A single PH language correct on all promised inputs forces a uniform collapse. -/
theorem three_polytope {A : Set (List Bool)} (correct : Statement.DecidesBits Statement.bits A)
    (algorithm : Statement.localInPH id A) :
    ∃ j : ℕ, ∀ {α Γ : Type} {ea : α → List Γ} {L : Set α},
      Statement.localInPH ea L ↔ Statement.localInSigmaP ea j L := by
  obtain ⟨j, h⟩ := three_polytope_hardness ((statement_iff A).mp correct) ((Statement.ph_iff _ _).mp algorithm)
  exact ⟨j, fun {_ _ _ _} => (Statement.ph_iff _ _).trans (h.trans (Statement.level_iff _ _ _).symm)⟩

/-- The total language rejects invalid encodings and inputs outside the promise. -/
theorem binaryAF_hardness (algorithm : InPH id binaryAF) : Collapses :=
  three_polytope_hardness decides_binaryAF algorithm

end ChanPak
