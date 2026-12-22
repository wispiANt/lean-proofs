module

public import EH26.Answer74
public import EH26.FrameCode76

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Reads78
open Std Trajectory Gap45 Min47 Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

/-! ### Clipping a formula -/

/-- Keep the slots below `N` of the current row and send every other
free cell to 0. -/
def cutEnv (N : Nat) : Env Term := fun d i k =>
  if d = 0 ∧ i = 0 ∧ k < N then .var 0 0 k else .int 0

/-- A formula below `n` binders, reading only the slots below `N`. -/
def clip (N n : Nat) (q : Sentence) : Sentence := Subst.apply (raise (cutEnv N) n) q

section values
variable {K : Type} [Lean.Grind.Field K] [LT K]

def cut (N : Nat) (w : Env K) : Env K := fun d i k => (cutEnv N d i k).eval (ops K) w

theorem cut_slot (N k : Nat) (w : Env K) : cut N w 0 0 k = if k < N then w 0 0 k else 0 := by
  by_cases h : k < N
  · simp [cut,cutEnv,h,Term.eval]
  · simp [cut,cutEnv,h,Term.eval,Subst.zero]

theorem clip_test (N : Nat) (q : Sentence) (w : Env K) (ys : List K) :
    test (clip N ys.length q) w ys ↔ test q (cut N w) ys :=
  Subst.holds (raised (fun _ _ _ => rfl) ys) q
end values

/-! ### Reading only the row -/

theorem term_all {P : Support75.Rule} (h : ∀ d i j, P d i j) : ∀ t, Support75.TermIn P t
  | .int _ => trivial
  | .var d i j => h d i j
  | .add a b | .mul a b => ⟨term_all h a,term_all h b⟩

theorem sent_all : ∀ {P : Support75.Rule}, (∀ d i j, P d i j) → ∀ q, Support75.SentIn P q
  | _, _, .truth _ => trivial
  | _, h, .equal a b | _, h, .less a b => ⟨term_all h a,term_all h b⟩
  | _, h, .neg p => sent_all h p
  | _, h, .both p q => ⟨sent_all h p,sent_all h q⟩
  | _, h, .ex _ _ p => sent_all (fun _ _ _ _ => h _ _ _) p

theorem in_termOK {ok : Nat → Nat → Bool} {n : Nat} :
    ∀ {t : Term}, Support75.TermIn (Support75.deep n (Support75.Cells (Support75.Okay ok))) t →
      Support75.termOK ok n t = true
  | .int _, _ => rfl
  | .var d i j, h => by
    simp only [Support75.termOK,Bool.or_eq_true,decide_eq_true_eq]
    by_cases lt : d < n
    · exact .inl lt
    · exact .inr (h (Nat.le_of_not_lt lt))
  | .add a b, h | .mul a b, h => by
    simp only [Support75.termOK,Bool.and_eq_true]
    exact ⟨in_termOK h.1,in_termOK h.2⟩

theorem in_sentOK {ok : Nat → Nat → Bool} :
    ∀ {n : Nat} {p : Sentence},
      Support75.SentIn (Support75.deep n (Support75.Cells (Support75.Okay ok))) p →
      Support75.sentOK ok n p = true
  | _, .truth _, _ => rfl
  | _, .equal a b, h | _, .less a b, h => by
    simp only [Support75.sentOK,Bool.and_eq_true]
    exact ⟨in_termOK h.1,in_termOK h.2⟩
  | _, .neg p, h => in_sentOK (p:=p) h
  | _, .both p q, h => by
    simp only [Support75.sentOK,Bool.and_eq_true]
    exact ⟨in_sentOK h.1,in_sentOK h.2⟩
  | n, .ex _ _ p, h => by
    have h' : Support75.SentIn (Support75.deep (n+1) (Support75.Cells (Support75.Okay ok))) p := by
      have e := Support75.deep_deep (P:=Support75.Cells (Support75.Okay ok)) 1 n
      rw [← e]
      exact h
    show Support75.sentOK ok (n+1) p = true
    exact in_sentOK h'

/-- A clipped formula passes the read check of any row of length at
least `N`, below its own `n` binders. -/
theorem clip_ok (ok : Nat → Nat → Bool) (N n : Nat) (h : ∀ k < N, ok 0 k = true) (q : Sentence) :
    Support75.sentOK ok n (clip N n q) = true := by
  have m : Support75.Map (fun _ _ _ => True) (Support75.Cells (Support75.Okay ok)) (cutEnv N) := by
    intro d i k _
    unfold cutEnv
    split
    · next c => exact h k c.2.2
    · trivial
  exact in_sentOK (Support75.SentIn.subst (Support75.Map.raise m n)
    (sent_all (fun _ _ _ _ => trivial) q))

theorem sweep_slot {A : Type} (s : Schedule A) (N k : Nat) (h : k < N) :
    Support75.onSweep s N 0 k = true := by
  simp [Support75.onSweep,h]

/-! ### Clipped witnesses -/
section repair
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {c : Index → B} {v : Index → Tape F}
  [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} {D : Ready P}
  {samples : List Index}

/-- Slots at or beyond the end of the row read 0, so cutting a matching
environment there keeps it matching. -/
theorem matches_cut {fixed : List (Nat × Nat)} {zone : Option Bool} {K : Type}
    [Lean.Grind.Field K] [LT K] {j : Map P.N.F K} {a : Index} {w : Env K}
    (m : Profile50.Matches D samples fixed zone j a w) :
    Profile50.Matches D samples fixed zone j a
      (cut (Profile50.packet D samples fixed).length w) := by
  intro k hk
  rw [cut_slot]
  split
  · exact m k hk
  · next h =>
    have z : Profile50.word D (Profile50.packet D samples fixed) a 0 k = 0 := by
      simp [Profile50.word,push,List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rw [z]
    exact (by simpa only [Subst.zero] using j.int 0 : j.map 0 = 0).symm

variable (D samples) in
/-- The length of the W row. -/
abbrev width := (Profile50.codes D samples).length

/-- The same auxiliary data with every formula clipped to the W row. -/
def tidy (U : Profile50.Auxiliary D samples) : Profile50.Auxiliary D samples where
  dense := U.dense
  coherent := U.coherent
  sample := U.sample
  ref := U.ref
  matrix i := clip (width D samples) (P.N.vs.length+1) (U.matrix i)
  basis b := clip (width D samples) 1 (U.basis b)
  cell init := clip (width D samples) P.N.vs.length (U.cell init)
  matrix_eq i := by
    intro K _ _ f a w m ys len z
    have e := clip_test (width D samples) (U.matrix i) w (z::ys)
    rw [List.length_cons,len] at e
    exact e.trans (U.matrix_eq i f a _ (matches_cut m) ys len z)
  basis_eq b := by
    intro K _ _ _ _ _ _ ivK f a w m z
    exact (clip_test (width D samples) (U.basis b) w [z]).trans
      (U.basis_eq b ivK f a _ (matches_cut m) z)
  cell_eq init := by
    intro K _ _ _ _ _ f a w m bs h
    obtain ⟨len,st,ins⟩ := U.cell_eq init f a _ (matches_cut m) bs h
    refine ⟨len,st,fun xs hx => (ins xs hx).trans ?_⟩
    have e := clip_test (width D samples) (U.cell init) w xs
    rw [hx] at e
    exact e.symm

/-- Witnesses whose formulas read only the W row. -/
def clipped (w : Sweep50.Witnesses D) : Sweep50.Witnesses D :=
  { w with auxiliary := Reads78.tidy w.auxiliary }

end repair

/-! ### The answers of FrameCode76 -/
section answers
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert64
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : Cert50.Tests} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Sweep50.Witnesses D)

local notation "N" => width D w.samples.positions

local notation "W" => FrameCode76.actual (clipped w)

omit [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F]
  [Lean.Grind.OrderedRing F] in
/-- The value expressions read only binders: coefficients, matrix slots
and parameters. -/
theorem expr_ok (o : Nat → Nat → Bool) (cs : List F) (m d n : Nat) (pos : 0 < m)
    (big : cs.length + m + d ≤ n) :
    ∀ x : Move49.Expr F, Support75.termOK o n (Initial54.expr cs m d x) = true
  | .coeff c => by
    have := List.idxOf_le_length (a:=c) (l:=cs)
    simp only [Initial54.expr,Support75.termOK,Bool.or_eq_true,decide_eq_true_eq]
    exact .inl (by omega)
  | .coord i => by
    simp only [Initial54.expr]
    split
    · simp only [Support75.termOK,Bool.or_eq_true,decide_eq_true_eq]
      exact .inl (by omega)
    · rfl
  | .add x y | .mul x y => by
    simp only [Initial54.expr,Support75.termOK,Bool.and_eq_true]
    exact ⟨expr_ok o cs m d n pos big x,expr_ok o cs m d n pos big y⟩

/-- The fixed part of the W row is a prefix of the row. -/
theorem specs_le : (Sweep53.specs w).width ≤ N := by
  change (Sweep53.fixedCodes w).length ≤ (Profile50.packet D w.samples.positions _).length
  simp only [Sweep53.fixedCodes,Profile50.packet,List.length_append]
  omega

end answers

end EH26.Frame.Reads78
