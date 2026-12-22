module

public import EH26.Winner74

/-! Winners on the stored matrix itself. The private pass reads the
matrix entries without a reference column. Dividing a coordinate by a positive
reference value multiplies the coefficients by the same value, so every
monomial, every score and the winning key are unchanged. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Unscaled80
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Lead52

section scaling
variable {F R : Type} [Lean.Grind.Field F] [DecidableEq R] {amb dim : R → Nat}

theorem pull {T : Columns F amb → F} (h : Multilinear T) (a : R → F) (x : Columns F amb)
    (rs : List R) (nd : rs.Nodup) :
    T (fun r j => (if r ∈ rs then a r else 1) * x r j) = rs.foldr (fun r y => a r * y) (T x) := by
  induction rs with
  | nil => simp [Lean.Grind.Semiring.one_mul]
  | cons r rs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    let z : Columns F amb := fun r j => (if r ∈ rs then a r else 1) * x r j
    have e : (fun q j => (if q ∈ r::rs then a q else 1) * x q j) =
        put z r (fun j => a r * z r j) := by
      funext q j
      by_cases h : r = q
      · subst q
        rw [put_hit]
        simp [z,out,Lean.Grind.Semiring.one_mul]
      · rw [put_miss _ _ _ h]
        simp [z,Ne.symm h]
    have s : put z r (z r) = z := by
      funext q
      by_cases h : r = q
      · subst q
        exact put_hit ..
      · exact put_miss _ _ _ h
    rw [e,(h z r).2,s,List.foldr_cons]
    exact congrArg (a r * ·) (ih tail)

omit [DecidableEq R] in
theorem out (U : Columns F dim) (k : Key dim) (a c : F) (rs : List R) :
    monomial U k (a*c) rs = a * monomial U k c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold monomial at *
    rw [List.foldr_cons,List.foldr_cons,ih]
    grind

omit [DecidableEq R] in
theorem absorb (U L : Columns F dim) (k : Key dim) (c : F) (rs : List R) :
    monomial U k (rs.foldr (fun r y => L r (k r) * y) c) rs =
      monomial (fun r j => L r j * U r j) k c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have step (V : Columns F dim) (z : F) :
        monomial V k z (r::rs) = V r (k r) * monomial V k z rs := rfl
    rw [List.foldr_cons,step,step,out,ih]
    grind
end scaling

variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

/-- An entry of the second stored matrix. -/
def entry (D : Ready P) (e : Coeff50.Entry P.layout) : P.N.F :=
  P.layout.readB e.b D.a e.i e.j

/-- The coordinates of a tape in its stored basis. -/
def coords (D : Ready P) (b : B) (i : Index) : Col P.N.F (P.layout.dim b) :=
  applyMat (P.layout.readD b D.a) (P.layout.vector (data P.N.r) i)

/-- A coefficient of the generated list on the stored entries. -/
def poly (D : Ready P) (p : Code P) : P.N.F := Model56.readCode P (entry D) p

variable (D : Ready P) {n : Nat} (b : Fin n → B)

def columns (x : Pick D b) : Columns P.N.F (fun r => P.layout.dim (b r)) :=
  fun r => coords D (b r) (x.site r)

local notation "div" => divisors (data P.N.r) P.layout D.a D.blocks.plan.ref

theorem coords_eq (x : Pick D b) :
    columns D b x = fun r j => div (b r) j * U D b x r j := by
  funext r j
  have ne := Lean.Grind.Preorder.ne_of_gt (D.normalized.1 (b r) j)
  unfold U
  rw [divide_eval]
  change _ = div (b r) j * ((div (b r) j)⁻¹ * _)
  rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel ne,
    Lean.Grind.Semiring.one_mul]
  rfl

theorem poly_eq {t : Term} {p : Key (fun r => P.layout.dim (b r)) → Code P}
    (valid : Model56.Valid P b t p) (k : Key fun r => P.layout.dim (b r)) :
    Option50.poly D (p k) =
      (List.finRange n).foldr (fun r y => div (b r) (k r) * y) (poly D (p k)) := by
  obtain ⟨T,lin,coeff,_⟩ := valid P.N.F
  let E (e : Coeff50.Entry P.layout) := e.get D.blocks.plan.ref P.N.r D.a
  have e : Option50.poly D (p k) = coefficient T (Model56.inverse P b E) k := congrFun (coeff E) k
  have f : poly D (p k) = coefficient T (Model56.inverse P b (entry D)) k :=
    congrFun (coeff (entry D)) k
  rw [e,f]
  unfold coefficient
  rw [← pull lin (fun r => div (b r) (k r)) _ _ rows_distinct]
  refine congrArg T (funext fun r => funext fun i => ?_)
  rw [if_pos (by simp [List.finRange])]
  exact Lean.Grind.CommSemiring.mul_comm _ _

theorem monomial_eq {t : Term} {p : Key (fun r => P.layout.dim (b r)) → Code P}
    (valid : Model56.Valid P b t p) (x : Pick D b) (k : Key fun r => P.layout.dim (b r)) :
    monomial (U D b x) k (Option50.poly D (p k)) (List.finRange n) =
      monomial (columns D b x) k (poly D (p k)) (List.finRange n) := by
  rw [poly_eq D b valid,coords_eq]
  exact absorb (U D b x) (fun r => div (b r)) k _ _

/-- The coordinates of an active tape are positive. -/
theorem positive (x : Pick D b) (r : Fin n) (j : Fin (P.layout.dim (b r))) :
    0 < columns D b x r j := by
  rw [coords_eq]
  exact Lean.Grind.OrderedRing.mul_pos (D.normalized.1 (b r) j) ((column D b x r).2 j)

/-- `Winner74.leading` on the stored entries. -/
theorem leading (typed : ∀ x, Typed (.play s l) (v x)) (t : Term)
    {p : Key (fun r => P.layout.dim (b r)) → Code P} (valid : Model56.Valid P b t p)
    (start : Key fun r => P.layout.dim (b r)) (x : Pick D b) :
    let rs := List.finRange n
    let ν := Natural.value P.N.F
    let score (y : Pick D b) (j : Key fun r => P.layout.dim (b r)) :=
      cost (valuationCols ν (columns D b y)) j (ν.val (poly D (p j))) rs
    (∀ y, obs (tapes D b) t y =
        evaluation (columns D b y) rs (enumerate rs start) (poly D ∘ p)) ∧
      ((∀ k, poly D (p k) = 0) ∨ ∃ k, poly D (p k) ≠ 0 ∧
        ∀ y j, j ≠ k → poly D (p j) ≠ 0 → score y j < score y k) := by
  intro rs ν score
  obtain ⟨expand,win⟩ := Winner74.leading D b typed t valid start x
  have pos (y : Pick D b) := fun r j => (column D b y r).2 j
  have zero (j) : Option50.poly D (p j) = 0 ↔ poly D (p j) = 0 := by
    have a := (term ν (U D b x) (pos x) j (Option50.poly D (p j)) rs).1
    have d := (term ν (columns D b x) (positive D b x) j (poly D (p j)) rs).1
    rw [monomial_eq D b valid] at a
    exact a.symm.trans d
  have same (y : Pick D b) (j) (nz : poly D (p j) ≠ 0) :
      cost (valuationCols ν (U D b y)) j (ν.val (Option50.poly D (p j))) rs = score y j := by
    have a := (term ν (U D b y) (pos y) j (Option50.poly D (p j)) rs).2.2 (mt (zero j).mp nz)
    have d := (term ν (columns D b y) (positive D b y) j (poly D (p j)) rs).2.2 nz
    rw [monomial_eq D b valid] at a
    exact a.symm.trans d
  refine ⟨fun y => (expand y).trans ?_,?_⟩
  · unfold evaluation
    exact congrArg (total _) (funext fun j => monomial_eq D b valid y j)
  rcases win with ⟨all,_⟩|⟨k,win,_⟩
  · exact .inl fun k => (zero k).mp (all k)
  refine .inr ⟨k,mt (zero k).mpr win.2.1,fun y j ne nz => ?_⟩
  have h := win.2.2 y j (all_keys _ _ _ fun r h => False.elim (h (by simp [List.finRange])))
    ne (mt (zero j).mp nz)
  unfold EH26.Frame.score at h
  rw [← same y j nz,← same y k (mt (zero k).mpr win.2.1)]
  exact h

end EH26.Frame.Unscaled80
