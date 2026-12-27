module

public import Four.Symmetry2
public import Four.CertPacked

@[expose] public section

namespace UI4.Small.Cert.Fast.Diff
variable {n r : ℕ} [NeZero n] [NeZero r]

/-- Share the kernel-checked right-hand basis between rows with identical actions. -/
def shared (A : Autos n r) (gs : Moves) : LDL.Table → List Poly → List Poly → List Poly
  | (p::t)::g, x::xs, y::ys =>
    let f := rightP A (moves n x)
    let q := if moves n x == gs then scale p y ++ scale 2 (mix t ys)
      else scale p (f x) ++ scale 2 (mix t (xs.map f))
    mul (scale 2 (mark n x)) q :: shared A gs g xs ys
  | _, _, _ => []

lemma shared_eq (A : Autos n r) (gs : Moves) (t : LDL.Table) (xs ys : List Poly)
    (he : xs.map (rightP A gs) = ys) : shared A gs t xs ys = rows A t xs := by
  subst ys
  induction t generalizing xs with
  | nil => rfl
  | cons row t ih =>
    cases row with
    | nil => rfl
    | cons c u =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [List.map_cons,shared,rows,ih]
        by_cases h : moves n x = gs
        · simp only [h,beq_self_eq_true,ite_true]
        · simp only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]

def decodeP (t : ℕ × ℕ) : Poly :=
  (unpack 1048576 t.1 t.2).map fun z =>
    (((z/1225:ℕ) : ℤ)-128,(unpackTerm (z%1225)).2)

end UI4.Small.Cert.Fast.Diff
