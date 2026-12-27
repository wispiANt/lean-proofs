module

public import Four.CertScore

@[expose] public section
namespace UI4.Small.Cert.Fast

def basicRows (l r : Poly) : LDL.Table → List Poly → List Poly
  | (p::t)::g, x::xs =>
    mul (mul (mul l (adj x)) r) (scale p x ++ scale 2 (mix t xs)) :: basicRows l r g xs
  | _, _ => []

def rows0 (g : Block) := basicRows (localPoly g.left) (localPoly g.right) g.g g.basis

lemma rows0_flatten (g : Block) : (rows0 g).flatten = g.expansion := by
  unfold rows0 Block.expansion
  generalize g.g = t
  generalize g.basis = xs
  induction t generalizing xs with
  | nil => rfl
  | cons row t ih =>
    cases row with
    | nil => rfl
    | cons p u =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [basicRows,List.flatten_cons,contribution,ih]

end UI4.Small.Cert.Fast
