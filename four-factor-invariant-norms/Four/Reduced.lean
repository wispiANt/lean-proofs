module

public import Four.Symmetry

@[expose] public section

open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000

def shortRows (A : Autos n r) (gs : List ℕ) (l r : Poly) :
    LDL.Table → List Poly → List ℕ → List Poly
  | (p::t)::g, x::xs, ks =>
    mul (short A gs (ks.headD 0) (mul (mul l (adj x)) r)) (scale p x ++ scale 2 (mix t xs)) ::
      shortRows A gs l r g xs ks.tail
  | _, _, _ => []

def rows1 (A : Autos n r) (gs : List ℕ) (hints : List ℕ) (g : Block) :=
  shortRows A gs (localPoly g.left) (localPoly g.right) g.g g.basis hints

def reduced (A : Autos n r) (gs : List ℕ) (hints : List ℕ) (g : Block) :=
  (rows1 A gs hints g).flatten

lemma rows1_flatten (A : Autos n r) (gs : List ℕ) (hints : List ℕ) (g : Block) :
    (rows1 A gs hints g).flatten = reduced A gs hints g := rfl

lemma avg_reduced (A : Autos n r) (s : Fin n → Slot m ℂ 1) (h : A.Valid)
    (gs hints : List ℕ) (g : Block) (ok : g.basis.all (symmetric A gs) = true) :
    A.avg s g.expansion = A.avg s (reduced A gs hints g) := by
  obtain ⟨l,r,xs,t⟩ := g
  change xs.all (symmetric A gs) = true at ok
  change A.avg s (contribution (localPoly l) (localPoly r) t xs) =
    A.avg s (shortRows A gs (localPoly l) (localPoly r) t xs hints).flatten
  induction t generalizing xs hints with
  | nil => rfl
  | cons row t ih =>
    cases row with
    | nil => rfl
    | cons p u =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [List.all_cons,Bool.and_eq_true] at ok
        have inv := ((invariant_of_check ok.1).scale p).append ((inv_mix u xs ok.2).scale 2)
        rw [contribution,shortRows,List.flatten_cons,A.avg_add,A.avg_add,avg_short s h _ inv,ih _ _ ok.2]

end UI4.Small.Cert.Fast
