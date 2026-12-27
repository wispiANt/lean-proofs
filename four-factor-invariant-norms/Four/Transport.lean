module

public import Four.CertOrbit

@[expose] public section
open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]

/-- Each hint specifies a sequence of valid trace identities. No minimality
or uniqueness of the returned representative is required. -/
def fastKey (A : Autos n r) (hint : ℕ) (w : Word) : Word :=
  let t := Autos.normalize (hint/16) w
  A.orient (Autos.index r (hint%8)) (if hint%16 < 8 then t else t.reverse)

theorem fastKey_preserves (A : Autos n r) (s : Fin n → Slot m ℂ 1) (h : A.Valid)
    (hint : ℕ) (w : Word) : A.weight s (fastKey A hint w) = A.weight s w := by
  unfold fastKey Autos.orient
  dsimp only
  rw [A.map_weight s h]
  split <;> simp only [A.weight_rev,A.weight_normalize]

end UI4.Small.Cert
