module

public import Four.CertSound
public import Four.Transport

@[expose] public section
open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r]

def orient (A : Autos n r) : ℕ → Poly → Poly
  | _, [] => []
  | u, (c,w)::p => (c,fastKey A (u%256) w)::orient A (u/256) p

def digest (A : Autos n r) (u : ℕ) (p : Poly) := sort (orient A u p)

lemma avg_digest {m : Type*} [Fintype m] [DecidableEq m]
    (A : Autos n r) (s : Fin n → Slot m ℂ 1) (h : A.Valid) (u : ℕ) (p : Poly) :
    A.avg s (digest A u p) = A.avg s p := by
  simp only [digest,sort,A.avg_value,val_sort_aux]
  induction p generalizing u with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c,w⟩ := t
    rw [orient,value_cons,value_cons,fastKey_preserves A s h,ih]

end UI4.Small.Cert.Fast
