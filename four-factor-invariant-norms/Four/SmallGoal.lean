module

public import Four.Bridge
public import UI4.Gram
public import UI4.Cutoff

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}

def bill (s : Slot m ℂ 1) : ℝ :=
  tr (s.D * ((20:ℝ) • s.X^3 + (78:ℝ) • s.k - (46:ℝ) • s.k^2 + (16:ℝ) • s.k^3)) +
  tr (s.W * ((20:ℝ) • s.h^3 + (55:ℝ) • s.h^2 + (60:ℝ) • s.h)) + 8 * tr (s.D*s.W)

def score (T : (Fin n → Mat m ℂ) → Fin n → Mat m ℂ) (s : Fin n → Slot m ℂ 1) :=
  20 * ∑ i, tr (((s i).u - (s i).v) * T (fun j => (s j).X) i)

def Goal (m : Type*) [Fintype m] [DecidableEq m] (n : ℕ)
    (T : (Fin n → Mat m ℂ) → Fin n → Mat m ℂ) :=
  ∀ s : Fin n → Slot m ℂ 1, score T s ≤ ∑ i, bill (s i)

def Sharp (m : Type*) [Fintype m] [DecidableEq m] (n : ℕ)
    (T : (Fin n → Mat m ℂ) → Fin n → Mat m ℂ) :=
  ∀ s : Fin n → Slot m ℂ 1, score T s = ∑ i, bill (s i) →
    ∀ i j, i ≠ j → (s i).v = 0 ∧ (s j).X * (s i).u = 0

variable [NeZero n]
def shift (i a : Fin n) : Fin n :=
  if n = 4 then ⟨(i.val ^^^ a.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ else i + a

def coeff (a b c : Fin n) : ℝ :=
  (Gram.numerator n a.val b.val c.val (n == 4) : ℝ) / denom n

def T (X : Fin n → Mat m ℂ) (i : Fin n) : Mat m ℂ :=
  ∑ a, ∑ b, ∑ c, coeff a b c • (X (shift i a) * X (shift i b) * X (shift i c))

end
end UI4.Small
