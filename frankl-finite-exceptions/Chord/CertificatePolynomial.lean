module

import all Mathlib.Basic.Real.Basic
public import Chord.PackedRectangleEnclosures

@[expose] public section

/-! A certificate polynomial is evaluated both on the real kernel
variables and on their packed rational enclosures. -/

namespace Chord.Packing.PackedRationalRectangle

inductive CertificatePolynomial (ι : Type) where
  | input (i : ι)
  | scalar (q : ℚ)
  | add (p q : CertificatePolynomial ι)
  | neg (p : CertificatePolynomial ι)
  | mul (p q : CertificatePolynomial ι)

namespace CertificatePolynomial

variable {ι : Type}

instance : Add (CertificatePolynomial ι) := ⟨.add⟩
instance : Neg (CertificatePolynomial ι) := ⟨.neg⟩
instance : Sub (CertificatePolynomial ι) := ⟨fun p q => .add p (.neg q)⟩
instance : Mul (CertificatePolynomial ι) := ⟨.mul⟩
instance (n : ℕ) : OfNat (CertificatePolynomial ι) n := ⟨.scalar n⟩
instance : Pow (CertificatePolynomial ι) ℕ :=
  ⟨fun p n => Nat.rec (.scalar 1) (fun _ q => .mul q p) n⟩

noncomputable def realValue (f : ι → ℝ) : CertificatePolynomial ι → ℝ
  | .input i => f i
  | .scalar q => q
  | .add p q => realValue f p+realValue f q
  | .neg p => -realValue f p
  | .mul p q => realValue f p*realValue f q

def enclosure (e : ι → Enclosure) : CertificatePolynomial ι → Enclosure
  | .input i => e i
  | .scalar q => .constant q
  | .add p q => (enclosure e p).add (enclosure e q)
  | .neg p => (enclosure e p).neg
  | .mul p q => (enclosure e p).mul (enclosure e q)

theorem enclosure_validAt (p : CertificatePolynomial ι) {s X Y : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : ι → ℝ} {e : ι → Enclosure} (h : ∀ i, (e i).ValidAt s X Y (f i)) :
    (p.enclosure e).ValidAt s X Y (p.realValue f) := by
  induction p with
  | input i => exact h i
  | scalar q => exact Enclosure.constant_validAt q s X Y
  | add p q hp hq => exact hp.add hq hx hy
  | neg p hp => exact hp.neg
  | mul p q hp hq => exact hp.mul hq hs hs'

@[simp] theorem realValue_add (p q : CertificatePolynomial ι) (f : ι → ℝ) :
    (p+q).realValue f = p.realValue f+q.realValue f := rfl

@[simp] theorem realValue_neg (p : CertificatePolynomial ι) (f : ι → ℝ) :
    (-p).realValue f = -p.realValue f := rfl

@[simp] theorem realValue_sub (p q : CertificatePolynomial ι) (f : ι → ℝ) :
    (p-q).realValue f = p.realValue f-q.realValue f := by
  rw [sub_eq_add_neg]
  rfl

@[simp] theorem realValue_mul (p q : CertificatePolynomial ι) (f : ι → ℝ) :
    (p*q).realValue f = p.realValue f*q.realValue f := rfl

@[simp] theorem realValue_literal (n : ℕ) (f : ι → ℝ) :
    (OfNat.ofNat (α := CertificatePolynomial ι) n).realValue f = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = (n : ℝ)
  exact Rat.cast_natCast n

theorem realValue_pow (p : CertificatePolynomial ι) (n : ℕ) (f : ι → ℝ) :
    (p^n).realValue f = (p.realValue f)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change (p^n).realValue f*p.realValue f = _
    rw [ih,pow_succ]

end CertificatePolynomial
end Chord.Packing.PackedRationalRectangle
