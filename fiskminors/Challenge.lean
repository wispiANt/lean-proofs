module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public noncomputable section
open Polynomial
namespace Fisk
abbrev P := Polynomial ℝ
abbrev B := Polynomial P
def val (p : P) (z : ℂ) := p.eval₂ Complex.ofRealHom z
def Negative (p : P) := ∀ z : ℂ, val p z = 0 → z.im = 0 ∧ z.re < 0
def Good (p : P) := (∀ k ≤ p.natDegree, 0 < p.coeff k) ∧ Negative p
def Pencil (f g : P) := ∀ x y : ℂ, 0 < x.im → 0 < y.im → val f x + y * val g x ≠ 0
def Stable (F : B) := ∀ x y : ℂ, 0 < x.im → 0 < y.im →
  (F.map (eval₂RingHom Complex.ofRealHom x)).eval y ≠ 0
def Full (F : B) := ∀ j ≤ F.natDegree, (F.coeff j).natDegree = (F.coeff 0).natDegree ∧
  ∀ i ≤ (F.coeff 0).natDegree,
  0 < (F.coeff j).coeff i
def PropTo (f g : P) := ∃ r : ℝ, g = C r * f
def series (n : ℕ) (a : ℕ → ℝ) : P := ∑ k ∈ Finset.range (n+1), monomial k (a k)
def printed (f g : P) := series f.natDegree fun k =>
  f.coeff k * g.coeff (k+1) - f.coeff (k+1) * g.coeff k
def slice (F : B) := series (F.coeff 0).natDegree fun k =>
  (F.coeff 0).coeff k * (F.coeff 1).coeff (k+1) -
  (F.coeff 1).coeff k * (F.coeff 0).coeff (k+1)
def D (f g : P) := series f.natDegree fun k =>
  f.coeff (k+1) * g.coeff k - f.coeff k * g.coeff (k+1)
def delta (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | i+1 => w (i+1) - w i
def Dw (w : ℕ → ℝ) (f g : P) := series f.natDegree fun k =>
  ∑ j ∈ Finset.range (k+1), w j *
    (f.coeff (k+1+j) * g.coeff (k-j) - f.coeff (k-j) * g.coeff (k+1+j))
def U (u : ℕ → ℝ) (h : P) := series h.natDegree fun k =>
  ∑ j ∈ Finset.range (k+1), u j * h.coeff (k-j) * h.coeff (k+j)
def Pairs (w : ℕ → ℝ) := ∀ f g, Good f → Good g → Pencil f g → ¬ PropTo f g → Good (Dw w f g)
def Singles (u : ℕ → ℝ) := ∀ h, Good h → Good (U u h)
def Tests (u : ℕ → ℝ) := ∀ n : ℕ, Negative (U u ((1+X)^n))
def witnessF : P := 1 + C 2 * X
def witnessG : P := 1 + X
def witnessB : B := C witnessF + X * C witnessG

theorem question5 : Good witnessF ∧ Good witnessG ∧ Pencil witnessF witnessG ∧
    printed witnessF witnessG = -1 ∧ ¬ Good (printed witnessF witnessG) := by sorry
theorem question6 : Full witnessB ∧ Stable witnessB ∧ slice witnessB = -1 ∧
    ¬ Good (slice witnessB) := by sorry
theorem corrected (f g : P) (hf : Good f) (hg : Good g) (hp : Pencil f g) :
    printed f g = -D f g ∧ (D f g = 0 ↔ PropTo f g) ∧
    (¬ PropTo f g → (D f g).natDegree + 1 = f.natDegree ∧ Good (D f g)) := by sorry
theorem weighted (w : ℕ → ℝ) (hw : w 0 = 1) :
    (Pairs w ↔ Singles (delta w)) ∧ (Singles (delta w) ↔ Tests (delta w)) := by sorry
theorem interlacing (w : ℕ → ℝ) (hw : w 0 = 1) (ht : Tests (delta w))
    (f g : P) (hf : Good f) (hg : Good g) (hp : Pencil f g) (hn : ¬ PropTo f g) :
    Pencil (U (delta w) f) (Dw w f g) := by sorry
theorem correctedSlice (F : B) (hs : Stable F)
    (hc : ∀ i j, 0 ≤ (F.coeff j).coeff i) :
    let f := F.coeff 0
    let g := F.coeff 1
    slice F = -D f g ∧ (D f g = 0 ↔ f = 0 ∨ PropTo f g) ∧
    (D f g ≠ 0 → (D f g).natDegree + 1 = f.natDegree ∧
      (∀ k, 0 ≤ (D f g).coeff k) ∧
      ∀ z : ℂ, val (D f g) z = 0 → z.im = 0 ∧ z.re ≤ 0) := by sorry
end Fisk
