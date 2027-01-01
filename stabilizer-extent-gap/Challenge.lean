module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
@[expose] public section
open Classical Filter Topology
namespace ExtentGap

abbrev Bits (n : Nat) := Fin n → Bool

def add {n} (x y : Bits n) : Bits n := fun i => x i ^^ y i

def diff {n} (a : Bits n) (f : Bits n → Bool) (x : Bits n) :=
  f x ^^ f (add x a)

def Quadratic {n} (f : Bits n → Bool) :=
  ∀ a b c x, diff c (diff b (diff a f)) x = false

def sign (b : Bool) : Int := if b then -1 else 1

def pairAdd {n m} (x y : Bits n × Bits m) := (add x.1 y.1, add x.2 y.2)

def Affine {α : Type} (op : α → α → α) {k} (e : Bits k → α) :=
  (∀ x y, e x = e y → x = y) ∧
  ∀ x y z, e (add (add x y) z) = op (op (e x) (e y)) (e z)

variable {α : Type}

def scale (n : ℕ) : ℝ := (Real.sqrt (2 ^ n))⁻¹

def phase (b : Bool) : ℂ := sign b

def Stabilizer (op : α → α → α) (s : α → ℂ) : Prop :=
  ∃ (k : ℕ) (e : Bits k → α) (l q : Bits k → Bool),
    Affine op e ∧ (∀ x y, l (add x y) = (l x ^^ l y)) ∧ Quadratic q ∧
    (∀ x, s (e x) = scale k * phase (q x) * (if l x then Complex.I else 1)) ∧
    ∀ p, p ∉ Set.range e → s p = 0

def costs (op : α → α → α) (v : α → ℂ) : Set ℝ :=
  {r | ∃ (k : ℕ) (s : Fin k → α → ℂ) (c : Fin k → ℂ),
    (∀ i, Stabilizer op (s i)) ∧ (∀ p, v p = ∑ i, c i * s i p) ∧
    r = ∑ i, ‖c i‖}

def extent (op : α → α → α) (v : α → ℂ) : ℝ := (sInf (costs op v)) ^ 2

variable [Fintype α]

def pairing (v w : α → ℂ) := ∑ x, star (v x) * w x

def tensor {m n} (u : Bits m → ℂ) (v : Bits n → ℂ) (p : Bits m × Bits n) :=
  u p.1 * v p.2

def ratio {m n} (u : Bits m → ℂ) (v : Bits n → ℂ) :=
  extent add u * extent add v / extent pairAdd (tensor u v)

def ratios (m n : ℕ) : Set ℝ :=
  {r | ∃ (u : Bits m → ℂ) (v : Bits n → ℂ),
    pairing u u = 1 ∧ pairing v v = 1 ∧ r = ratio u v}

def gap (n : ℕ) := sSup (ratios n n)

theorem bounds (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ)^((n : ℝ) - 4 * ((10 : ℝ)^80 + 6) * Real.sqrt n) ≤ gap n ∧
    gap n ≤ 9604 * 2^n / ((n : ℝ) + 1)^2 :=
  by sorry

theorem unequalWidths {m n : ℕ} (u : Bits m → ℂ) (v : Bits n → ℂ) :
    ratio u v ≤ 9604 * 2^(min m n) / ((min m n : ℕ) + (1 : ℝ))^2 :=
  by sorry

theorem limits :
    Tendsto (fun n => (gap n) ^ (1 / (n : ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n => gap n / 2 ^ n) atTop (𝓝 0) :=
  by sorry

theorem maximum (n : ℕ) : gap n ∈ ratios n n :=
  by sorry

end ExtentGap
