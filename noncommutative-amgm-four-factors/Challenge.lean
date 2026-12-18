module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

-- Stable witnesses for numerals shared by definitions in separate solution modules.
-- Otherwise Lean can reuse a different declaration's auxiliary proof in Challenge.
namespace AMGMNumerals
scoped instance two : Nat.AtLeastTwo 2 := by infer_instance
scoped instance three : Nat.AtLeastTwo 3 := by infer_instance
scoped instance four : Nat.AtLeastTwo 4 := by infer_instance
scoped instance sixteen : Nat.AtLeastTwo 16 := by infer_instance
scoped instance fortyThree : Nat.AtLeastTwo 43 := by infer_instance
scoped instance eighteenFortyNine : Nat.AtLeastTwo 1849 := by infer_instance
end AMGMNumerals

section
namespace Cubic
noncomputable section
open scoped AMGMNumerals in
/-- Fraction of ordered triples with distinct indices. -/
def coeff (n : ℕ) : ℝ := ((n : ℝ) - 1) * (n - 2 : ℝ) / (n : ℝ)^2

end
end Cubic
end

section
/-! Numerical constants. -/

namespace Zhang
noncomputable section
open scoped AMGMNumerals in
/-- `k = 4/27`. -/
def k : ℝ := 4/27
open scoped AMGMNumerals in
/-- `γ = 16/43`. -/
def γ : ℝ := 16/43
open scoped AMGMNumerals in
/-- `δ = 88/1849`. -/
def δ : ℝ := 88/1849

end
end Zhang

namespace Recht
noncomputable section
open scoped AMGMNumerals in
/-- `rate n = (n-1)(n-2)(n-3)/n³ = n(n-1)(n-2)(n-3)/n⁴`. -/
def rate (n : ℕ) : ℝ := ((n:ℝ)-1)*(n-2 : ℝ)*(n-3 : ℝ)/(n:ℝ)^3

end
end Recht
end

section
/-! The count of ordered quadruples. -/

namespace Recht
noncomputable section
open scoped AMGMNumerals in
/-- The number `n(n-1)(n-2)(n-3)` of ordered quadruples of distinct indices. -/
def count (n : ℕ) : ℝ := (n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)

end
end Recht
end

section
/-! The common matrix type, total and cubic expansion. -/

namespace Zhang
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]

/-- Square matrices indexed by `n` with entries in `K`. -/
abbrev Mat (n K : Type*) := Matrix n n K
end Zhang

open Zhang Finset
noncomputable section
namespace Recht
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

/-- The sum `S A = Σ_i A_i`. -/
def S (A : Fin n → Mat d K) := ∑ i, A i
end Recht

namespace Recht
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable (A : Fin n → Mat m K)

abbrev rest (j : Fin n) := univ.erase j

def T := ∑ i, A i * A i

def U := ∑ i, A i * A i * A i

def V := ∑ i, A i * S A * A i
open scoped AMGMNumerals in
def F₃ := S A * S A * S A - S A * T A - T A * S A - V A + (2:ℝ) • U A
end Recht
end
end

section
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder

namespace Recht.Two
noncomputable section
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]

variable {X : Mat d K}

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i

section
variable {dim : Type*} [Fintype dim] (d : dim → ℝ)

def order : Fin (Fintype.card dim) ≃ dim :=
  let e := (Fintype.equivFin dim).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

def seq (f : dim → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card dim then f (order d ⟨i,h⟩) else 0

def desc := seq d d

end

def fan (f : d → ℝ) (k : ℕ) := pref (min k (Fintype.card d)) (desc f)

def ky (h : X.IsHermitian) (k : ℕ) := fan (fun i => |h.eigenvalues i|) k

def negative (h : X.IsHermitian) (k : ℕ) := fan (fun i => max (-h.eigenvalues i) 0) k

def kyFanNorm (X : Mat d K) (k : ℕ) :=
  ky (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian k
open scoped AMGMNumerals in
/-- Negative part on Hermitian matrices, via the Gram square root. -/
def negPart (X : Mat d K) := (1/2:ℝ) • (CFC.sqrt (Xᴴ * X) - X)

end
end Recht.Two
end

section
/-! Euclidean operators, the sharp lower endpoint and the intertwining error. -/

noncomputable section
namespace Zhao
variable {K : Type} [RCLike K] {n d : ℕ}

abbrev V (K : Type) [RCLike K] (d : ℕ) := EuclideanSpace K (Fin d)

abbrev Op (K : Type) [RCLike K] (d : ℕ) := V K d →L[K] V K d
open scoped AMGMNumerals in
def endpoint (m : ℕ) : ℝ := (m - 1 : ℝ) / (4 * m)

def error (A : Op K d) (B : Op K n) (T : V K n →ₗᵢ[K] V K d) :=
  ‖A.comp T.toContinuousLinearMap - T.toContinuousLinearMap.comp B‖
end Zhao
end
end

section
noncomputable section
namespace UI4
open scoped AMGMNumerals in
def weight (x e : ℝ) :=
  let k := max (1-x) 0
  let h := max (x-1) 0
  e * (20*x^4 + x*(78*k - 46*k^2 + 16*k^3) + 8*k^2) +
  (1-e) * (x*(20*h^3 + 55*h^2 + 60*h) + 8*(h^2+2*h))
end UI4
end
end

section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace Zhang
noncomputable section
open scoped AMGMNumerals in
/-- `p = 1/2 + 2k`, the eigenvalue of `P` in the upper extremizer. -/
def p : ℝ := 43/54
open scoped AMGMNumerals in
/-- The sharp upper constant `c = p²/4` for `4 block`. -/
def c : ℝ := 1849/11664

/-- `f t = t³(1 - t) + k t`; the sharp lower constant for `4 block` is `f r`. -/
def f (t : ℝ) := t^3*(1-t)+k*t

/-- `r` is the root of `4r³ - 3r² = k` in `(4/5, 1)`. -/
structure Root (r : ℝ) : Prop where
  lo : 4/5 < r
  hi : r < 1
  eq : 4*r^3-3*r^2 = k

/-- The root exists and is unique. -/
theorem block_root_unique : ∃! r, Root r := sorry
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M N : Mat n K} {x : n → K} {r : ℝ}

/-- Zhang's block `A(BC + CB)D + D(BC + CB)A`. -/
def block (A B C D : Mat n K) := A*(B*C+C*B)*D+D*(B*C+C*B)*A

/-- The block in the variables `P = A + D`, `E = A - D`, `Q = B + C`, `F = B - C`:
`word P E Q F = 4 block A B C D`. -/
def word (P E Q F : Mat n K) := P*(Q*Q-F*F)*P-E*(Q*Q-F*F)*E

/-- The constraints `0 ≤ A, B, C, D` and `A + B + C + D ≤ I` in the variables `P, E, Q, F`. -/
structure Data (P E Q F : Mat n K) : Prop where
  pp : 0 ≤ P
  qq : 0 ≤ Q
  pe : 0 ≤ P+E
  me : 0 ≤ P-E
  qf : 0 ≤ Q+F
  mf : 0 ≤ Q-F
  slack : 0 ≤ 1-P-Q

/-- A PSD certificate with the implications of vanishing on a test vector. -/
structure Cert (M : Mat n K) (C : (n → K) → Prop) : Prop where
  pos : 0 ≤ M
  kill : ∀ x, M *ᵥ x = 0 → C x

/-- Sharp Löwner bounds `-f(r) I ≤ 4 block ≤ c I` when `A + B + C + D ≤ I`. -/
theorem block_lowner_bounds {A B C D : Mat n K} (hr : Root r)
    (a : 0 ≤ A) (b : 0 ≤ B) (g : 0 ≤ C) (h : 0 ≤ D) (s : A+B+C+D ≤ 1) :
    -(f r • (1 : Mat n K)) ≤ (4:ℝ) • block A B C D ∧
    (4:ℝ) • block A B C D ≤ c • (1 : Mat n K) := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M A B C D : Mat n K} {r t : ℝ}

/-- The general sharp bounds, homogeneous of degree four in the sum. -/
theorem block_sharp_bounds (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 ∧
    -(f r / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) ≤ block A B C D ∧
    block A B C D ≤ (c / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) := sorry

/-- The sharp operator norm bound. -/
theorem block_norm_bound (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

/-- Actions in the basis x, y = Ex, z = Fx. -/
structure LowerFrame (P E Q F : Mat n K) (r : ℝ) (x y z : n → K) : Prop where
  nz : x ≠ 0
  px : P *ᵥ x = r • x
  py : P *ᵥ y = (1/3:ℝ) • y
  pz : P *ᵥ z = 0
  ex : E *ᵥ x = y
  ey : E *ᵥ y = (r/3) • x
  ez : E *ᵥ z = 0
  qx : Q *ᵥ x = (1-r) • x
  qy : Q *ᵥ y = (2/3:ℝ) • y
  qz : Q *ᵥ z = z
  fx : F *ᵥ x = z
  fy : F *ᵥ y = 0
  fz : F *ᵥ z = (1-r) • x

/-- `α = 11/86`. -/
def α : ℝ := 11/86

/-- Actions in the basis x, y = Ex, z = Fy, w = Qx - αx. -/
structure UpperFrame (P E Q F : Mat n K) (x y z w : n → K) : Prop where
  nz : x ≠ 0
  px : P *ᵥ x = p • x
  py : P *ᵥ y = (2/3:ℝ) • y
  pz : P *ᵥ z = 0
  pw : P *ᵥ w = 0
  ex : E *ᵥ x = y
  ey : E *ᵥ y = (2*p/3) • x
  ez : E *ᵥ z = 0
  ew : E *ᵥ w = 0
  qx : Q *ᵥ x = α • x + w
  qy : Q *ᵥ y = (1/3:ℝ) • y
  qz : Q *ᵥ z = z
  qw : Q *ᵥ w = δ • x + γ • w
  fx : F *ᵥ x = 0
  fy : F *ᵥ y = z
  fz : F *ᵥ z = (1/3:ℝ) • y
  fw : F *ᵥ w = 0
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

/-- The inner product `⟪x, y⟫ = Σ conj(x_i) y_i`. -/
def ip (x y : n → K) := star x ⬝ᵥ y

/-- The lower frame vectors are orthogonal, with `|y|² = (r/3)|x|²` and `|z|² = (1-r)|x|²`. -/
theorem LowerFrame.orthogonal (a : LowerFrame P E Q F r x y z) (d : Data P E Q F)
    (hr : Root r) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip y z = 0 ∧
    ip y y = (r/3) • ip x x ∧ ip z z = (1-r) • ip x x := sorry

/-- The upper frame vectors are orthogonal, with the stated squared lengths. -/
theorem UpperFrame.orthogonal (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip x w = 0 ∧ ip y z = 0 ∧ ip y w = 0 ∧ ip z w = 0 ∧
    ip y y = (2*p/3) • ip x x ∧ ip z z = (1/3:ℝ) • ip y y ∧ ip w w = δ • ip x x := sorry

/-- Common invariance of a predicate under all four operators. -/
def Stable (P E Q F : Mat n K) (W : (n → K) → Prop) :=
  ∀ v, W v → W (P *ᵥ v) ∧ W (E *ᵥ v) ∧ W (Q *ᵥ v) ∧ W (F *ᵥ v)

/-- The orthogonal complement of a lower frame is invariant under `P, E, Q, F`. -/
theorem LowerFrame.reducing (a : LowerFrame P E Q F r x y z) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0) := sorry

/-- The orthogonal complement of an upper frame is invariant under `P, E, Q, F`. -/
theorem UpperFrame.reducing (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0 ∧ ip w v = 0) := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder

namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F : Mat n K} {r : ℝ}

/-- The rank-one matrix `a v vᵀ`. -/
def ray (a : ℝ) (v : n → ℝ) := a • vecMulVec v v
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section

/-- The lower constant is attained in dimension three, with sum equal to `I`. -/
theorem lower_endpoint_attained {r : ℝ} (hr : Root r) :
    ∃ A B C D : Mat (Fin 3) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D = 1 ∧
      ‖block A B C D‖ = f r / 4 ∧ -f r ∈ spectrum ℝ ((4:ℝ) • block A B C D) := sorry

/-- The upper constant is attained in dimension four, with a sum of norm one. -/
theorem upper_endpoint_attained :
    ∃ A B C D : Mat (Fin 4) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D ≤ 1 ∧
      ‖A+B+C+D‖ = 1 ∧ c ∈ spectrum ℝ ((4:ℝ) • block A B C D) := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] (K : Type*) [RCLike K]

/-- The lower constant is attained over `ℝ` and over `ℂ`, with `P + Q = I`. -/
theorem lower_endpoint_attained_over {r : ℝ} (hr : Root r) :
    ∃ P E Q F : Mat (Fin 3) K, Data P E Q F ∧ P+Q = 1 ∧ ‖word P E Q F‖ = f r := sorry

/-- The upper constant is attained over `ℝ` and over `ℂ`, with `‖P + Q‖ = 1`. -/
theorem upper_endpoint_attained_over :
    ∃ P E Q F : Mat (Fin 4) K, Data P E Q F ∧ c ∈ spectrum ℝ (word P E Q F) ∧
      (1:ℝ) ∈ spectrum ℝ (P+Q) := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}
variable {A B C D : Mat n K}

/-- The operator norm extremizers for sums bounded by the identity. -/
theorem norm_equality_iff_frame (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    ‖block A B C D‖ = f r / 4 ↔
      ∃ x y z, LowerFrame (A+D) (A-D) (B+C) (B-C) r x y z := sorry

/-- Sharpness on the upper side means that the upper endpoint is an eigenvalue. -/
theorem upper_equality_iff_frame (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    c / 4 ∈ spectrum ℝ (block A B C D) ↔
      ∃ x y z w, UpperFrame (A+D) (A-D) (B+C) (B-C) x y z w := sorry

/-- Norm equality needs dimension at least three. -/
theorem norm_equality_dimension (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : ‖block A B C D‖ = f r / 4) : 3 ≤ Fintype.card n := sorry

/-- Upper equality needs dimension at least four and a sum different from `I`. -/
theorem upper_equality_dimension (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : c / 4 ∈ spectrum ℝ (block A B C D)) :
    4 ≤ Fintype.card n ∧ A+B+C+D ≠ 1 := sorry
end
end Zhang
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Zhang.Counterexample
noncomputable section

/-- Real `2 × 2` matrices. -/
abbrev Two := Mat (Fin 2) ℝ
open scoped AMGMNumerals in
/-- `A = (2,1)(2,1)ᵀ/10`. -/
def A : Two := ray (1/10) ![2,1]
open scoped AMGMNumerals in
/-- `B = (1,2)(1,2)ᵀ/10`. -/
def B : Two := ray (1/10) ![1,2]
open scoped AMGMNumerals in
/-- `C = (1,-2)(1,-2)ᵀ/10`. -/
def C : Two := ray (1/10) ![1,-2]
open scoped AMGMNumerals in
/-- `D = (2,-1)(2,-1)ᵀ/10`. -/
def D : Two := ray (1/10) ![2,-1]

/-- The block of the four rank-one matrices. -/
theorem block_value : block A B C D = diagonal ![-24/625,6/625] := sorry

/-- Its operator norm is `24/625`. -/
theorem block_norm : ‖block A B C D‖ = 24/625 := sorry

/-- Four rank-one PSD matrices with sum `I` whose block exceeds `(1 + √2)/64`. -/
theorem rational_two_dimensional :
    (0 ≤ A ∧ A.rank = 1) ∧ (0 ≤ B ∧ B.rank = 1) ∧ (0 ≤ C ∧ C.rank = 1) ∧
    (0 ≤ D ∧ D.rank = 1) ∧ A+B+C+D = 1 ∧
    (1+Real.sqrt 2)/64 * ‖A+B+C+D‖^4 < ‖block A B C D‖ := sorry
end
end Zhang.Counterexample
open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Recht
noncomputable section
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

/-- Ordered products with four distinct indices, grouped by the two inner indices. -/
def F₄ (A : Fin n → Mat d K) :=
  ∑ j, ∑ k, ∑ i, ∑ l,
    if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then
      A i * A j * A k * A l else 0

/-- `x` is a common eigenvector of all `A_i` with eigenvalue `1/n`. -/
def Common (A : Fin n → Mat d K) (x : d → K) :=
  ∀ i, A i *ᵥ x = (1/(n:ℝ)) • x

/-- Löwner bounds `-rate n I ≤ F₄ A ≤ rate n I` with their equality vectors. -/
structure Bounds (A : Fin n → Mat d K) : Prop where
  upper : Cert (rate n • (1 : Mat d K) - F₄ A) (Common A)
  lower : Cert (rate n • (1 : Mat d K) + F₄ A) (fun x => x = 0)
end
end Recht
open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Recht
noncomputable section
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

/-- The average of the ordered products with four distinct indices. -/
def withoutReplacement (A : Fin n → Mat m K) := (count n)⁻¹ • F₄ A

/-- `(S A / n)^4`, the average of all ordered products of four factors. -/
def withReplacement (A : Fin n → Mat m K) := ((1/(n:ℝ)) • S A)^4

/-- The zero sum includes the zero-dimensional case. Otherwise a common top
direction for the sum must split its eigenvalue equally among all inputs. -/
def Extremal (A : Fin n → Mat m K) :=
  S A = 0 ∨ ∃ x : m → K, x ≠ 0 ∧ ∀ i, A i *ᵥ x = (‖S A‖ / n) • x

/-- `withReplacement A` is the average over all ordered quadruples. -/
theorem with_replacement_expansion (A : Fin n → Mat m K) : withReplacement A =
    ((n:ℝ)^4)⁻¹ • ∑ i, ∑ j, ∑ k, ∑ l, A i * A j * A k * A l := sorry

/-- Four-factor Recht–Ré for real or complex PSD matrices, with equality. -/
theorem four_factor (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖withoutReplacement A‖ ≤ ‖withReplacement A‖ ∧
      (‖withoutReplacement A‖ = ‖withReplacement A‖ ↔ Extremal A) := sorry

/-- The unnormalized form `‖F₄ A‖ ≤ rate n ‖S A‖⁴`, with equality. -/
theorem four_factor_unnormalized (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖F₄ A‖ ≤ rate n * ‖S A‖^4 ∧ (‖F₄ A‖ = rate n * ‖S A‖^4 ↔ Extremal A) := sorry

/-- Both Löwner bounds for `S A ≤ I`. -/
theorem four_factor_lowner (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) :
    Bounds A := sorry
end
end Recht
end

section
open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Cubic
open Recht
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable (A : Fin n → Mat d K)
def triples := ∑ i, ∑ j ∈ rest i, ∑ k ∈ (rest i).erase j, A i * A j * A k
omit [DecidableEq d] in
theorem triples_eq : triples A = F₃ A := sorry
variable {A} {N : Mat d K → ℝ}
structure Invariant (N : Mat d K → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ N X
  hom : ∀ a : ℝ, 0 ≤ a → ∀ X, N (a • X) = a * N X
  add : ∀ X Y, N (X + Y) ≤ N X + N Y
  unitary : ∀ U V : Mat d K, U ∈ unitaryGroup d K → V ∈ unitaryGroup d K →
    ∀ X, N (U * X * V) = N X
def Normalized (N : Mat d K → ℝ) :=
  ∀ u : d → K, star u ⬝ᵥ u = 1 → N (vecMulVec u (star u)) = 1
theorem bounds (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) {t : ℝ}
    (hs : S A ≤ t • (1 : Mat d K)) :
    -((((n : ℝ)-1)/n) • ((t^2/4) • S A)) ≤ triples A ∧
      triples A ≤ (coeff n * t^2) • S A := sorry
theorem sandwich (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    -((coeff n * ‖S A‖^2) • S A) ≤ triples A ∧
    triples A ≤ (coeff n * ‖S A‖^2) • S A := sorry
theorem Invariant.of_sandwich (g : Invariant N) {X Y : Mat d K}
    (hy : 0 ≤ Y) (lo : -Y ≤ X) (hi : X ≤ Y) : N X ≤ N Y := sorry
theorem Invariant.op_le (g : Invariant N) (h : Normalized N) {X : Mat d K} (hx : 0 ≤ X) :
    ‖X‖ ≤ N X := sorry
theorem operator_norm :
    Invariant (fun X : Mat d K => ‖X‖) ∧ Normalized (fun X : Mat d K => ‖X‖) := sorry
theorem mixed (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (g : Invariant N) :
    N (triples A) ≤ coeff n * ‖S A‖^2 * N (S A) := sorry
theorem normalized (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (g : Invariant N) (h : Normalized N) :
    N (triples A) ≤ coeff n * N (S A)^3 := sorry
theorem zhang {X Y Z : Mat d K} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (g : Invariant N) (h : Normalized N) :
    9 * N (X*Y*Z + X*Z*Y + Y*X*Z + Y*Z*X + Z*X*Y + Z*Y*X) ≤ 2 * N (X+Y+Z)^3 := sorry
theorem sharp (hn : 3 ≤ n) (i : d) (g : Invariant N) (h : Normalized N) :
    ∃ B : Fin n → Mat d K, (∀ j, 0 ≤ B j) ∧ 0 < N (S B) ∧
      triples B = (coeff n * ‖S B‖^2) • S B ∧
      N (triples B) = coeff n * ‖S B‖^2 * N (S B) ∧
      N (triples B) = coeff n * N (S B)^3 := sorry
theorem scale_obstruction (K : Type*) [RCLike K] {a : ℝ} (ha : 0 < a) (hl : a < 1) :
    let M := fun X : Mat (Fin 1) K => a * ‖X‖
    let B := fun _ : Fin 3 => (1 : Mat (Fin 1) K)
    Invariant M ∧ (∀ i, (B i).PosDef) ∧ 2 * M (S B)^3 < 9 * M (triples B) := sorry
end Cubic
end
end
noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
variable {K : Type} [RCLike K] {n d : ℕ}
abbrev basis (K : Type) [RCLike K] (d : ℕ) := EuclideanSpace.basisFun (Fin d) K
def proj (v : V K d) := rankOne K v v
structure Data (A : Fin n → Op K d) : Prop where
  pos : ∀ i, (A i).IsPositive
  total : ∀ x, ∑ i, re ⟪x,A i x⟫_K ≤ ‖x‖^2
def loss (A : Fin n → Op K d) (v : V K d) :=
  ∑ i, ‖A i v‖^2 - ‖∑ i, A i v‖^2
def perp (v : V K d) : Op K d := 1 - proj v
def vec (K : Type) [RCLike K] (q : Fin n → ℝ) : V K n :=
  ∑ i, (q i : K) • basis K n i
def flat (K : Type) [RCLike K] (n : ℕ) := vec K (fun _ : Fin n => Real.sqrt (1/(n:ℝ)))
def scaleFlat (K : Type) [RCLike K] (n : ℕ) (z : ℝ) : Op K n :=
  perp (flat K n) + (Real.sqrt z : K) • proj (flat K n)
def u (K : Type) [RCLike K] (n : ℕ) (z : ℝ) (i : Fin n) :=
  scaleFlat K n z (basis K n i)
def model (K : Type) [RCLike K] (n : ℕ) (z : ℝ) (i : Fin n) := proj (u K n z i)

section
variable {A : Fin n → Op K d} {v : V K d}
theorem fixed_dimension (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : Data A) (hv : ‖v‖ = 1) :
    loss A v ≤ endpoint (min n d) := sorry
theorem attainment (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (A : Fin n → Op K d) (v : V K d), Data A ∧ ‖v‖ = 1 ∧
      loss A v = endpoint (min n d) := sorry
theorem reducing_block (hn : 2 ≤ n) (ha : Data A) (hv : ‖v‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/(8*(n:ℝ)))
    (hl : endpoint n - δ^2 ≤ loss A v) :
    ∃ T : V K n →ₗᵢ[K] V K d, T (flat K n) = v ∧
      ∀ i, error (A i) (model K n (1/2) i) T ≤ 60*n*δ := sorry
theorem model_loss (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    loss (model K n z) (flat K n) = (1-1/(n:ℝ))*z*(1-z) := sorry
theorem model_deficit (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    endpoint n - loss (model K n z) (flat K n) = (1 - 1/(n:ℝ)) * (z-1/2)^2 := sorry
theorem model_error (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z)
    (T : V K n →ₗᵢ[K] V K n) (i : Fin n) :
    |z-1/2| / n ≤ error (model K n z i) (model K n (1/2) i) T := sorry
theorem optimal_exponent (hn : 2 ≤ n) {α C ε : ℝ} (hα : 1/2 < α) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∃ (A : Fin n → Op K n) (v : V K n) (δ : ℝ),
      Data A ∧ ‖v‖ = 1 ∧ 0 < δ ∧ δ ≤ 1/(8*(n:ℝ)) ∧
      0 < endpoint n - loss A v ∧ endpoint n - loss A v ≤ δ^2 ∧
      endpoint n - loss A v < ε ∧
      ∀ (T : V K n →ₗᵢ[K] V K n) (i : Fin n),
        C * (endpoint n - loss A v) ^ α < error (A i) (model K n (1/2) i) T := sorry
end
abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K
abbrev op (K : Type) [RCLike K] (d : ℕ) :=
  Matrix.toEuclideanCLM (𝕜 := K) (n := Fin d)
def ordered (A : Fin n → Mat K d) := ∑ i, ∑ j ∈ univ.erase i, A i * A j
variable {A : Fin n → Mat K d}
theorem lower_bound (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i) (hs : ∑ i, A i ≤ 1) :
    (-endpoint (min n d)) • (1 : Mat K d) ≤ ordered A := sorry
theorem lower_attained (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (A : Fin n → Mat K d) (v : V K d),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ 1 ∧ ‖v‖ = 1 ∧
      op K d (ordered A) v = (-endpoint (min n d) : ℝ) • v := sorry
theorem scaled_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    {r : ℝ} (hr : 0 < r) (hs : ∑ i, A i ≤ r • (1 : Mat K d)) :
    (-(r^2 * endpoint (min n d))) • (1 : Mat K d) ≤ ordered A := sorry
theorem scaled_attained (hn : 2 ≤ n) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ (A : Fin n → Mat K d) (v : V K d),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ r • (1 : Mat K d) ∧ ‖v‖ = 1 ∧
      op K d (ordered A) v = (-(r^2 * endpoint (min n d))) • v := sorry
theorem zhao_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    (hs : ∑ i, A i ≤ (n:ℝ) • (1 : Mat K d)) :
    (-((n:ℝ)^2 * endpoint (min n d))) • (1 : Mat K d) ≤ ordered A := sorry
theorem average_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    (hs : ∑ i, A i ≤ (n:ℝ) • (1 : Mat K d)) :
    (-((n:ℝ)^2 * endpoint (min n d)) / (n*(n-1:ℝ))) • (1 : Mat K d) ≤
      ((n:ℝ)*(n-1:ℝ))⁻¹ • ordered A := sorry
theorem gap (hd : 1 ≤ d) (h : d < n) :
    endpoint n - endpoint (min n d) = ((n:ℝ)-d)/(4*n*d) := sorry
theorem matrix_reducing_block (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : ∑ i, A i ≤ 1)
    {v : V K d} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/(8*(n:ℝ)))
    (hl : re ⟪v,op K d (ordered A) v⟫_K ≤ -endpoint n + δ^2) :
    ∃ T : V K n →ₗᵢ[K] V K d, T (flat K n) = v ∧
      ∀ i, error (op K d (A i)) (model K n (1/2) i) T ≤ 60*n*δ := sorry
theorem matrix_optimal_exponent (hn : 2 ≤ n) {α C ε : ℝ} (hα : 1/2 < α)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (A : Fin n → Mat K n) (v : V K n) (δ : ℝ),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ 1 ∧ ‖v‖ = 1 ∧ 0 < δ ∧ δ ≤ 1/(8*(n:ℝ)) ∧
      let g := endpoint n + re ⟪v,op K n (ordered A) v⟫_K
      0 < g ∧ g ≤ δ^2 ∧ g < ε ∧
      ∀ (T : V K n →ₗᵢ[K] V K n) (i : Fin n),
        C * g ^ α < error (op K n (A i)) (model K n (1/2) i) T := sorry
end Zhao
end

namespace Recht.Two
noncomputable section
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q : Mat d K} {k n : ℕ} {A : Fin n → Mat d K}
def tr (X : Mat d K) : ℝ := RCLike.re X.trace
structure Proj (P : Mat d K) : Prop where
  adj : Pᴴ = P
  sq : P * P = P
def avg (n : ℕ) := (n : ℝ)⁻¹
def rate₂ (n : ℕ) := 1 - avg n
def Z (A : Fin n → Mat d K) (i : Fin n) := A i - avg n • S A
def F₂ (A : Fin n → Mat d K) := ∑ i, ∑ j, if i = j then 0 else A i * A j
def T (A : Fin n → Mat d K) := (rate₂ n)⁻¹ • F₂ A
def B (A : Fin n → Mat d K) := S A * S A
-- Hermiticity supplies the eigenvalue arguments in the equality criteria.
theorem bh (ha : ∀ i, 0 ≤ A i) : (B A).IsHermitian := sorry
theorem th (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) : (T A).IsHermitian := sorry
def TopCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧ tr (P*B A) = ky (bh ha) k ∧
    ∀ i, A i * P = avg n • (S A * P)
def δ (j i : Fin n) : ℝ := if j = i then 1 else 0
structure Model (A : Fin n → Mat d K) (Q : Mat d K) : Prop where
  proj : Proj Q
  reduce : S A * Q = Q * S A
  mean : ∀ i, Q * Z A i * Q = 0
  action : ∀ j i, A j * Z A i * Q = (2 * (δ j i - avg n)) • (A j * S A * Q)
open scoped AMGMNumerals in
def Blocks (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ Q : Mat d K, Model A Q ∧ tr Q = k ∧ (∃ J : Mat d K, S A * Q * J = Q) ∧
    4 * tr (Q * B A) = ky (bh ha) k
structure Invariant (N : Mat d K → ℝ) : Prop where
  nn : ∀ X, 0 ≤ N X
  hom : ∀ c : ℝ, 0 < c → ∀ X, N (c • X) = c * N X
  add : ∀ X Y, N (X+Y) ≤ N X + N Y
  invariant : ∀ (U V : Mat d K), U ∈ unitaryGroup d K → V ∈ unitaryGroup d K →
    ∀ X, N (U * X * V) = N X
variable {N : Mat d K → ℝ}
theorem dominance (g : Invariant N) (a : X.IsHermitian) (b : Y.IsHermitian)
    (h : ∀ k, ky a k ≤ ky b k) : N X ≤ N Y := sorry
theorem recht_re (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) ≤ N ((avg n • S A)^2) := sorry
theorem signed_test (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P) (q : Proj Q) :
    ∃ C : Mat d K, 0 ≤ C ∧ C ≤ 1-P ∧ tr C ≤ tr Q ∧
      tr (P*T A) - tr (Q*T A) ≤ tr (P*B A) + tr (C*B A) / 4 := sorry
theorem comparison (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (th hn ha) k ≤ ky (bh ha) k ∧
    (ky (th hn ha) k = ky (bh ha) k ↔ TopCommon ha k) := sorry
theorem kyFan (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (th hn ha) k ≤ ky (bh ha) k := sorry
theorem singular_eq (h : X.IsHermitian) (k : ℕ) : kyFanNorm X k = ky h k := sorry
theorem negative_eq (h : X.IsHermitian) (k : ℕ) :
    kyFanNorm (negPart X) k = negative h k := sorry
theorem kyFan_averages (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) k ≤ kyFanNorm ((avg n • S A)^2) k := sorry
theorem kyFan_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) k = kyFanNorm ((avg n • S A)^2) k ↔
      TopCommon ha k := sorry
theorem signed_compression (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (p : Proj P) (q : Proj Q) (t : tr Q = k) :
    tr ((P-Q)*T A) ≤ tr (P*B A) + kyFanNorm ((1-P)*B A*(1-P)) k / 4 := sorry
theorem kyFan_signed (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (negPart (T A)) k ≤ kyFanNorm (B A) k / 4 := sorry
theorem trace_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ky (th hn ha) (Fintype.card d) = ky (bh ha) (Fintype.card d) ↔
      ∀ i j, A i = A j := sorry
theorem negative_kyFan (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    negative (th hn ha) k ≤ ky (bh ha) k / 4 := sorry
theorem Model.endpoint (m : Model A Q) (hn : 2 ≤ n) : T A * Q = -(B A * Q) := sorry
theorem negative_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0)
    (hk : k ≤ Fintype.card d) (kp : 1 ≤ k) :
    negative (th hn ha) k = ky (bh ha) k / 4 ↔ Blocks ha k := sorry
theorem Model.copies (m : Model A Q) (ha : ∀ i, 0 ≤ A i) {J : Mat d K}
    (j : S A * Q * J = Q) :
    ∃ V : Fin n → Mat d K, (∀ i, V i * Q = V i) ∧
      (∀ i l, (V i)ᴴ * V l = if i = l then (2 * avg n) • Q else 0) ∧
      ∀ i, V i = A i * Q * J * Q + ((Real.sqrt 2 - 1) * avg n) • Q := sorry
theorem negative_dimension (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0)
    (hk : k ≤ Fintype.card d) (kp : 1 ≤ k)
    (eq : negative (th hn ha) k = ky (bh ha) k / 4) : n * k ≤ Fintype.card d := sorry
theorem negative_sharp (K : Type*) [RCLike K] (hn : 2 ≤ n) (k : ℕ) :
    ∃ A : Fin n → Mat (Fin n × Fin k) K, ∃ ha : ∀ i, 0 ≤ A i,
      negative (th hn ha) k = ky (bh ha) k / 4 ∧ ky (bh ha) k = 4 * k := sorry
theorem scalar_obstruction :
    ∃ a b : ℝ, |(a + b)^2| < 2 * |a*b + b*a| := sorry
theorem arbitrary_norm_fails :
    ∃ (N : Seminorm ℝ (Mat (Fin 2) ℝ)) (A : Fin 2 → Mat (Fin 2) ℝ),
      (∀ X, N X = 0 → X = 0) ∧ (∀ i, 0 ≤ A i) ∧
      N ((avg 2 • S A)^2) < N (((2:ℝ)*(2-1))⁻¹ • F₂ A) := sorry
end
end Recht.Two
noncomputable section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Recht.Two
-- Mirror Norms.Spectral's variable order, including the auxiliary index type.
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]

section
variable {k : ℕ} {dim : Type*} [Fintype dim] (d : dim → ℝ)
def pick (h : k ≤ Fintype.card dim) : Fin k ↪ dim :=
  (Fin.castLEEmb h).trans (order d).toEmbedding
def tops (h : k ≤ Fintype.card dim) := univ.map (pick d h)
end
def diagR (f : d → ℝ) : Mat d K := diagonal (RCLike.ofReal ∘ f)
def spec (U : unitaryGroup d K) (f : d → ℝ) : Mat d K := U.val * diagR f * U.valᴴ
end Recht.Two

namespace Recht
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}
theorem Spos (h : ∀ i, 0 ≤ A i) : 0 ≤ S A := sorry
end Recht

namespace Recht.Three
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {X : Mat d K}
variable {M : Type*} [AddCommGroup M]
def distinct (a b c : Fin n) := a ≠ b ∧ b ≠ c ∧ c ≠ a
instance (a b c : Fin n) : Decidable (distinct a b c) := by unfold distinct; infer_instance
def off (f : Fin n → Fin n → Fin n → M) (a : Fin n) :=
  ∑ b, ∑ c, if distinct a b c then f a b c else 0
theorem ordered₃ (A : Fin n → Mat d K) :
    F₃ A = ∑ a, off (fun i j l => A i * A j * A l) a := sorry
theorem cube_pos (h : 0 ≤ X) : 0 ≤ X^3 := sorry
end Recht.Three

namespace Recht.Three
-- Signed tests also use an auxiliary matrix space.
variable {n : ℕ} {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable [RCLike K] {A : Fin n → Mat d K}
def T₃ (A : Fin n → Mat d K) := (Cubic.coeff n)⁻¹ • F₃ A
theorem th₃ (ha : ∀ i, 0 ≤ A i) : (T₃ A).IsHermitian := sorry
end Recht.Three

namespace Recht.Three
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}
def TopCommon₃ (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧
    tr (P*S A^3) = ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    ∀ i, A i * P = avg n • (S A * P)
def SpectralCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  let h := (Spos ha).posSemidef.isHermitian
  ∃ (P : Mat d K) (t : ℝ), Proj P ∧ tr P = k ∧ 0 ≤ t ∧
    P * spec h.eigenvectorUnitary (fun i => if h.eigenvalues i < t then 1 else 0) = 0 ∧
    (1-P) * spec h.eigenvectorUnitary (fun i => if t < h.eigenvalues i then 1 else 0) = 0 ∧
    ∀ i, A i * P = avg n • (S A * P)
theorem comparison₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (th₃ ha) k ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    (ky (th₃ ha) k = ky (cube_pos (Spos ha)).posSemidef.isHermitian k ↔ TopCommon₃ ha k) := sorry
theorem ky₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (th₃ ha) k ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k := sorry
theorem kyFan₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (F₃ A) k ≤ Cubic.coeff n * kyFanNorm (S A ^ 3) k := sorry
theorem kyFan₃_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₃ A) k = Cubic.coeff n * kyFanNorm (S A ^ 3) k ↔ TopCommon₃ ha k := sorry
theorem kyFan₃_averages (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) k ≤
      kyFanNorm ((avg n • S A)^3) k := sorry
theorem kyFan₃_averages_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) k =
      kyFanNorm ((avg n • S A)^3) k ↔ TopCommon₃ ha k := sorry
theorem trace₃_eq_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    kyFanNorm (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) (Fintype.card d) =
      kyFanNorm ((avg n • S A)^3) (Fintype.card d) ↔ ∀ i j, A i = A j := sorry
theorem invariant₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    {N : Mat d K → ℝ} (g : Two.Invariant N) :
    N (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) ≤ N ((avg n • S A)^3) := sorry
theorem recht_re₃ (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A) ≤ N ((avg n • S A)^3) := sorry
theorem kyFan₃_spectral_iff (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (kp : 0 < k) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₃ A) k = Cubic.coeff n * kyFanNorm (S A ^ 3) k ↔ SpectralCommon ha k := sorry
end Recht.Three

namespace UI4
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P X Y V : Mat d K}
def scaled (A : Fin n → Mat d K) := (rate n)⁻¹ • F₄ A
theorem scaledHerm (ha : ∀ i, 0 ≤ A i) : (scaled A).IsHermitian := sorry
theorem fourthHerm (ha : ∀ i, 0 ≤ A i) : (S A ^ 4).IsHermitian := sorry
theorem common_action (hn : 4 ≤ n) (comm : S A * P = P * S A)
    (h : ∀ i, A i * P = avg n • (S A * P)) :
    scaled A * P = S A ^ 4 * P := sorry
def TopCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧ S A * P = P * S A ∧
    tr (P*S A^4) = ky (fourthHerm ha) k ∧ ∀ i, A i * P = avg n • (S A * P)
theorem common_lower (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) {k : ℕ} (hk : k ≤ Fintype.card d)
    (h : TopCommon ha k) : ky (fourthHerm ha) k ≤ ky (scaledHerm ha) k := sorry
theorem ky_of_sandwich (h : X.IsHermitian) (g : Y.IsHermitian)
    (lo : -Y ≤ X) (hi : X ≤ Y) (k : ℕ) : ky h k ≤ ky g k := sorry
theorem relative_norm_of_sandwich (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (lo : -((rate n * ‖S A‖^3) • S A) ≤ F₄ A)
    (hi : F₄ A ≤ (rate n * ‖S A‖^3) • S A)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (F₄ A) ≤ rate n * ‖S A‖^3 * N (S A) := sorry
theorem norm_of_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (h : ∀ k, ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := sorry
theorem common_saturates (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (h : TopCommon ha k) :
    rate n * kyFanNorm (S A ^ 4) k ≤ kyFanNorm (F₄ A) k := sorry
theorem equal_inputs (hn : 4 ≤ n) (h : ∀ i j, A i = A j) :
    F₄ A = rate n • (S A ^ 4) := sorry
theorem first_comparison (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    kyFanNorm (F₄ A) 1 ≤ rate n * kyFanNorm (S A ^ 4) 1 ∧
    (kyFanNorm (F₄ A) 1 = rate n * kyFanNorm (S A ^ 4) 1 ↔ Extremal A) := sorry
theorem unital_bounds (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1) :
    Cert (1 - scaled A) (Common A) ∧ Cert (1 + scaled A) (fun x => x = 0) := sorry
theorem unital_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := sorry
theorem unital_eq (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k := sorry
theorem unital_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := sorry
theorem unital_singular (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := sorry
theorem upper_sharp (hn : 4 ≤ n) (K : Type*) [RCLike K] {c : ℝ} (lt : c < rate n) :
    ∃ A : Fin n → Mat (Fin 1) K, (∀ i, 0 ≤ A i) ∧
      ¬ F₄ A ≤ (c * ‖S A‖^3) • S A := sorry
theorem supported_sum (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) :
    S A * F₄ A * S A = F₄ A := sorry
theorem projection_bounds (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) :
    -(rate n • S A) ≤ F₄ A ∧ F₄ A ≤ rate n • S A := sorry
theorem projection_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := sorry
theorem projection_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A))
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := sorry
theorem top_commutes {P M : Mat d K} {k : ℕ} (p : Proj P) (m : Proj M) (t : tr P = k)
    (best : ∀ Y : Mat d K, 0 ≤ Y → Y ≤ 1 → tr Y ≤ k → tr (Y*M) ≤ tr (P*M)) :
    M * P = P * M := sorry
theorem projection_eq (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (s : Proj (S A))
    {k : ℕ} (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k := sorry
theorem projection_singular (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : Proj (S A))
    (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := sorry
theorem model (hn : 4 ≤ n) {Q : Mat d K} (q : Proj Q)
    (E : Fin n → Mat d K) (p : ∀ i, Proj (E i)) (u : ∑ i, E i = 1)
    (o : ∀ i j, i ≠ j → E i * E j = 0) (v : ∀ i, Q * E i * Q = avg n • Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Fin n → Mat d K, (∀ i, 0 ≤ A i) ∧ S A = 1 - (1-δ) • Q ∧
      Q * F₄ A * Q = (-(rate n)*(1-δ)^3*δ) • Q := sorry
theorem lower_sharp (hn : 4 ≤ n) (K : Type*) [RCLike K] {c : ℝ} (hc : 0 ≤ c)
    (lt : c < rate n) :
    ∃ A : Fin n → Mat (Fin n × Fin 1) K, (∀ i, 0 ≤ A i) ∧
      ¬ (-(c * ‖S A‖^3)) • S A ≤ F₄ A := sorry
theorem parameter_sq (hn : 7 ≤ n) : ((n:ℝ)/(n-2))^2 ≤ 2 := sorry
def G (X Y V : Mat d K) (z : ℝ) := (X-Y)*(X-Y) + z^2 • (V-Y*Y)
theorem majorant (x : 0 ≤ X) (hx : X ≤ 1) (y : 0 ≤ Y) (hy : Y ≤ 1)
    (v : V ≤ Y) {z : ℝ} (hz : z^2 ≤ 2) :
    Cert (1 - G X Y V z) (fun u => X *ᵥ u = u → Y *ᵥ u = 0) := sorry
theorem mean_majorant {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → Mat d K)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, A i ≤ 1) (x : 0 ≤ X) (hx : X ≤ 1)
    {z : ℝ} (hz : z^2 ≤ 2) :
    let r := (Fintype.card ι : ℝ)⁻¹
    Cert (1 - G X (r • ∑ i, A i) (r • ∑ i, A i * A i) z)
      (fun u => X *ᵥ u = u → ∀ i, A i *ᵥ u = 0) := sorry
theorem bernstein (a b c z : ℝ) (hz : 1 ≤ z) (hu : z ≤ 4/3)
    (h₀ : 0 ≤ 36*a + 36*b + 36*c)
    (h₁ : 0 ≤ 36*a + 42*b + 48*c)
    (h₂ : 0 ≤ 36*a + 48*b + 64*c) :
    0 ≤ a + b*z + c*z^2 ∧
    (a + b*z + c*z^2 = 0 → 36*a + 36*b + 36*c = 0 ∨ 36*a + 48*b + 64*c = 0) := sorry
theorem parameter {n : ℕ} (hn : 8 ≤ n) :
    1 ≤ (n:ℝ)/(n-2) ∧ (n:ℝ)/(n-2) ≤ 4/3 := sorry
theorem below (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    20*x^4 + x*(78*(1-x)-46*(1-x)^2+16*(1-x)^3) + 8*(1-x)^2 < 20 := sorry
theorem above (x : ℝ) (hx : 1 < x) :
    x*(20*(x-1)^3+55*(x-1)^2+60*(x-1)) + 8*((x-1)^2+2*(x-1)) < 20*(x^4-1) := sorry
theorem difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ max (1-a) 0 ^ 2 + max (1-b) 0 ^ 2 +
      max (a-1) 0 ^ 2 + max (b-1) 0 ^ 2 + 2*max (a-1) 0 + 2*max (b-1) 0 := sorry
end UI4

namespace UI4

section
variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
variable {E R K H X : Mat d 𝕜}
theorem cutoff_cross (e : Proj E) (r : Proj R) (sum : E + R = 1)
    (h : 0 ≤ H) (k : 0 ≤ K) (ku : K ≤ 1) (kh : K * H = 0) (x : X = 1 - K + H) :
    tr (E * X * R * X) ≤ tr (E * K^2) + tr (R * (H^2 + (2:ℝ) • H)) := sorry
theorem weight_bound {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hu : e ≤ 1) :
    weight x e ≤ 20*(e + max (x^4-1) 0) ∧
    (weight x e = 20*(e + max (x^4-1) 0) →
      (x < 1 → e = 0) ∧ (1 < x → e = 1)) := sorry
theorem fan_cutoff (f : d → ℝ) {k : ℕ} (hk : k ≤ Fintype.card d) {t : ℝ}
    (hi : ∀ i ∈ tops f hk, t ≤ f i) (lo : ∀ i ∉ tops f hk, f i ≤ t) :
    fan f k = k*t + ∑ i, max (f i - t) 0 := sorry
end
open Set Filter
open scoped Topology
theorem restore {d : Type*} [Fintype d] (f : d → ℝ) {k : ℕ} (hk : k ≤ Fintype.card d)
    {a b : ℝ} (ab : a ≤ b) (hi : ∀ i ∈ tops f hk, a ≤ f i)
    (lo : ∀ i ∉ tops f hk, f i ≤ a) (cap : ∀ i, f i ≤ b)
    (g : ℝ → ℝ) (v : d → ℝ → ℝ) (hc : ContinuousOn g (Icc a b)) (base : g a ≤ k*a)
    (hd : ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → HasDerivAt g (∑ i, v i x) x)
    (hv : ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → ∀ i, v i x ≤ if x < f i then 1 else 0) :
    g b ≤ fan f k ∧ (g b = fan f k → g a = k*a ∧
      ∀ x ∈ Ioo a b, (∀ i, x ≠ f i) → ∀ i, v i x = if x < f i then 1 else 0) := sorry
end UI4
end
