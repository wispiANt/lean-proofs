module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Balan–Wang, Conjecture 5.2: statements

R. Balan and Y. Wang, *Invertibility and robustness of phaseless reconstruction*,
arXiv:1308.4718v1, Conjecture 5.2 (p. 16).

`F = [g_1, …, g_{n+k}]` is a real `n × (n+k)` matrix whose columns satisfy `‖g_j‖ ≤ 1`, and
`τ(F)` is the minimum of `σ_n(F_S)` over the `n`-element column sets `S`.
-/

open Filter Asymptotics

namespace BalanWang

/-- The `j`-th column of a real matrix, as a Euclidean vector. -/
noncomputable def column {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => F i j

/-- The `n`-th (that is, least) singular value of a square `n × n` real matrix.
Mathlib numbers singular values from `0`, in decreasing order, so this is the one of index `n - 1`. -/
noncomputable def sigmaLast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues (n - 1)

/-- The square matrix `F_S` formed by the columns of `F` in `S`, listed in increasing order. -/
def columnSubmatrix {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m))
    (hS : S.card = n) : Matrix (Fin n) (Fin n) ℝ :=
  F.submatrix id (S.orderEmbOfFin hS)

/-- `τ(F) = min {σ_n(F_S) : |S| = n}`. The index type is finite and nonempty, so the infimum is a
minimum; see `BalanWang.exists_tau_eq` in `Sigma.lean`. -/
noncomputable def tau {n k : ℕ} (F : Matrix (Fin n) (Fin (n + k)) ℝ) : ℝ :=
  ⨅ S : {S : Finset (Fin (n + k)) // S.card = n}, sigmaLast (columnSubmatrix F S.1 S.2)

/-- For excess `k`, every admissible `F` satisfies `τ(F) ≤ C(n) / n^(k - 1/2)`. -/
def BoundWith (k : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : Matrix (Fin n) (Fin (n + k)) ℝ, (∀ j, ‖column F j‖ ≤ 1) →
    tau F ≤ C n / (n : ℝ) ^ ((k : ℝ) - 1 / 2)

/-- The polylogarithmic relaxation for one value of `k`: the bound holds with some
`C(k, n) = O_k(log^{q_k} n)`, `q_k > 0`. -/
def PolylogBoundAt (k : ℕ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ C : ℕ → ℝ,
    C =O[atTop] (fun n : ℕ => Real.log (n : ℝ) ^ q) ∧ BoundWith k C

/-- The polylogarithmic relaxation. -/
def PolylogBound : Prop := ∀ k : ℕ, 1 ≤ k → PolylogBoundAt k

/-- The arXiv form for one value of `k`: the bound holds with `C = C(k)` independent of `n`. -/
def ArxivConjectureAt (k : ℕ) : Prop := ∃ C : ℝ, BoundWith k fun _ => C

/-- Conjecture 5.2 as stated in the arXiv version. -/
def ArxivConjecture : Prop := ∀ k : ℕ, 1 ≤ k → ArxivConjectureAt k

/-- The power lower bound for Heilbronn's triangle problem: for some `η > 0` there are arbitrarily
large `N` and `N` points of the unit square spanning only triangles of area at least `N^(-2+η)`.
The absolute value is twice the area. -/
def HeilbronnPowerBound : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧ ∃ p : Fin N → ℝ × ℝ,
    (∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      (N : ℝ) ^ (-2 + η) ≤
        |((p j).1 - (p i).1) * ((p l).2 - (p i).2)
          - ((p j).2 - (p i).2) * ((p l).1 - (p i).1)| / 2

end BalanWang
