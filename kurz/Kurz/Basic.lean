module

public import Kurz.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace Kurz
open Finset
open scoped Classical

abbrev F := ZMod 2
variable {V : Type} [AddCommGroup V] [Module F V]
abbrev Dual (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F
abbrev Space (V : Type) [AddCommGroup V] [Module F V] := Submodule F V

def chi (ξ : Dual V) (x : V) : ℝ := if ξ x = 0 then 1 else -1

def ind (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

def weight (S : Finset V) (d : ℕ) (x : V) : ℝ :=
  ind S x + if x = 0 then d else 0

def scale (r : ℕ) : ℕ := 2 ^ (r + 1)

structure Input (S : Finset V) (r d : ℕ) : Prop where
  pos : 0 < d
  zero : 0 ∉ S
  size : S.card = d * (scale r - 1)
  div : Divisible S r

variable [Fintype V]

def walsh (f : V → ℝ) (ξ : Dual V) : ℝ := ∑ x, f x * chi ξ x

def pts (K : Space V) : Finset V := univ.filter fun x => x ∈ K

def avg (H : Space V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ u ∈ pts H, f (x + u)) / (pts H).card

def Orth [Fintype (Dual V)] : Prop :=
  ∀ x : V, (∑ ξ : Dual V, chi ξ x) = if x = 0 then (Fintype.card (Dual V) : ℝ) else 0

structure Spectrum [Fintype (Dual V)] (S : Finset V) (r d : ℕ) : Prop where
  lattice : ∀ ξ, ∃ z : ℤ, walsh (weight S d) ξ = (scale r : ℝ) * z
  l1 : (∑ ξ, |walsh (weight S d) ξ|) ≤ 2 * (d : ℝ) * Fintype.card (Dual V)
  neg : (∑ ξ, max 0 (-walsh (weight S d) ξ)) ≤
    (d : ℝ)^2 / scale r * Fintype.card (Dual V)
  l2 : (∑ ξ, walsh (weight S d) ξ ^ 2) ≤
    2 * (d : ℝ) * scale r * Fintype.card (Dual V)

def Dense (S : Finset V) (r : ℕ) (b : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ S → (scale r : ℝ) / 8 ≤ A.card →
    ∃ K : Space V, b * scale r ≤ (pts K).card ∧
      b * (pts K).card ≤ (A ∩ pts K).card

structure Regular (S : Finset V) (d : ℕ) (e : ℝ) (H : Space V) : Prop where
  variance : ∀ x, avg H (fun y => weight S d y ^ 2) x - avg H (weight S d) x ^ 2 ≤ e / 4
  closure : ∀ x y, avg H (weight S d) x + avg H (weight S d) y ≤
    avg H (weight S d) (x + y) + avg H (weight S d) 0 + 4 * e

def Refine (S : Finset V) (r d : ℕ) (b e : ℝ) : Prop :=
  ∀ K : Space V, b * scale r ≤ (pts K).card →
    ∃ H : Space V, H ≤ K ∧ (d : ℝ) ≤ e * (pts H).card ∧ Regular S d e H

def Moment (S : Finset V) (r d : ℕ) : Prop :=
  ∀ K : Space V, (scale r : ℝ) * (∑ x ∈ pts K, weight S d x) ≤
    ∑ x, weight S d x * ∑ u ∈ pts K, weight S d (x + u)

def Exactness (S : Finset V) (r d : ℕ) : Prop :=
  ∀ C : Finset (Space V), (∀ K ∈ C, scale r ∣ (pts K).card) →
    (∑ x, |weight S d x - ∑ K ∈ C, ind (pts K) x|) < scale r →
    ∀ x, weight S d x = ∑ K ∈ C, ind (pts K) x

def Finish (S : Finset V) (r d : ℕ) : Prop :=
  ∀ b e : ℝ, 0 < e → 4 * e < b → 1000 * e * (d : ℝ)^3 < 1 →
    8 * d ≤ scale r → Dense S r b → Refine S r d b e → Moment S r d →
    Exactness S r d → Splits S r d

def DensityBound (d : ℕ) (b : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Dual V)]
    (S : Finset V) (r : ℕ), Input S r d → d ≤ scale r →
    Orth (V := V) → Spectrum S r d → Dense S r b

def RefinementBound (d : ℕ) (b e : ℝ) (L : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Dual V)]
    (S : Finset V) (r : ℕ), Input S r d → Orth (V := V) → Spectrum S r d →
    (d : ℝ)^2 / scale r ≤ e → (d : ℝ) * 2^L ≤ e * (b * scale r) →
    Refine S r d b e
end Kurz
