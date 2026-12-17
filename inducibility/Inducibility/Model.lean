module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Inducibility
open Finset
open scoped Classical

structure Model (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  rel : α → α → Prop
  refl : ∀ i, rel i i
  symm : ∀ {i j}, rel i j → rel j i

abbrev Coeff := ℝ × ℝ

def Z : ℕ → Coeff
  | 0 => (1,0)
  | 1 => (0,1)
  | _ + 2 => (0,0)

def size (x : Coeff) : ℝ := |x.1| + |x.2|
def timesW (x : Coeff) : Coeff := (-x.1,x.1-x.2)
def timesZ (x : Coeff) : Coeff := (0,x.1)

def F (t : ℕ) (p : ℝ) : ℝ :=
  (t.choose 2 : ℝ) * p * ∏ i ∈ range (t-1), (1 - (i : ℝ)*p)

namespace Model
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ}

def A (i j : α) : ℝ := if M.rel i j then 1 else 0
def d (i : α) := ∑ j, M.w j * M.A i j
def p := ∑ i, M.w i * M.d i
def V := ∑ i, M.w i * (M.d i - M.p)^2
def Dv (v : α) := ∑ i, ∑ j, M.w i * M.w j * M.A v i * M.A v j * (1 - M.A i j)
def D := ∑ v, M.w v * M.Dv v
def R := M.V + M.D
def mass (x : Fin n → α) := ∏ i, M.w (x i)
def pairs (x : Fin n → α) :=
  (univ.powersetCard 2).filter fun e => ∀ i ∈ e, ∀ j ∈ e, M.rel (x i) (x j)
def hits (v : α) (x : Fin n → α) := univ.filter fun i => M.rel v (x i)
def H (n : ℕ) : Coeff := ∑ x : Fin n → α, M.mass x • Z (M.pairs x).card
def h (n : ℕ) (v : α) : Coeff :=
  ∑ x : Fin (n-1) → α, M.mass x • Z ((M.pairs x).card + (M.hits v x).card)
def S (t : ℕ) := (M.H t).2
def B (t : ℕ) := (M.H t).1
def prediction (n : ℕ) (v : α) : Coeff :=
  M.H n + (n : ℝ) • timesW (∑ i, (M.w i * M.A v i) • M.h n i) +
  (n.choose 2 : ℝ) • ((M.d v)^2 • timesZ (M.h (n-1) v) +
    M.Dv v • (M.B (n-2), M.S (n-2) - 3 * M.B (n-2)))

def Insertion (n : ℕ) (Δ : ℝ) : Prop :=
  ∑ v, M.w v * size (M.h (n+1) v - M.prediction n v) ≤
    20 * (n : ℝ)^3 * Δ * M.D

end Model
end Inducibility
