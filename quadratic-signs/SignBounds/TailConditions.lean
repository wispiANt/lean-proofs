module
public import SignBounds.TailEdges

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ}

def Conditions (f : Cube n → ℝ) (A : Finset (Cube n)) (p m d : ℝ) : Prop :=
  let e := fun i => avg (fun x => diff i f x ^ 2)
  ∀ (H : Finset (Fin n)) (j : Fin n), H.card = 4 → j ∉ H →
    (∀ i ∈ H, e j ≤ e i) → (∀ i ∉ H, e i ≤ e j) →
    let s := ∑ i ∈ Hᶜ, e i
    let F := fun x => f x * p / m
    let Y := fun x => ∑ i, min (e i) (e j) * (if flip i x ∈ A then (1:ℝ) else 0)
    s+4*e j ≤ 2 ∧ (∀ x ∈ A, 0 ≤ Y x ∧ Y x ≤ s+e j*K A H x) ∧
    (∑ x ∈ A, Y x ≤ A.card*(9/20-3*d)) ∧ (A.card*s ≤ ∑ x ∈ A, F x*Y x)

def Parities (A : Finset (Cube n)) : Prop :=
  ∀ (ι : Fin 4 ↪ Fin n) (b : Bool),
    3/64 ≤ avg (fun x => if sign (x (ι 0)) * sign (x (ι 1)) * sign (x (ι 2)) * sign (x (ι 3)) = sign b then
      (if x ∈ A then (1:ℝ) else 0) else 0)

def Reduction (n : ℕ) : Prop :=
  ∀ (f : Cube n → ℝ) (A : Finset (Cube n)) (p m d : ℝ),
    5 ≤ n → (∀ x, 0 ≤ f x) → (∀ x, f (anti x) = f x) →
    A = univ.filter (fun x => 0 < f x) →
    p = A.card / (Fintype.card (Cube n) : ℝ) → m = avg f → avg (fun x => f x^2) = 1 →
    1/8 ≤ p → p ≤ 2/15 → 0 ≤ d → d ≤ 3/20 → m^2 = (1-d)*p →
    Parities A → Conditions f A p m d → False

end QuadraticSigns.Tail
