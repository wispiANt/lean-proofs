module

public import FixedProof.LocationNormalize
public import FixedProof.ModifiedTest
public import FixedProof.OrderTest
public import FixedProof.Scores.L39D

@[expose] public section

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

/-- The terminal side sets used to condition the partner law in Proposition 60. -/
def lemma62Good {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (X Y : Finset (Fin n)) : Prop :=
  |lin c X| ≤ (m : ℝ) ^ (11 / 20 : ℝ) ∧ |lin c Y| ≤ (m : ℝ) ^ (11 / 20 : ℝ)

/-- The three exception estimates of Lemma 62(a) on the actual test.
The first estimate uses the uniform designation law. A law of bounded
density inherits it by multiplication, and a law with a bounded
density second moment inherits it by Cauchy–Schwarz. -/
def RangeThree62A (r : ℕ) (ξ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 →
  ∀ q : ℕ, ∃ a C T γ : ℝ, 0 < a ∧ 0 < C ∧ 0 < γ ∧
  ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
    T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
    |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
    (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let B := (r - 1) * L
    let P := √(m : ℝ)
    let c := normalizedScore m (Locate.dir x.d (ind x.F))
    ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
    let f := Test.scoreClip r m x.d K L (δ * P) c x.F cut.shifted cross
    let I := IU x.n m
    let O := OV x.n m
    let e := (x.d : ℤ) - K
    let X := XT (U := I) (V := O) f.onOrders K e B L
    let Y := YT (U := I) (V := O) f.onOrders K e B L
    let T₀ := co (U := I) (V := O) f.onOrders K e B L
    (∀ (rep : Finset ℕ), rep ⊆ range r → rep.card = 2 →
      dmean x.n m x.t x.u (fun H R => if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤
        C * Real.exp (-a * P)) ∧
    (E2 I O (fun w v => ii (¬ lemma62Good m c (X w v) (Y w v))) ≤ C / P ^ q) ∧
    (∀ (w : Od I) (v : Od O), lemma62Good m c (X w v) (Y w v) →
      ∀ a₀ a₁ : ℕ, a₀ + a₁ = r - 3 → ∀ z : ℤ, |z| ≤ (a₀ + 1) * B →
        E2 (I \ X w v) (O \ Y w v) (fun w' v' =>
          ii (Pre f.onOrders K e a₀ z w' v' ∧ Suf f.onOrders K e a₁ (-T₀ w v + 1 - z) w' v')) ≤
          C * Real.exp (-a * P))

/-- Lemma 62(c), stated as the mass hypothesis consumed by Lemma 44.
At fixed δ the error in central-atom units is of order 1/P. -/
def RangeThree62C (r : ℕ) (ξ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 →
  ∃ C T γ : ℝ, 0 < C ∧ 0 < γ ∧
  ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
    T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
    |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
    (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let P := √(m : ℝ)
    let c := normalizedScore m (Locate.dir x.d (ind x.F))
    ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
    let f := Test.scoreClip r m x.d K L (δ * P) c x.F cut.shifted cross
    (-(C * (weight x.n x.d m K / P))) ≤
      ∑ j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), weight x.n x.d m (rank K j) *
        (avg x.n m (fun σ => if j ≤ f.cut σ then 1 else 0) - if j ≤ 0 then 1 else 0)

/-- Lemma 62(d) and R62. Any exponent above a fixed threshold is chosen
before δ. The weighted residual constant is uniform in δ. At fixed δ,
the exceptional probability decays faster than any prescribed power. -/
def RangeThree62D (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ C₀ δ₁ : ℝ, 0 < C₀ ∧ 0 < δ₁ ∧
  ∀ C₁ : ℝ, C₀ ≤ C₁ → ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 →
  ∀ q : ℕ, ∃ Cδ T γ : ℝ, 0 < Cδ ∧ 0 < γ ∧
  ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
    T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
    |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
    (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let P := √(m : ℝ)
    let c := normalizedScore m (Locate.dir x.d (ind x.F))
    ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
    let f := Test.scoreClip r m x.d K L (δ * P) c x.F cut.shifted cross
    let y := fun σ => lin c (chain m x.d σ K) / P
    let e := fun σ => (f.cut σ : ℝ) / P - y σ
    (avg x.n m (fun σ => ii (3 * ((r : ℝ) - 1) * δ < |e σ|)) ≤ Cδ / P ^ q) ∧
    (P * avg x.n m (fun σ => (e σ) ^ 2 *
      Real.exp (-(lam r x.n m) * (y σ) ^ 2 / 2) * Real.exp (-C₁ * |y σ|)) ≤ C)

end Last
