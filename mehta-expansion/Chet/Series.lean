module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset PowerSeries
noncomputable section
namespace Chet

abbrev Series := PowerSeries ℝ

def D (F : Series) : Series := PowerSeries.mk fun k => k * coeff k F

theorem coeff_D (F : Series) (k : ℕ) :
    coeff k (D F) = (k : ℝ) * coeff k F := by
  rw [D, coeff_mk]

theorem shift (F : Series) (k : ℕ) :
    coeff (k+1) (F*X) = coeff k F := by
  rw [← pow_one (X : Series), coeff_mul_X_pow]

theorem convolution (F G : Series) (k : ℕ) :
    coeff k (F * G) = ∑ j ∈ range (k+1), coeff j F * coeff (k-j) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

-- The coefficients of (1-X)⁻².
def weight : Series := PowerSeries.mk fun i => (i : ℝ) + 1

theorem weight_identity : (1-X)^2 * weight = (1 : Series) := by
  have h : (1-X) * weight = (PowerSeries.mk fun _ => (1:ℝ)) := by
    ext k
    rw [sub_mul, one_mul, mul_comm X, map_sub, coeff_mk]
    cases k with
    | zero => simp [weight]
    | succ k => rw [shift]; simp [weight]
  rw [sq, mul_assoc, h, sub_mul, one_mul, mul_comm X]
  ext k
  rw [map_sub, coeff_mk, coeff_one]
  cases k with
  | zero => simp
  | succ k => rw [shift]; simp

def Through (d : ℕ) (F G : Series) : Prop := ∀ k ≤ d, coeff k F = coeff k G

-- Equation (1), with a = 1/r and 1/H = aG.
def Identity (m d : ℕ) (a : ℝ) (S G : Series) : Prop :=
  Through d (C (m : ℝ) * S - D S) (C (m : ℝ) * (weight - C a * (G * weight * X)))

def RootEq (m d : ℕ) (S G : Series) : Prop :=
  Through d (C (m : ℝ) * (D G * S) + G * D S) 0

def Recurrence (m : ℕ) (a : ℝ) (s g : ℕ → ℝ) : Prop :=
  s 0 = 1 ∧ g 0 = 1 ∧ ∀ k : ℕ, 0 < k → k < m →
    ((m : ℝ)-k)*s k = m*((k+1 : ℝ)-a*(∑ j ∈ range k, (k-j : ℝ)*g j)) ∧
    (m : ℝ)*k*(-g k) = k*s k + ∑ i ∈ range (k-1),
      ((m : ℝ)*(i+1)+(k : ℝ)-(i+1))*s (k-(i+1))*g (i+1)

variable {m : ℕ} {a : ℝ} {S G : Series}

theorem identity_step (k : ℕ) :
    coeff (k+1) (C (m : ℝ) * S - D S) =
      coeff (k+1) (C (m : ℝ) * (weight - C a * (G * weight * X))) ↔
    ((m:ℝ)-↑(k+1 : ℕ))*coeff (k+1) S =
      m*((↑(k+1 : ℕ)+1 : ℝ)-a*(∑ j ∈ range (k+1), (↑(k+1 : ℕ)-j : ℝ)*coeff j G)) := by
    rw [map_sub, coeff_C_mul, coeff_D, coeff_C_mul, map_sub, coeff_C_mul,
      shift, convolution]
    simp only [weight, coeff_mk]
    have he : (∑ j ∈ range (k+1), coeff j G * (↑(k-j) + 1 : ℝ)) =
        ∑ j ∈ range (k+1), ((↑(k+1 : ℕ) : ℝ)-j)*coeff j G := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (by simp at hj; omega)]
      push_cast
      ring
    rw [he]
    rw [sub_mul]

theorem root_step (s0 : coeff 0 S = 1) (g0 : coeff 0 G = 1) (k : ℕ) :
    coeff (k+1) (C (m : ℝ) * (D G * S) + G * D S) = coeff (k+1) (0 : Series) ↔
    (m : ℝ)*↑(k+1 : ℕ)*(-coeff (k+1) G) = ↑(k+1 : ℕ)*coeff (k+1) S +
      ∑ i ∈ range k, ((m : ℝ)*(i+1)+↑(k+1 : ℕ)-(i+1))*coeff (k+1-(i+1)) S*coeff (i+1) G := by
    rw [map_add, coeff_C_mul, convolution, convolution, map_zero,
      mul_sum, ← sum_add_distrib]
    simp only [coeff_D]
    rw [sum_range_succ, sum_range_succ', Nat.sub_self, s0, g0, tsub_zero]
    simp only [Nat.cast_zero, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero]
    have he : (∑ i ∈ range k, ((m : ℝ)*(↑(i+1 : ℕ)*coeff (i+1) G * coeff (k+1-(i+1)) S) +
          coeff (i+1) G * (↑(k+1-(i+1))*coeff (k+1-(i+1)) S))) =
          ∑ i ∈ range k, ((m : ℝ)*(i+1)+↑(k+1 : ℕ)-(i+1))*coeff (k+1-(i+1)) S*coeff (i+1) G := by
        apply sum_congr rfl
        intro i hi
        rw [Nat.cast_sub (by simp at hi; omega)]
        push_cast
        ring
    rw [he]
    constructor <;> intro h <;> linarith

theorem recurrence {m : ℕ} {a : ℝ} {S G : Series}
    (s0 : coeff 0 S = 1) (g0 : coeff 0 G = 1)
    (h : Identity m (m-1) a S G) (r : RootEq m (m-1) S G) :
    Recurrence m a (fun k => coeff k S) (fun k => coeff k G) := by
  refine ⟨s0,g0,?_⟩
  rintro (_|k) hk hm
  · omega
  have e := h (k+1) (by omega)
  have f := r (k+1) (by omega)
  exact ⟨(identity_step k).mp e, (root_step s0 g0 k).mp f⟩

theorem from_recurrence
    (h : Recurrence m a (fun k => coeff k S) (fun k => coeff k G)) :
    Identity m (m-1) a S G ∧ RootEq m (m-1) S G := by
  obtain ⟨s0,g0,h⟩ := h
  change coeff 0 S = 1 at s0
  constructor
  · rintro (_|k) hk
    · rw [map_sub,coeff_C_mul,coeff_D,s0,coeff_C_mul,map_sub,coeff_C_mul,coeff_zero_mul_X]
      simp [weight]
    exact (identity_step k).mpr (h _ (by omega) (by omega)).1
  · rintro (_|k) hk
    · rw [map_add, coeff_C_mul, convolution, convolution, map_zero]
      simp only [Nat.zero_add, sum_range_one, Nat.sub_zero, coeff_D, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact (root_step s0 g0 k).mpr (h _ (by omega) (by omega)).2

end Chet
