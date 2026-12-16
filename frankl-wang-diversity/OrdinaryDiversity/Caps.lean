module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
namespace FranklWang
variable {ι : Type} {s : Finset ι} {q v z : ι → ℝ} {c Z d r K V : ℝ}

def psi (j : ℕ) (c Z : ℝ) := j * Z^2 + (c-j*Z)^2

/-- The verifier can use any proposed index, including at a floor discontinuity. -/
theorem quadratic (j : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i) (hz : ∀ i ∈ s, q i ≤ Z)
    (hc : ∑ i ∈ s, q i ≤ c) :
    ∑ i ∈ s, (q i)^2 ≤ psi j c Z := by
  classical
  unfold psi
  induction s using Finset.induction_on generalizing j c with
  | empty => simp only [sum_empty]; positivity
  | @insert a s ha ih =>
    rw [sum_insert ha] at hc ⊢
    have hp := hq a (mem_insert_self _ _)
    have ht := hz a (mem_insert_self _ _)
    simp only [forall_mem_insert] at hq hz
    have hsum : ∑ i ∈ s, q i ≤ c-q a := by linarith
    by_cases h : j*Z ≤ c-q a
    · have g := ih j hq.2 hz.2 hsum
      nlinarith only [g,mul_nonneg hp (sub_nonneg.mpr h)]
    cases j with
    | zero =>
      have g := sum_nonneg hq.2
      simp only [Nat.cast_zero,zero_mul] at h
      linarith
    | succ j =>
      have g := ih j hq.2 hz.2 hsum
      push_cast at h ⊢
      nlinarith only [g,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h))]

/-- Truncation pays for the movement of the height bound in the one-point test. -/
theorem quadratic_shift (j : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i) (hz : ∀ i ∈ s, q i ≤ Z+d)
    (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hc : ∑ i ∈ s, q i ≤ c) :
    ∑ i ∈ s, (q i)^2 ≤ psi j c Z + 2*d*c := by
  let f := fun i => min (q i) Z
  have hg := quadratic (q := f) (s := s) j (fun i hi => le_min (hq i hi) hZ)
    (fun i _ => min_le_right _ _) ((sum_le_sum fun i _ => min_le_left (q i) Z).trans hc)
  calc
    _ ≤ ∑ i ∈ s, ((f i)^2 + 2*d*q i) := by
      apply sum_le_sum
      intro i hi
      dsimp [f]
      rcases le_total (q i) Z with h | h
      · rw [min_eq_left h]
        have := hq i hi
        exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right h]
      nlinarith only [sq_nonneg (q i - Z),mul_nonneg (hq i hi) (sub_nonneg.mpr (hz i hi))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add hg (mul_le_mul_of_nonneg_left hc (by positivity))

def score (K z v : ℝ) := z^2-K*(z-v)^2

theorem linear_point {x y : ℝ} (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hx : x ≤ Z) (hy : 0 ≤ y) : score K x y ≤ 2*Z*y/(1+r) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+r)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr')
  unfold score
  nlinarith only [congrArg (fun t : ℝ => t*(x-y)^2) hk,
    sq_nonneg (y-r*x),mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hy) (sub_nonneg.mpr hr'.le)]

theorem quad_point {x y : ℝ} (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hx : x ≤ Z) (hy : 0 ≤ y) (hZ : 0 ≤ Z) :
    score K x y ≤ (min Z (y/r))^2 := by
  have hp : 0 < 1-r^2 := by nlinarith
  have hK : 1 ≤ K := by
    apply le_of_mul_le_mul_right _ hp
    rw [hk]; nlinarith
  unfold score
  rcases le_total Z (y/r) with h | h
  · rw [min_eq_left h]
    rcases le_total x 0 with he | he
    · nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg (x-y)),mul_nonpos_of_nonpos_of_nonneg he hy]
    · nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sq_nonneg (x-y))]
  rw [min_eq_right h,div_pow,le_div_iff₀ (by positivity : 0 < r^2)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [sq_nonneg (y-r^2*x),congrArg (fun t : ℝ => t*((x-y)^2*r^2)) hk]

end FranklWang

namespace FranklWang
variable {ι : Type} {s : Finset ι} {v z : ι → ℝ} {Z d r K V : ℝ}

/-- A single estimate for the compact split leaves (d = 0) and for the
one-point branch, where the height may increase by d. -/
theorem score_upper (j : ℕ) (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hz : ∀ i ∈ s, z i ≤ Z+d) (hZ : 0 ≤ Z)
    (hd : 0 ≤ d) (hc : ∑ i ∈ s, v i ≤ V) :
    ∑ i ∈ s, score K (z i) (v i) ≤
      min (2*Z*V/(1+r)) (psi j (V/r) Z) + 2*d*(V/r) := by
  have hV := (sum_nonneg hv).trans hc
  have linear : ∑ i ∈ s, score K (z i) (v i) ≤ 2*Z*V/(1+r) + 2*d*(V/r) := by
    calc
      _ ≤ ∑ i ∈ s, 2*(Z+d)*v i/(1+r) :=
        sum_le_sum (fun i hi => linear_point hr hr' hk (hz i hi) (hv i hi))
      _ = 2*(Z+d)*(∑ i ∈ s, v i)/(1+r) := by simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      _ ≤ 2*(Z+d)*V/(1+r) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
          (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith only [mul_nonneg hd hV]
  rw [← min_add_add_right] -- distribute the shared error
  refine le_min linear ?_
  let q := fun i => min (Z+d) (v i/r)
  have hZd : 0 ≤ Z+d := by positivity
  have hm : ∑ i ∈ s, q i ≤ V/r := by
    apply le_trans (sum_le_sum (fun i (_ : i ∈ s) => min_le_right (Z+d) (v i/r)))
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  exact le_trans (sum_le_sum fun i hi => quad_point hr hr' hk (hz i hi) (hv i hi) hZd)
    (quadratic_shift j (fun i hi => le_min hZd (div_nonneg (hv i hi) hr.le))
    (fun i _ => min_le_left _ _) hZ hd hm)

/-- Sum the shifted squares after extracting the projection cost. -/
theorem shifted_score {h a : ι → ℝ} {m σ E base : ℝ}
    (hm : 0 < m) (hs : (s.card : ℝ) = m) (h0 : ∑ i ∈ s, h i = 0)
    (ineq : E ≤ base - σ*K*(∑ i ∈ s, (h i-a i)^2) + σ*(∑ i ∈ s, (h i)^2)) :
    E + σ*V^2/m ≤ base + σ*∑ i ∈ s, score K (h i+V/m) (a i+V/m) := by
  have e (i : ι) : score K (h i+V/m) (a i+V/m) =
      ((h i)^2 + (2*(V/m))*h i + (V/m)^2) - K*(h i-a i)^2 := by
    unfold score
    ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    h0,sum_const,nsmul_eq_mul,hs]
  have e' : m*(V/m)^2 = V^2/m := by field_simp
  rw [e', mul_div_assoc]
  linarith

end FranklWang
