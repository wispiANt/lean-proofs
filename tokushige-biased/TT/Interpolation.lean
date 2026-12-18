module

public import TT.Cells7
public import TT.Cells8
public import TT.Cells9
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Interpolation and the two-point module Leaf. -/
namespace TT
open Finset Cells
noncomputable section
variable {u : ℝ}
def tangent (c u : ℝ) := u^c-1-c*(u-1)

theorem tangent_nn {c : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) : 0 ≤ tangent c u := by
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ u-1 by linarith) hc
  rw [show 1+(u-1) = u by ring] at h
  unfold tangent
  linarith

abbrev Vector3 := Fin 3 → ℝ
def normPow (b x : ℝ) := (x/P^3)^b
def total (b : ℝ) (x : Vector3) := ∑ i, normPow b (x i)

variable {B b : ℝ} {x y : Vector3}

theorem norm_mono (hb : 0 ≤ b) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    normPow b s ≤ normPow b t :=
  Real.rpow_le_rpow (div_nonneg hs (pow_nonneg P_pos.le 3)) (div_le_div_of_nonneg_right h (pow_nonneg P_pos.le 3)) hb

theorem norm_strict (hb : 0 < b) {s t : ℝ} (hs : 0 ≤ s) (h : s < t) :
    normPow b s < normPow b t :=
  Real.rpow_lt_rpow (div_nonneg hs (pow_nonneg P_pos.le 3))
    (div_lt_div_of_pos_right h (pow_pos P_pos _)) hb

theorem total_mono (hb : 0 ≤ b) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    total b x ≤ total b y :=
  sum_le_sum fun i _ => norm_mono hb (hx i) (h i)

theorem total_strict (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i)
    {j : Fin 3} (hj : x j < y j) : total b x < total b y :=
  sum_lt_sum (fun i _ => norm_mono hb.le (hx i) (h i))
    ⟨j,mem_univ _,norm_strict hb (hx j) hj⟩

theorem mean_transfer (hb : 0 < b) (hB : b ≤ B) (hx : ∀ i, 0 ≤ x i)
    (h : total B x ≤ 3) :
    total b x ≤ 3 ∧ (3 ≤ total b x → total B x = 3) := by
  have hc : 1 ≤ B/b := (one_le_div hb).mpr hB
  have ht (i) : 1+B/b*(normPow b (x i)-1) ≤ normPow B (x i) := by
    have h0 := div_nonneg (hx i) (pow_nonneg P_pos.le 3)
    have hg := tangent_nn hc (Real.rpow_nonneg h0 b)
    unfold tangent at hg
    rw [← Real.rpow_mul h0,mul_div_cancel₀ _ hb.ne'] at hg
    unfold normPow
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at hs
  norm_num [total] at hs h ⊢
  constructor
  · by_contra! hh
    nlinarith
  intro hh
  nlinarith

def blend (x y : Vector3) (t : ℝ) : Vector3 := fun i => y i+t*(x i-y i)

theorem interpolate (hb : 0 < b) (h0 : total b y < 3) (h1 : 3 ≤ total b x)
    (h : ∀ i, y i < x i) :
    ∃ z : Vector3, total b z = 3 ∧ ∀ i, y i < z i ∧ z i ≤ x i := by
  have hc : Continuous fun t => total b (blend x y t) := by
    unfold total normPow blend
    apply continuous_finsetSum
    intro i _
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hb.le)
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (3:ℝ) ∈ Set.Icc (total b (blend x y 0)) (total b (blend x y 1)) by
      simpa [blend,total] using And.intro h0.le h1)
  have ht0 : 0 < t := ht.lt_of_ne (fun e => h0.ne (by simpa [← e,blend,total] using he))
  refine ⟨blend x y t,he,fun i => ?_⟩
  unfold blend
  constructor <;> nlinarith [h i]

theorem order_three (x : Vector3) : ∃ i j k, x j ≤ x i ∧ x k ≤ x j ∧
    ∀ f : Vector3, ∑ l, f l = f i+f j+f k := by
  have aux (i j k : Fin 3) (h : x j ≤ x i) (g : ∀ f : Vector3, ∑ l, f l = f i+f j+f k) :
      ∃ i j k, x j ≤ x i ∧ x k ≤ x j ∧ ∀ f : Vector3, ∑ l, f l = f i+f j+f k := by
    rcases le_total (x k) (x j) with h1|h1
    · exact ⟨i,j,k,h,h1,g⟩
    rcases le_total (x i) (x k) with h2|h2
    · exact ⟨k,i,j,h2,h,fun f => by rw [g f]; ring⟩
    exact ⟨i,k,j,h2,h1,fun f => by rw [g f]; ring⟩
  rcases le_total (x 0) (x 1) with h|h
  · exact aux 1 0 2 h (fun f => by rw [Fin.sum_univ_three]; ring)
  exact aux 0 1 2 h Fin.sum_univ_three

def deg (n : ℕ) : ℕ := if n ≤ 6 then 3 else if n = 7 then 4 else 5
def e (n : ℕ) : ℝ := 1 / (deg n : ℝ)
theorem deg_pos (n : ℕ) : 0 < deg n := by unfold deg; split_ifs <;> decide
theorem epos (n : ℕ) : 0 < e n := by unfold e; have := deg_pos n; positivity
theorem e_decr (n : ℕ) : e (n+1) ≤ e n := by
  unfold e deg
  split_ifs <;> first | omega | norm_num
theorem exponent_range (n : ℕ) : (1:ℝ)/5 ≤ e n ∧ e n < 1 := by
  unfold e deg
  split_ifs <;> norm_num

theorem cover {n : ℕ} (hn : 6 ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (hm : P^3*x^deg (n+1) ≤ 1) :
    ∃ l h, Cell (min (n+1) 9) (deg n) (deg (n+1)) l h ∧ l ≤ x ∧ x ≤ h := by
  rcases hn.eq_or_lt with rfl|h
  · exact cover7 hx hm
  rcases (show 7 ≤ n by omega).eq_or_lt with rfl|h
  · exact cover8 hx hm
  rw [min_eq_right (by omega)]
  have h1 : deg n = 5 := by unfold deg; split_ifs <;> omega
  have h2 : deg (n+1) = 5 := by unfold deg; split_ifs <;> omega
  rw [h1,h2]
  rw [h2] at hm
  exact cover9 hx hm
end
end TT
