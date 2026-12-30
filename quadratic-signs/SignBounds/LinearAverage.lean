module
public import SignBounds.Linear
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

/-- Characteristic function of an arbitrary finite linear form, in counting measure. -/
theorem lin_cos (a : Fin n → ℝ) (u t : ℝ) :
    ∑ x, Real.cos (u + t * lin a x) =
      Fintype.card (Cube n) * Real.cos u * ∏ i, Real.cos (t * a i) := by
  induction n generalizing u with
  | zero => simp [lin, Cube]
  | succ n ih =>
    let f (x : Cube (n+1)) := Real.cos (u + t * lin a x)
    let b (i : Fin n) := a i.succ
    have h (v : Bool) : ∑ x : Cube n, f (Fin.cons v x) =
        Fintype.card (Cube n) * Real.cos (u + t * (a 0 * sign v)) *
          ∏ i, Real.cos (t * b i) := by
      rw [← ih b]
      apply sum_congr rfl
      intro x _
      simp only [f,lin, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ, b, mul_add, add_assoc]
    change ∑ x, f x = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ x : Cube n, f (Fin.cons true x)) + (∑ x : Cube n, f (Fin.cons false x)) = _
    rw [h, h, Fin.prod_univ_succ]
    simp [sign, b, Cube, pow_succ, Real.cos_add]
    ring

theorem lin_amgm (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 3) (t : ℝ) :
    |∏ i, Real.cos (t * a i)| ≤
      ∑ i, (a i^2 / 3) * |Real.cos (t * a i)| ^ ((3:ℝ) / a i^2) := by
  let w i := a i^2 / 3
  let z i := |Real.cos (t * a i)| ^ ((3:ℝ) / a i^2)
  have hw : ∑ i, w i = 1 := by
    simp only [w, div_eq_mul_inv, ← sum_mul, ha]
    norm_num
  have eq (i) : z i ^ w i = |Real.cos (t * a i)| := by
    unfold w z
    rw [← Real.rpow_mul (abs_nonneg _)]
    by_cases h : a i = 0
    · simp [h]
    · rw [show (3:ℝ)/a i^2 * (a i^2/3) = 1 by field_simp, Real.rpow_one]
  have h := Real.geom_mean_le_arith_mean_weighted univ w z
    (by intro i _; unfold w; positivity) hw
    (by intro i _; unfold z; positivity)
  simp_rw [eq] at h
  rw [abs_prod]
  exact h

/-- The finite spectrum of the scalar majorant. Its constant term is separate. -/
structure LinSpectrum where
  J : Finset ℕ
  c : ℕ → ℝ
  θ : ℝ

namespace LinSpectrum

def P (D : LinSpectrum) (u : ℝ) :=
  D.c 0 + ∑ j ∈ D.J, D.c j * Real.cos (j * D.θ * u)

def H (D : LinSpectrum) (v : ℝ) :=
  ∑ j ∈ D.J, |D.c j| * |Real.cos (j * D.θ * v)| ^ ((3:ℝ)/v^2)

theorem avg (D : LinSpectrum) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 3) :
    ∑ x, D.P (lin a x) ≤ (Fintype.card (Cube n) : ℝ) *
      (D.c 0 + ∑ i, a i^2/3 * D.H (a i)) := by
  let N := (Fintype.card (Cube n) : ℝ)
  have hn : 0 ≤ N := by unfold N; positivity
  have h (j : ℕ) :
      ∑ x, D.c j * Real.cos (j * D.θ * lin a x) ≤
      N * ∑ i, a i^2/3 * (|D.c j| *
        |Real.cos (j * D.θ * a i)| ^ ((3:ℝ)/a i^2)) := by
    have hc := lin_cos a 0 (j*D.θ)
    simp only [zero_add, Real.cos_zero, mul_one] at hc
    rw [← mul_sum, hc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (lin_amgm a ha _) (abs_nonneg _)).trans
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)
  unfold P H
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, mul_add]
  apply add_le_add le_rfl
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := D.J)]
  have hh := sum_le_sum (fun j (_ : j ∈ D.J) => h j)
  simp_rw [mul_sum] at hh
  exact hh

/-- Only two types of one-variable inequalities are left after the averaging step. -/
structure Majorant (D : LinSpectrum) (k : ℝ) : Prop where
  hk : 0 < k
  hp : 0 ≤ D.P 1
  nonneg : ∀ u, 0 ≤ D.P u
  tangent : ∀ u, D.P 1 + k * (1-u^2) ≤ D.P u

def PowerBound (D : LinSpectrum) : Prop :=
  ∀ v : ℝ, 0 < v → v ≤ 1 →
    D.H v ≤ 3/4 * D.P 1 - D.c 0 ∧ (D.H v = 3/4 * D.P 1 - D.c 0 → v = 1)

theorem majorant_sum (D : LinSpectrum) {k : ℝ} (h : D.Majorant k)
    (B : Finset (Cube n)) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 3) :
    (Fintype.card (Cube n) - (B.card : ℝ)) * (D.P 1 + k) -
      k * (Fintype.card (Cube n) * 3 - ∑ x ∈ B, lin a x^2) ≤ ∑ x, D.P (lin a x) := by
  have h1 : ∑ x ∈ Bᶜ, (D.P 1 + k - k * lin a x^2) ≤ ∑ x ∈ Bᶜ, D.P (lin a x) := by
    apply sum_le_sum
    intro x _
    linarith [h.tangent (lin a x)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_compl,
    Nat.cast_sub (card_le_univ B)] at h1
  have h2 := sum_add_sum_compl B (fun x => lin a x^2)
  rw [lin_sq, ha] at h2
  have h3 := sum_add_sum_compl B (fun x => D.P (lin a x))
  have h4 : 0 ≤ ∑ x ∈ B, D.P (lin a x) := sum_nonneg fun x _ => h.nonneg _
  linarith [congrArg (fun t => k * t) h2]

theorem H_abs (D : LinSpectrum) (v : ℝ) : D.H |v| = D.H v := by
  unfold H
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
  · simp [abs_of_nonpos h]

theorem box (D : LinSpectrum) {k : ℝ} (h : D.Majorant k) (hH : D.PowerBound) :
    LinearBox n := by
  intro B hB a ha hc hm
  let N := (Fintype.card (Cube n) : ℝ)
  let w i := a i^2/3
  let K := 3/4 * D.P 1 - D.c 0
  let m := ∑ x ∈ B, lin a x^2
  have hn : 0 < N := by unfold N; positivity
  have hb : 4 * (B.card : ℝ) ≤ N := by unfold N; exact_mod_cast hB
  have hw : ∑ i, w i * K = K := by
    simp only [w, ← sum_mul, div_eq_mul_inv, ha]
    ring
  have ht (i) (hi : a i ≠ 0) :
      D.H (a i) ≤ K ∧ (D.H (a i) = K → |a i| = 1) := by
    have hv : |a i| ≤ 1 := by nlinarith [sq_abs (a i), hc i]
    have hq := hH _ (abs_pos.mpr hi) hv
    rw [H_abs] at hq
    exact hq
  have hl (i) : w i * D.H (a i) ≤ w i * K := by
    by_cases h0 : a i = 0
    · simp [w, h0]
    exact mul_le_mul_of_nonneg_left (ht i h0).1 (by unfold w; positivity)
  have hsum : ∑ i, w i * D.H (a i) ≤ K := by
    rw [← hw]
    exact sum_le_sum fun i _ => hl i
  have hpair : (N-B.card)*(D.P 1+k)-k*(N*3-m) ≤
      N*(D.c 0+∑ i, w i*D.H (a i)) :=
    (D.majorant_sum h B a ha).trans (D.avg a ha)
  have hstep : N*K + k*(m-9/4*N) ≤ N * ∑ i, w i*D.H (a i) := by
    have hh := mul_le_mul_of_nonneg_right hb (add_nonneg h.hp h.hk.le)
    unfold K
    linarith
  change 9 * N ≤ 4 * m at hm
  change 4 * m = 9 * N ∧ _
  constructor
  · have ht' := hstep.trans (mul_le_mul_of_nonneg_left hsum hn.le)
    have hh : m-9/4*N ≤ 0 := by
      apply le_of_mul_le_mul_left _ h.hk
      linarith
    linarith
  · have he : ∑ i, w i * D.H (a i) = ∑ i, w i * K := by
      rw [hw]
      apply le_antisymm hsum
      apply le_of_mul_le_mul_left _ hn
      linarith [mul_nonneg h.hk.le (show 0 ≤ m-9/4*N by linarith)]
    intro i
    by_cases h0 : a i = 0
    · exact Or.inl h0
    right
    have hp : 0 < w i := by unfold w; positivity
    have heq : w i * D.H (a i) = w i * K := by
      by_contra! hne
      exact (ne_of_lt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,lt_of_le_of_ne (hl i) hne⟩)) he
    have habs := (ht i h0).2 (mul_left_cancel₀ hp.ne' heq)
    rw [← sq_abs, habs, one_pow]

end LinSpectrum
end QuadraticSigns
