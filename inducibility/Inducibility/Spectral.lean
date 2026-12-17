module
public import Inducibility.Model
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset Matrix
open scoped Classical

variable {α : Type} [Fintype α] (M : Model α)
namespace Spectral

lemma flipA (i j : α) : M.A i j = M.A j i := by
  unfold A
  rw [show M.rel i j ↔ M.rel j i from ⟨M.symm, M.symm⟩]

lemma Ann (i j : α) : 0 ≤ M.A i j := by unfold A; split <;> norm_num
lemma Ale (i j : α) : M.A i j ≤ 1 := by unfold A; split <;> norm_num

def T : Matrix α α ℝ := Matrix.of fun i j => √(M.w i) * M.A i j * √(M.w j)

lemma herm : (T M).IsHermitian := by
  ext i j
  simp [T, flipA M j i]
  ring

lemma moment (k : ℕ) : ((T M)^k).trace = ∑ i, (herm M).eigenvalues i ^ k := by
  conv_lhs => rw [(herm M).spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

lemma var : M.V = (∑ i, M.w i * M.d i ^ 2) - M.p^2 := by
  have hp : ∑ i, M.w i * M.d i = M.p := rfl
  unfold V
  simp_rw [show ∀ i, M.w i * (M.d i - M.p)^2 =
    M.w i * M.d i ^ 2 - M.w i * M.d i * (2*M.p) + M.w i * M.p^2 from by intro i; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp, M.total]
  ring

lemma second : (T M ^ 2).trace = M.p := by
  simp only [sq, trace, diag_apply, Matrix.mul_apply, p, d, mul_sum, T, of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [flipA M j i]
  unfold A
  split
  · linear_combination (M.w j) * Real.sq_sqrt (M.pos i) + (√(M.w i))^2 * Real.sq_sqrt (M.pos j)
  · ring

lemma third : (T M ^ 3).trace = M.p^2 + M.V - M.D := by
  rw [var, add_sub_cancel, pow_succ, sq (T M)]
  simp only [D, Dv, d, sq, trace, diag_apply, Matrix.mul_apply, T, of_apply, sum_mul, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [flipA M j i, flipA M k j]
  have h : √(M.w i)^2 * √(M.w j)^2 * √(M.w k)^2 = M.w i * M.w j * M.w k := by
    simp [Real.sq_sqrt (M.pos _)]
  linear_combination M.A i k * M.A j k * M.A i j * h

set_option maxHeartbeats 800000 in
lemma fourth_path : (T M ^ 4).trace ≤ ∑ i, ∑ j, M.w i * M.w j * M.A i j * (M.d i * M.d j) := by
  rw [pow_succ, pow_succ, sq (T M)]
  simp only [d, trace, diag_apply, Matrix.mul_apply, T, of_apply, sum_mul, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    sum_le_sum fun l _ => ?_
  rw [flipA M j i, flipA M k j]
  have h : √(M.w i)^2 * √(M.w j)^2 * √(M.w k)^2 * √(M.w l)^2 =
      M.w i * M.w j * M.w k * M.w l := by simp [Real.sq_sqrt (M.pos _)]
  have h' := mul_le_mul_of_nonneg_left (Ale M l k)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (M.pos i) (M.pos j)) (M.pos k)) (M.pos l)) (Ann M i l)) (Ann M j k)) (Ann M i j))
  linear_combination M.A i l * M.A l k * M.A j k * M.A i j * h + h'

lemma fourth {Δ : ℝ} (hd : ∀ i, M.d i ≤ Δ) :
    (T M ^ 4).trace ≤ M.p^3 + (2*M.p + Δ)*M.V := by
  have aux : (∑ i, ∑ j, M.w i * M.w j * M.A i j * M.d i^2) =
      ∑ i, M.w i * M.d i^3 := by
    refine sum_congr rfl fun i _ => ?_
    rw [show M.w i * M.d i^3 = M.w i * M.d i^2 * M.d i by ring]
    conv_rhs => rhs; unfold d
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have aux' : (∑ i, ∑ j, M.w i * M.w j * M.A i j * M.d j^2) =
      ∑ i, M.w i * M.d i^3 := by
    rw [sum_comm, ← aux]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [flipA M j i]
    ring
  apply (fourth_path M).trans
  calc
    _ ≤ ∑ i, ∑ j, (M.w i * M.w j * M.A i j * M.d i^2 +
        M.w i * M.w j * M.A i j * M.d j^2) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      linear_combination mul_nonneg (mul_nonneg (mul_nonneg (M.pos i) (M.pos j))
        (Ann M i j)) (sq_nonneg (M.d i - M.d j)) / 2
    _ = ∑ i, M.w i * M.d i^3 := by
      simp only [← sum_div, sum_add_distrib, aux, aux']
      ring
    _ ≤ ∑ i, (M.w i * M.d i * (3*M.p^2) - M.w i * (2*M.p^3) +
        (2*M.p + Δ) * (M.w i * (M.d i - M.p)^2)) := by
      refine sum_le_sum fun i _ => ?_
      linear_combination mul_le_mul_of_nonneg_right (hd i)
        (mul_nonneg (M.pos i) (sq_nonneg (M.d i - M.p)))
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum, M.total,
        show ∑ i, M.w i * M.d i = M.p from rfl, ← V]
      ring

lemma threshold (x p : ℝ) (hp : 0 < p) :
    |3*p^2*x^2 - 2*p*x^3 - (if p < 2*x then p^4 else 0)| ≤
      8*(x^4 - 2*p*x^3 + p^2*x^2) := by
  have low (z : ℝ) (hz : 2*z ≤ p) :
      |3*p^2*z^2 - 2*p*z^3| ≤ 8*(z^4 - 2*p*z^3 + p^2*z^2) := by
    rw [abs_of_nonneg (by
      convert mul_nonneg (mul_nonneg hp.le (sq_nonneg z)) (show 0 ≤ 3*p-2*z by linarith) using 1
      ring)]
    linear_combination mul_nonneg (sq_nonneg z)
      (mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 5*p-4*z by linarith))
  split
  · rw [← abs_neg]
    convert low (p-x) (by linarith) using 2 <;> ring
  · rw [sub_zero]
    exact low x (by linarith)

lemma round {Δ : ℝ} (hp : 0 < M.p) (hd : ∀ i, M.d i ≤ Δ) :
    ∃ N : ℕ, |M.p^3 - N*M.p^4| ≤ 18*Δ*M.R := by
  let e := (herm M).eigenvalues
  let s := univ.filter fun i => M.p < 2 * e i
  refine ⟨s.card, ?_⟩
  have h := (abs_sum_le_sum_abs (fun i =>
    3*M.p^2*e i^2 - 2*M.p*e i^3 - (if M.p < 2*e i then M.p^4 else 0)) univ).trans
    (sum_le_sum fun i _ => threshold (e i) _ hp)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul] at h
  change |3 * M.p^2 * (∑ i, e i ^ 2) - 2 * M.p * (∑ i, e i ^ 3) - s.card * M.p^4| ≤ _ at h
  unfold e at h
  rw [← moment, ← moment, ← moment, second, third, abs_le] at h
  have hV : 0 ≤ M.V := sum_nonneg fun i _ => mul_nonneg (M.pos _) (sq_nonneg _)
  have hD : 0 ≤ M.D := sum_nonneg fun v _ => mul_nonneg (M.pos v)
    (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (M.pos i) (M.pos j)) (Ann M v i))
        (Ann M v j)) (sub_nonneg.mpr (Ale M i j)))
  have hΔ : M.p ≤ Δ := calc
    _ ≤ ∑ i, M.w i * Δ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (M.pos i)
    _ = _ := by rw [← sum_mul, M.total, one_mul]
  unfold R
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, fourth M hd,
    mul_le_mul_of_nonneg_right hΔ hV, mul_le_mul_of_nonneg_right hΔ hD,
    mul_nonneg hp.le hV, mul_nonneg hp.le hD]

lemma nearest {x : ℝ} {q : ℕ} (h : |x-q| ≤ 1/2) (N : ℕ) :
    |x-q| ≤ |x-N| := by
  rcases lt_trichotomy N q with hn|rfl|hn
  · have hl : (N : ℝ) + 1 ≤ q := by exact_mod_cast hn
    linarith [le_abs_self (x-N), (abs_le.mp h).1]
  · exact le_rfl
  · have hl : (q : ℝ) + 1 ≤ N := by exact_mod_cast hn
    linarith [neg_le_abs (x-N), (abs_le.mp h).2]
end Spectral

theorem spectral_rounding {Δ : ℝ} {q : ℕ} (hq : 0 < q)
    (hp : 0 < M.p) (hd : ∀ i, M.d i ≤ Δ) (h : |1/M.p-q| ≤ 1/2) :
    |M.p - 1/(q : ℝ)| ≤ 18*Δ*M.R / (q*M.p^3) := by
  obtain ⟨N,hN⟩ := Spectral.round M hp hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (q:ℝ)*M.p^3 by positivity),
    ← abs_mul]
  calc
    _ = |1/M.p-q| * M.p^4 := by
      rw [← abs_of_pos (show 0 < M.p^4 by positivity), ← abs_mul, ← abs_neg]
      congr 1
      field_simp
      ring
    _ ≤ |1/M.p-N| * M.p^4 := mul_le_mul_of_nonneg_right (Spectral.nearest h N) (by positivity)
    _ = |M.p^3 - N*M.p^4| := by
      conv_lhs => rw [← abs_of_pos (show 0 < M.p^4 by positivity), ← abs_mul]
      congr 1
      field_simp
    _ ≤ _ := hN

end Inducibility.Model
