module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! Counting by thresholds: the integration over `u` in Ma, arXiv:2612.29659, Lemmas 3.3 and 5.1. -/
open Finset MeasureTheory intervalIntegral
namespace Ma
variable {ι κ μ : Type*}

theorem low_int {N x : ℝ} (hx : 0 ≤ x) (hN : x ≤ N) (c : ℝ) :
    IntervalIntegrable (fun u => if u < x then c else 0) volume 0 N ∧ ∫ u in (0 : ℝ)..N, (if u < x then c else 0) = c * x := by
  have i1 : IntervalIntegrable (fun u => if u < x then c else 0) volume 0 x :=
    (intervalIntegrable_const (c := c)).congr_ae (by
      rw [Set.uIoc_of_le hx, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
      rw [ite_eq_left hu.2])
  have i2 : IntervalIntegrable (fun u => if u < x then c else 0) volume x N :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (by
      rw [Set.uIoc_of_le hN]; intro u hu; simp only [ite_eq_right (not_lt.mpr hu.1.le)])
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2]
  have e1 : ∫ u in (0 : ℝ)..x, (if u < x then c else 0) = c * x := by
    rw [integral_of_le hx, ← integral_Ioc_eq_integral_Ioo.symm, setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => c) (fun u hu => ite_eq_left hu.2)]
    simp [hx, mul_comm]
  have e2 : ∫ u in x..N, (if u < x then c else 0) = 0 := by
    rw [integral_of_le hN, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => (0 : ℝ)) (fun u hu => ite_eq_right (not_lt.mpr hu.1.le))]
    simp
  rw [e1, e2, add_zero]

theorem high_int {N x : ℝ} (hx : 0 ≤ x) (hN : x ≤ N) :
    IntervalIntegrable (fun u => if N - x < u then (1 : ℝ) else 0) volume 0 N ∧
    ∫ u in (0 : ℝ)..N, (if N - x < u then (1 : ℝ) else 0) = x := by
  obtain ⟨h1, h2⟩ := low_int hx hN 1
  have h3 := h1.comp_sub_left N
  rw [sub_zero, sub_self] at h3
  have e : (fun u => if N - x < u then (1 : ℝ) else 0) = fun u => if N - u < x then (1 : ℝ) else 0 := by
    funext u; congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [e]
  refine ⟨h3.symm, ?_⟩
  rw [integral_comp_sub_left (fun u => if u < x then (1 : ℝ) else 0) N, sub_self, sub_zero, h2, one_mul]

/-- If the weight above every threshold `u` on the left is at most that on the right, then so are the moments. The
members of `C` count for `u` in an interval of length `z c` at the upper end. -/
theorem cake (A : Finset ι) (B : Finset κ) (C : Finset μ) (p x : ι → ℝ) (q y : κ → ℝ) (z : μ → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hx : ∀ a ∈ A, 0 ≤ x a ∧ x a ≤ N) (hy : ∀ b ∈ B, 0 ≤ y b ∧ y b ≤ N) (hz : ∀ c ∈ C, 0 ≤ z c ∧ z c ≤ N)
    (h : ∀ u, 0 < u → u < N → ∑ a ∈ A, (if u < x a then p a else 0) ≤
      ∑ b ∈ B, (if u < y b then q b else 0) + ∑ c ∈ C, if N - z c < u then (1 : ℝ) else 0) :
    ∑ a ∈ A, p a * x a ≤ ∑ b ∈ B, q b * y b + ∑ c ∈ C, z c := by
  have iA := fun a ha => low_int (hx a ha).1 (hx a ha).2 (p a)
  have iB := fun b hb => low_int (hy b hb).1 (hy b hb).2 (q b)
  have iC := fun c hc => high_int (hz c hc).1 (hz c hc).2
  have jA := IntervalIntegrable.sum A fun a ha => (iA a ha).1
  have jB := IntervalIntegrable.sum B fun a ha => (iB a ha).1
  have jC := IntervalIntegrable.sum C fun a ha => (iC a ha).1
  have h1 := integral_mono_on_of_le_Ioo hN jA (jB.add jC) (fun u hu => by
    simpa only [Finset.sum_apply, Pi.add_apply] using h u hu.1 hu.2)
  have eA : ∫ u in (0 : ℝ)..N, (∑ a ∈ A, fun u => if u < x a then p a else 0) u = ∑ a ∈ A, p a * x a := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum fun a ha => (iA a ha).1]; exact sum_congr rfl fun a ha => (iA a ha).2
  have eB : ∫ u in (0 : ℝ)..N, (∑ a ∈ B, fun u => if u < y a then q a else 0) u = ∑ a ∈ B, q a * y a := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum fun a ha => (iB a ha).1]; exact sum_congr rfl fun a ha => (iB a ha).2
  have eC : ∫ u in (0 : ℝ)..N, (∑ a ∈ C, fun u => if N - z a < u then (1 : ℝ) else 0) u = ∑ a ∈ C, z a := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum fun a ha => (iC a ha).1]; exact sum_congr rfl fun a ha => (iC a ha).2
  rw [eA] at h1
  refine h1.trans_eq ?_
  rw [← eB, ← eC, ← integral_add jB jC]
end Ma
