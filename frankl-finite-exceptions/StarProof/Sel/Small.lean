module

public import StarProof.Slices.Dev
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset
namespace Sel
open Slices
open StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {d r : ℕ}

theorem small_num {r a ρ X c : ℝ} (hr : 200 ≤ r) (ha : 0 < a) (ha2 : ρ * a ≤ 0.882)
    (hρ : ρ ≤ 0.0136848) (hX : X ≤ ρ * a) (hc : c = 0.0585 / (r - 1))
    (h : 0 ≤ a * (X - 1) + (r * a * c + r * (X * (1/(r-1))^2 / (4 * c)))) : False := by
  have hr1 : 0 < r - 1 := by linarith
  have hq : r / (r - 1) ≤ 1.005026 := by rw [div_le_iff₀ hr1]; norm_num at *; linarith
  have hq0 : 0 ≤ r / (r - 1) := div_nonneg (by linarith) hr1.le
  have e1 : r * a * c = 0.0585 * a * (r / (r - 1)) := by rw [hc]; ring
  have e2 : r * (X * (1/(r-1))^2 / (4 * c)) = X * (r / (r - 1)) / 0.234 := by rw [hc]; field_simp; ring
  rw [e1, e2] at h
  have h1 : X ≤ 0.0136848 * a := hX.trans (mul_le_mul_of_nonneg_right hρ ha.le)
  have h2 : X * (r / (r - 1)) ≤ 0.0136848 * a * 1.005026 := by
    refine (mul_le_mul_of_nonneg_right h1 hq0).trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have h3 : 0.0585 * a * (r / (r - 1)) ≤ 0.0585 * a * 1.005026 := mul_le_mul_of_nonneg_left hq (by positivity)
  have h4 : a * (X - 1) ≤ a * (0.882 - 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  norm_num at *; linarith

theorem small_a {ρ : ℝ} (hd : 1 ≤ d) (hr : 200 ≤ r) (hI : I.card = r) (hV : V.card = r * d)
    (hinc : ∀ i ∈ I, Inc V (ms D i)) (hρ : ρ ≤ 0.0136848)
    (ha : 0 < ∑ i ∈ I, (1 - ld V d (ms D i))) (ha2 : ρ * ∑ i ∈ I, (1 - ld V d (ms D i)) ≤ 0.882)
    (hX : ∑ i ∈ I, avg (V.erase (top V)) d (ms D i) ≤ ρ * ∑ i ∈ I, (1 - ld V d (ms D i))) :
    Rainbow d I V D := by
  classical
  have hrR : (200:ℝ) ≤ r := by exact_mod_cast hr
  have hG : Gr V r d (top V) (top (V.erase (top V))) :=
    { two (by rw [hV]; nlinarith) with hu := hd, hl := by omega, hV := hV }
  set v := top V with hv
  have hbig := hG.big; have hc1 := hG.card1
  set a := ∑ i ∈ I, (1 - ld V d (ms D i)) with had
  set U := V.erase v
  set x : ι → ℝ := fun j => avg U d (ms D j)
  have hx0 : ∀ j, 0 ≤ x j := fun j => mean_nonneg j
  have hr1 : (0:ℝ) < (r:ℝ) - 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 0.0585 / ((r:ℝ) - 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by norm_num) hr1
  by_contra hn
  have hbad : ∀ i ∈ I, ∀ P ⊆ U, P.card = d - 1 → D i (insert v P) →
      1 ≤ ∑ j ∈ I, avg (V \ insert v P) d (ms D j) := by
    intro i hi P hP hc hD
    by_contra hlt
    push Not at hlt
    have p1 : insert v P ⊆ V := insert_subset hG.v_mem (hP.trans (erase_subset _ _))
    have p2 : (insert v P).card = d := by
      rw [card_insert_of_notMem fun e => (mem_erase.mp (hP e)).1 rfl, hc]; omega
    refine hn (Rainbow.add hi p1 p2 hD (finish (r-1) _ _ (by rw [card_erase_of_mem hi, hI]) ?_ ?_))
    · rw [card_sdiff_of_subset p1, p2, hV, Nat.sub_mul, one_mul]
    · refine (sum_le_sum_of_subset_of_nonneg (erase_subset i I) fun j _ _ => mean_nonneg j).trans_lt hlt
  set X := ∑ j ∈ I, x j
  -- one index and one other family
  have hone : ∀ i ∈ I, ∀ j ∈ I, avg U (d-1) (fun P => (1 - ms D i (insert v P)) *
      (avg (V \ insert v P) d (ms D j) - x j)) ≤ (1 - ld V d (ms D i)) * c +
        x j * (1/((r:ℝ)-1))^2 / (4 * c) := by
    intro i _ j _
    have h1 := div_sq_le hr1 ((hG.dev1 (F := ms D j) (ms_bounds j)).trans (sub_le_self _ (sq_nonneg _)))
    have h2 : avg U (d-1) (fun P => (1 - ms D i (insert v P)) *
      (avg (V \ insert v P) d (ms D j) - x j)) ≤ avg U (d-1) (fun P => (1 - ms D i (insert v P)) * c +
        (avg (V \ insert v P) d (ms D j) - x j)^2 * (1 / (4 * c))) := by
      refine avg_mono fun P _ _ => ?_
      set δ := avg (V \ insert v P) d (ms D j) - x j
      have h3 : δ ≤ c + δ^2 * (1 / (4 * c)) := by
        have : 0 ≤ (δ - 2 * c)^2 * (1 / (4 * c)) := by positivity
        have e : (δ - 2 * c)^2 * (1 / (4 * c)) = δ^2 * (1 / (4 * c)) - δ + c := by field_simp; ring
        linarith
      have h4 : 0 ≤ δ^2 * (1 / (4 * c)) := by positivity
      have h5 := ms_nonneg (D := D) i (insert v P)
      have h6 := ms_le (D := D) i (insert v P)
      nlinarith
    refine h2.trans ?_
    rw [avg_add, avg_mul_right, avg_mul_right, avg_sub, avg_const (by omega), hG.ld_eq,
      div_eq_mul_one_div (x j * _)]
    gcongr
  have h0 : 0 ≤ ∑ i ∈ I, avg U (d-1) (fun P => (1 - ms D i (insert v P)) *
      ((X - 1) + ∑ j ∈ I, (avg (V \ insert v P) d (ms D j) - x j))) := by
    refine sum_nonneg fun i hi => avg_nonneg fun P hP hc => ?_
    by_cases hD : D i (insert v P)
    · rw [sum_sub_distrib]
      have := hbad i hi P hP hc hD
      rw [ms_of hD]; simp only [sub_zero, one_mul]; linarith
    · rw [ms_not hD]; simp
  have h1 : ∑ i ∈ I, avg U (d-1) (fun P => (1 - ms D i (insert v P)) *
      ((X - 1) + ∑ j ∈ I, (avg (V \ insert v P) d (ms D j) - x j))) ≤
      ∑ i ∈ I, ((1 - ld V d (ms D i)) * (X - 1) + ∑ j ∈ I, ((1 - ld V d (ms D i)) * c +
        x j * (1/((r:ℝ)-1))^2 / (4 * c))) := by
    refine sum_le_sum fun i hi => ?_
    simp only [mul_add, mul_sum]
    rw [avg_add, avg_mul_right, avg_sum, avg_sub, avg_const (by omega), ← hG.ld_eq]
    exact add_le_add le_rfl (sum_le_sum fun j hj => hone i hi j hj)
  have h2 : ∑ i ∈ I, ((1 - ld V d (ms D i)) * (X - 1) + ∑ j ∈ I, ((1 - ld V d (ms D i)) * c +
        x j * (1/((r:ℝ)-1))^2 / (4 * c))) =
      a * (X - 1) + (r * a * c + r * (X * (1/((r:ℝ)-1))^2 / (4 * c))) := by
    simp only [sum_add_distrib, sum_const, hI, nsmul_eq_mul, ← sum_mul, ← mul_sum, ← sum_div, ← had]
    ring
  rw [h2] at h1
  exact small_num hrR ha ha2 hρ hX hc (h0.trans h1)

end Sel
