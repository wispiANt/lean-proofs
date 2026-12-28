module

public import Joined.DesignationTilt
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools

namespace Window.Pairs

noncomputable section

private theorem uncentered_slice_exp {α : Type*} [DecidableEq α]
    (N : Finset α) (k : ℕ) (hk : k ≤ N.card) (z : α → ℝ)
    (L : ℝ) (_hL : 0 ≤ L) (hz : ∀ x ∈ N, |z x| ≤ L) (s : ℝ) :
    smean N k (fun A => Real.exp (s * ∑ x ∈ A, z x)) ≤
      Real.exp (s * ((k : ℝ) / N.card) * (∑ x ∈ N, z x) +
        s ^ 2 * ((k : ℝ) / N.card) * (∑ x ∈ N, z x ^ 2) * Real.exp (|s| * (2 * L))) := by
  rcases N.eq_empty_or_nonempty with rfl | hN
  · have : k = 0 := by simpa using hk
    subst k
    simp [smean_eq]
  let S := ∑ x ∈ N, z x
  let u := S / N.card
  let c (x : α) := z x - u
  have hcard : 0 < (N.card : ℝ) := by exact_mod_cast card_pos.mpr hN
  have hu : |u| ≤ L := by
    rw [show u = S / N.card by rfl, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    exact (abs_sum_le_sum_abs _ _).trans
      (by simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum hz)
  have hc : ∑ x ∈ N, c x = 0 := by
    simp only [c, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change S - (N.card : ℝ) * (S / N.card) = 0
    rw [mul_div_cancel₀ _ hcard.ne', sub_self]
  have hcL (x : α) (hx : x ∈ N) : |c x| ≤ 2 * L :=
    (abs_sub (z x) u).trans (by linarith [hz x hx])
  have hcSq : (∑ x ∈ N, c x ^ 2) ≤ ∑ x ∈ N, z x ^ 2 := by
    have he (x : α) : c x ^ 2 = z x ^ 2 - 2 * u * z x + u ^ 2 := by dsimp [c]; ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hSu : S = (N.card : ℝ) * u := by
      change _ = (N.card : ℝ) * (S / N.card)
      rw [mul_div_cancel₀ _ hcard.ne']
    change _ - 2 * u * S + _ ≤ _
    rw [hSu]
    nlinarith [mul_nonneg hcard.le (sq_nonneg u)]
  have hmean :
      smean N k (fun A => Real.exp (s * ∑ x ∈ A, z x)) =
      Real.exp (s * k * u) * smean N k (fun A => Real.exp (s * ∑ x ∈ A, c x)) := by
    rw [← smean_mul_left]
    apply smean_congr
    intro A _ hA
    rw [← Real.exp_add]
    congr 1
    simp only [c, sum_sub_distrib, sum_const, hA, nsmul_eq_mul]
    ring
  rw [hmean]
  refine (mul_le_mul_of_nonneg_left (smean_exp_linear hk hc hcL s) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hfac : 0 ≤ s ^ 2 * ((k : ℝ) / N.card) * Real.exp (|s| * (2 * L)) := by positivity
  have h := mul_le_mul_of_nonneg_left hcSq hfac
  change s * k * (S / N.card) + _ ≤ s * ((k : ℝ) / N.card) * S + _
  rw [show s * k * (S / N.card) = s * ((k : ℝ) / N.card) * S by ring]
  nlinarith only [h]

/-- The §31.4a uniform completion kernel. All marked subsets have the
same remaining population size. The exponent of the marked score
is multiplied by one minus the completion fraction. -/
theorem designation_completion_bound {α : Type*} [DecidableEq α]
    (M A : Finset α) (hA : A ⊆ M) (k : ℕ) (hk : k ≤ (M \ A).card)
    (z : α → ℝ) (L : ℝ) (hL : 0 ≤ L) (hz : ∑ x ∈ M, z x = 0)
    (hbound : ∀ x ∈ M, |z x| ≤ L) (s : ℝ) :
    let p := (k : ℝ) / (M \ A).card
    Real.exp (s * ∑ x ∈ A, z x) *
      smean (M \ A) k (fun B => Real.exp (s * ∑ x ∈ B, z x)) ≤
      Real.exp ((1 - p) * s * (∑ x ∈ A, z x) +
        s ^ 2 * p * (∑ x ∈ M, z x ^ 2) * Real.exp (|s| * (2 * L))) := by
  let N := M \ A
  let p := (k : ℝ) / N.card
  have hsum : (∑ x ∈ N, z x) = -(∑ x ∈ A, z x) := by
    have h := sum_sdiff (f := z) hA
    change (∑ x ∈ N, z x) + _ = _ at h
    linarith
  have hSq : (∑ x ∈ N, z x ^ 2) ≤ ∑ x ∈ M, z x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (uncentered_slice_exp N k hk z L hL (fun x hx => hbound x (sdiff_subset hx)) s)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ + (s * p * (∑ x ∈ N, z x) + _) ≤ (1 - p) * s * (∑ x ∈ A, z x) + _
  rw [hsum]
  have hp : 0 ≤ s ^ 2 * p * Real.exp (|s| * (2 * L)) := by dsimp [p]; positivity
  have h := mul_le_mul_of_nonneg_left hSq hp
  linarith only [h]

private theorem marked_mean_eq_ratio {α : Type*} [DecidableEq α]
    (M : Finset α) (n : ℕ) (w z : α → ℝ) (s : ℝ) :
    wmean M w n (fun A => Real.exp (s * ∑ x ∈ A, z x)) =
      es M (fun x => w x * Real.exp (s * z x)) n / es M w n := by
  unfold wmean
  congr 1
  unfold es
  apply sum_congr rfl
  intro A _
  change (∏ x ∈ A, w x) * Real.exp (s * ∑ x ∈ A, z x) = _
  rw [prod_mul_distrib, mul_sum, Real.exp_sum]

set_option maxHeartbeats 600000 in
/-- The marked designation and its uniform completion in §31.4a.
The finite moment bound allows a full completion, including an empty
complement, and covers either sign of the Laplace parameter. -/
theorem designation_completed_mgf {α : Type*} [DecidableEq α]
    (M : Finset α) (n k : ℕ) (hn : n + 1 ≤ M.card) (hk : k ≤ M.card - (n + 1))
    (w z : α → ℝ) (b R L : ℝ) (hb : 0 < b) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hw : ∀ x ∈ M, b ≤ w x) (hz : ∑ x ∈ M, z x = 0)
    (hbound : ∀ x ∈ M, |z x| ≤ L) (s : ℝ) (hs : |s| ≤ R) :
    let C := 4 * (((n : ℝ) + 1) / (((M.card : ℝ) - n) * (b / Real.exp (R * L)))) *
      Real.exp (R * L) * Real.sqrt (∑ x ∈ M, z x ^ 2) *
      (Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2) + R * Real.sqrt (∑ x ∈ M, z x ^ 2))
    let p := (k : ℝ) / ((M.card - (n + 1) : ℕ) : ℝ)
    wmean M w (n + 1) (fun A => Real.exp (s * ∑ x ∈ A, z x) *
      smean (M \ A) k (fun B => Real.exp (s * ∑ x ∈ B, z x))) ≤
      Real.exp (C * |(1 - p) * s| + s ^ 2 * p * (∑ x ∈ M, z x ^ 2) * Real.exp (|s| * (2 * L))) := by
  let C := 4 * (((n : ℝ) + 1) / (((M.card : ℝ) - n) * (b / Real.exp (R * L)))) *
    Real.exp (R * L) * Real.sqrt (∑ x ∈ M, z x ^ 2) *
    (Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2) + R * Real.sqrt (∑ x ∈ M, z x ^ 2))
  let p := (k : ℝ) / ((M.card - (n + 1) : ℕ) : ℝ)
  let t := (1 - p) * s
  let V := s ^ 2 * p * (∑ x ∈ M, z x ^ 2) * Real.exp (|s| * (2 * L))
  have hw' (x : α) (hx : x ∈ M) : 0 < w x := hb.trans_le (hw x hx)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    apply div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  have ht : |t| ≤ R := by
    rw [show |t| = (1 - p) * |s| by rw [show t = _ by rfl, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp₁)]]
    nlinarith [mul_nonneg hp (abs_nonneg s)]
  have hmarked : wmean M w (n + 1) (fun A => Real.exp (t * ∑ x ∈ A, z x)) ≤
      Real.exp (C * |t|) := by
    rw [marked_mean_eq_ratio]
    have hden := es_pos hw' hn
    have hnum := es_pos (M := M) (w := fun x => w x * Real.exp (t * z x))
      (fun x hx => mul_pos (hw' x hx) (Real.exp_pos _)) hn
    have hlog := designation_marked_log_mgf M n hn w z b R L hb hR hL hw hz hbound t ht
    have h := (le_abs_self _).trans hlog
    rw [← Real.log_div hnum.ne' hden.ne'] at h
    have H := Real.exp_le_exp.mpr h
    rwa [Real.exp_log (div_pos hnum hden)] at H
  change _ ≤ Real.exp (C * |t| + V)
  calc
    _ ≤ wmean M w (n + 1) (fun A => Real.exp V * Real.exp (t * ∑ x ∈ A, z x)) := by
      apply wmean_mono (fun x hx => (hw' x hx).le)
      intro A hA hc
      have hcard : (M \ A).card = M.card - (n + 1) := by rw [card_sdiff_of_subset hA, hc]
      have h := designation_completion_bound M A hA k (hcard.symm ▸ hk) z L hL hz hbound s
      rw [hcard] at h
      change _ ≤ Real.exp (t * (∑ x ∈ A, z x) + V) at h
      simpa only [add_comm _ V, Real.exp_add] using h
    _ ≤ _ := by
      rw [wmean_mul_const, Real.exp_add, mul_comm (Real.exp (C * |t|)) (Real.exp V)]
      exact mul_le_mul_of_nonneg_left hmarked (Real.exp_pos _).le

end
end Window.Pairs
