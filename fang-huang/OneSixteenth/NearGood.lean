module
public import OneSixteenth.CertNear
public import OneSixteenth.Uniform.Envelope
public import OneSixteenth.NearGood.Scalar
public import OneSixteenth.NearGood.Core

@[expose] public section


/-! # Near families for `n ≥ 60`

The comparison of `near_core`, made uniform: the certificate check of `nearCheck_sound` (CertNear.lean) is replaced by the envelope
(`envelope`, Uniform/Envelope.lean) and the scalar bounds (2) with `c = 3/4`
(NearGood/Scalar.lean). The bound `b` is `max(|y|, 1/(N-1))`. -/
namespace FangHuang
open Finset

/-- Binomial coefficients grow towards the middle. -/
theorem choose_ge (N k j : ℕ) (hkj : k ≤ j) (hjN : k + j ≤ N) : N.choose k ≤ N.choose j := by
  have half : ∀ j, k ≤ j → 2*j ≤ N → N.choose k ≤ N.choose j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro h2
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  rcases le_or_gt (2*j) N with h | h
  · exact half j hkj h
  · rw [← Nat.choose_symm (show j ≤ N by omega)]
    exact half (N-j) (by omega) (by omega)

/-- The partial row sum before a coefficient past the middle. -/
theorem sum_choose_ge (N q : ℕ) (hq : q ≤ N) :
    (2*q-N) * N.choose q ≤ ∑ i ∈ range q, N.choose i := by
  calc (2*q-N) * N.choose q = ∑ _i ∈ Ico (N-q) q, N.choose q := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
    _ ≤ ∑ i ∈ Ico (N-q) q, N.choose i := by
        refine sum_le_sum fun i hi => ?_
        have hi := mem_Ico.mp hi
        rw [← Nat.choose_symm hq]
        exact choose_ge N (N-q) i hi.1 (by omega)
    _ ≤ ∑ i ∈ range q, N.choose i :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega) (by simp)

/-- **Near families, `n ≥ 60`.** -/
theorem near_good (n t : ℕ) (hn : 60 ≤ n) (ht : 3 ≤ t) (htn : t + 4 ≤ n) (w : ℕ → ℝ) (hw : Base n w)
    (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ) (H : Near n w η1 η2 η3 η4 V) : Good n t w := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, t = q+1 := ⟨t-1, by omega⟩
  have hqN : q ≤ N := by omega
  set C : ℝ := (N.choose q : ℝ) with hC
  have C0 : 0 < C := choose_pos' hqN
  set L : ℕ → ℝ := fun j => (lam (N+2) (q+1) j : ℝ) / C with hL
  have eK (l : ℕ) (hl : l ≤ N) : L (l+2) = KK N q l := by
    simp only [hL, KK]; rw [lam_two_add N q l hl]
  set y := yv N q with hyv
  set z := KK N q 2 with hzv
  set b := max |y| (1/((N:ℝ)-1)) with hb
  have Nr : (58:ℝ) ≤ N := by exact_mod_cast (show 58 ≤ N by omega)
  have qr2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have qrN : (q:ℝ) + 2 ≤ N := by exact_mod_cast (show q + 2 ≤ N by omega)
  have hy : y * N = N - 2*q := by
    simp only [hyv, yv]; field_simp
  have hz : z * (N-1) = N * y^2 - 1 := by rw [← KK_two N q hqN (by omega)]; ring
  have h3 := KK_three N q hqN (by omega)
  have y1 : |y| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨kb2, kb3⟩ := NG.k23_le N y z (KK N q 3) b Nr y1 (by rw [← hz]; ring) h3 hb
  -- the level-one value
  set x := L 1 with hx
  obtain ⟨p, rfl⟩ : ∃ p, q = p+2 := ⟨q-2, by omega⟩
  have hl1 : (lam (N+2) (p+2+1) 1 : ℝ) = C + 2 * ∑ i ∈ range (p+2), (N.choose i : ℝ) := by
    rw [lam_one]; push_cast; rfl
  have xC : x * C = C + 2 * ∑ i ∈ range (p+2), (N.choose i : ℝ) := by
    rw [hx, hL]; simp only; rw [hl1]; field_simp
  set r1 := (N.choose (p+1) : ℝ) / C
  set r2 := (N.choose p : ℝ) / C
  have c1 := Nat.choose_succ_right_eq N (p+1)
  have c0 := Nat.choose_succ_right_eq N p
  have c1' : (N.choose (p+2) : ℝ) * (p+2) = N.choose (p+1) * ((N:ℝ) - (p+1)) := by
    have := congrArg (fun m : ℕ => (m:ℝ)) c1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show p+1 ≤ N by omega)] at this
    linarith
  have c0' : (N.choose (p+1) : ℝ) * (p+1) = N.choose p * ((N:ℝ) - p) := by
    have := congrArg (fun m : ℕ => (m:ℝ)) c0
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show p ≤ N by omega)] at this
    linarith
  have hr1 : r1 * ((N:ℝ) - (p+2:ℕ) + 1) = (p+2:ℕ) := by
    simp only [r1]; rw [div_mul_eq_mul_div, div_eq_iff C0.ne']; push_cast; rw [hC]; linarith
  have hr2 : r2 * (((N:ℝ) - (p+2:ℕ) + 1) * ((N:ℝ) - (p+2:ℕ) + 2)) = (p+2:ℕ) * ((p+2:ℕ) - 1) := by
    simp only [r2]; rw [div_mul_eq_mul_div, div_eq_iff C0.ne']; push_cast; rw [hC]
    linear_combination (-((N:ℝ) - p - 1)) * c0' - (p+1) * c1'
  have hxr : 1 + 2*r1 + 2*r2 ≤ x := by
    have s : (N.choose p : ℝ) + N.choose (p+1) ≤ ∑ i ∈ range (p+2), (N.choose i : ℝ) := by
      rw [sum_range_succ, sum_range_succ]
      have : 0 ≤ ∑ i ∈ range p, (N.choose i : ℝ) := by positivity
      linarith
    have : (1 + 2*r1 + 2*r2) * C ≤ x * C := by
      rw [xC]; simp only [r1, r2]; field_simp; linarith
    exact le_of_mul_le_mul_right this C0
  have hx2 : (N:ℝ) + 1 ≤ 2*(p+2:ℕ) → 1 + 2*(2*(p+2:ℕ) - (N:ℝ)) ≤ x := by
    intro h
    have hh : N + 1 ≤ 2*(p+2) := by exact_mod_cast h
    have s := sum_choose_ge N (p+2) hqN
    have s' : ((2*(p+2) - N : ℕ) : ℝ) * C ≤ ∑ i ∈ range (p+2), (N.choose i : ℝ) := by
      rw [hC]; exact_mod_cast s
    rw [Nat.cast_sub (by omega)] at s'
    have : (1 + 2*(2*(p+2:ℕ) - (N:ℝ))) * C ≤ x * C := by
      rw [xC]; push_cast at s' ⊢; nlinarith
    exact le_of_mul_le_mul_right this C0
  have hpar : (N:ℝ) + 1 ≤ 2*(p+2:ℕ) ∨ 2*(p+2:ℕ) ≤ (N:ℝ) := by
    rcases le_or_gt (N+1) (2*(p+2)) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast (show 2*(p+2) ≤ N by omega)
  obtain ⟨he, hx1⟩ := NG.x_lower N (p+2:ℕ) x y z r1 r2 Nr qr2 qrN hy hz hr1 hr2 hxr
  obtain ⟨b1, hxb, k1, k2, k3, k4⟩ := NG.scalar N (p+2:ℕ) x y z b Nr qr2 qrN hy hz he hx1 hx2 hpar hb
  -- kernel values
  have e2 : L 2 = 1 := by rw [eK 0 (by omega), KK_zero N _ hqN]
  have e3 : L 3 = y := by rw [eK 1 (by omega), KK_one N _ hqN (by omega)]
  have e4 : L 4 = z := eK 2 (by omega)
  have Zb : Zv N (p+2) ≤ b := max_le (max_le kb2 kb3) (le_max_right _ _)
  have hbL : ∀ j, 3 ≤ j → j < N+2 → |L j| ≤ b := by
    intro j hj1 hj2
    obtain ⟨l, rfl⟩ : ∃ l, j = l+2 := ⟨j-2, by omega⟩
    rw [eK l (by omega)]
    rcases (show l = 1 ∨ l = N-1 ∨ (2 ≤ l ∧ l + 2 ≤ N) by omega) with h | h | h
    · rw [h, KK_one N _ hqN (by omega)]; exact le_max_left _ _
    · rw [h, KK_refl_l N _ 1 (by omega), KK_one N _ hqN (by omega)]; exact le_max_left _ _
    · exact (envelope N (p+2) l (by omega) (by omega) (by omega) h.1 h.2).trans Zb
  have hLn : |L (N+2)| ≤ 1 := by
    have h0 := KK_refl_l N (p+2) 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h0
    rw [eK N le_rfl, h0, KK_zero N _ hqN, abs_one]
  have key := near_core (N+2) (by omega) L x y z b rfl e2 e3 e4 hbL hLn b1 hxb k1 k2 k3 k4 w hw.zero
    η1 η2 η3 η4 V H
  unfold Good
  have e2' : (lam (N+2) (p+2+1) 2 : ℝ) = C := by
    have := e2; simp only [hL] at this; field_simp at this; linarith
  have E : ∑ j ∈ range (N+2+1), (lam (N+2) (p+2+1) j : ℝ) * w j = C * ∑ j ∈ range (N+2+1), L j * w j := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; simp only [hL]; field_simp
  have R : C * (L 0 + 4*x + 6 + 4*y + z) = lam (N+2) (p+2+1) 0 + 4 * lam (N+2) (p+2+1) 1 +
      6 * lam (N+2) (p+2+1) 2 + 4 * lam (N+2) (p+2+1) 3 + lam (N+2) (p+2+1) 4 := by
    rw [e2', ← e3, ← e4]; simp only [hx, hL]; field_simp
  rw [E, ← R]
  exact mul_le_mul_of_nonneg_left key C0.le

end FangHuang
