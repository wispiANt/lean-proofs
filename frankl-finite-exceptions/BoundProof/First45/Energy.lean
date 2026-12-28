module

public import BoundProof.First45.Total

@[expose] public section

open Finset
namespace First45

theorem exp_chord' {L w : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Real.exp (L*w) ≤ 1 + w*(Real.exp L - 1) - L^2/2*(w*(1-w)) := by
  have e1 : ∀ x : ℝ, HasSum (fun k : ℕ => x^k/(k.factorial:ℝ)) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 := ((e1 L).mul_left w).add ((hasSum_ite_eq (0:ℕ) (1-w)).sub (hasSum_ite_eq (2:ℕ) (L^2/2*(w*(1-w)))))
  have h3 := hasSum_le (fun k => ?_) (e1 (L*w)) h2
  · linarith
  · rcases k with _ | _ | _ | k
    · simp
    · simp [mul_comm]
    · simp; ring_nf; rfl
    · simp only [show ¬ (k+1+1+1 = 0) by omega, show ¬ (k+1+1+1 = 2) by omega, if_false, sub_zero, add_zero]
      rw [← mul_div_assoc, mul_pow, mul_comm w]
      gcongr
      calc w^(k+1+1+1) = w^(k+2) * w := pow_succ _ _
        _ ≤ 1 * w := by gcongr; exact pow_le_one₀ h0 h1
        _ = w := one_mul _

theorem exp_chord {L w : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Real.exp (-(L*w)) ≤ 1 - w*(1 - Real.exp (-L)) - Real.exp (-L)*L^2/2*(w*(1-w)) := by
  have h := mul_le_mul_of_nonneg_left (exp_chord' hL (w := 1-w) (by linarith) (by linarith)) (Real.exp_pos (-L)).le
  rw [← Real.exp_add, show -L + L*(1-w) = -(L*w) by ring] at h
  refine h.trans (le_of_eq ?_)
  have : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1-w) * this

/-- the exponent of one cell is at most `η (|κ| - (A L² / 2) τ (1 - τ))` -/
theorem ph_le {Q c : ℕ} {η A E L κ τ : ℝ} (hη : 0 ≤ η) (hA : 0 < A) (hE : 0 < E) (hL : 0 < L) (hLd : L = Real.log (E/A))
    (hκ : κ = E - A - L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ph Q η A E L (τ - if Q ≤ c then 1 else 0) c ≤ η*|κ| - η*(A*L^2/2)*(τ*(1-τ)) := by
  have hEA : E = A*Real.exp L := by rw [hLd, Real.exp_log (by positivity)]; field_simp
  have hAE : E*Real.exp (-L) = A := by rw [hEA, mul_assoc, ← Real.exp_add]; simp
  have hab := abs_nonneg κ
  unfold ph mu
  by_cases hc : c < Q
  · rw [if_pos hc, if_neg (not_le.mpr hc), sub_zero]
    have h2 := mul_le_mul_of_nonneg_left (exp_chord hL.le h0 h1) hE.le
    have h3 : E*(Real.exp (-(L*τ)) - 1) + L*τ ≤ |κ| - A*L^2/2*(τ*(1-τ)) := by
      have h4 : -(κ*τ) ≤ |κ| := by
        have := neg_abs_le κ; nlinarith
      have e : E*(1 - τ*(1 - Real.exp (-L)) - Real.exp (-L)*L^2/2*(τ*(1-τ))) = E - τ*(E - A) - A*L^2/2*(τ*(1-τ)) := by
        linear_combination (τ - L^2/2*(τ*(1-τ))) * hAE
      rw [e] at h2; rw [hκ] at h4 ⊢; linarith
    have := mul_le_mul_of_nonneg_left h3 hη
    linarith
  · rw [if_neg hc, if_pos (not_lt.mp hc)]
    have h2 := mul_le_mul_of_nonneg_left (exp_chord' hL.le (w := 1-τ) (by linarith) (by linarith)) hA.le
    have h3 : A*(Real.exp (-(L*(τ-1))) - 1) + L*(τ-1) ≤ |κ| - A*L^2/2*(τ*(1-τ)) := by
      have h4 : κ*(1-τ) ≤ |κ| := by
        have := le_abs_self κ; nlinarith
      rw [show -(L*(τ-1)) = L*(1-τ) by ring]
      rw [hκ] at h4 ⊢
      have e : A*(1 + (1-τ)*(Real.exp L - 1) - L^2/2*((1-τ)*(1-(1-τ)))) = A + (1-τ)*(E - A) - A*L^2/2*(τ*(1-τ)) := by rw [hEA]; ring
      rw [e] at h2; linarith
    have := mul_le_mul_of_nonneg_left h3 hη
    linarith

variable {a B Y δ : ℝ} {I r t n N d J s Q : ℕ}

theorem model_lower (H : Rt0 a B Y δ I r t N d J) (hn : N + t = n) (hY : 0 ≤ Y) {L : ℝ} (hLd : L = Real.log (rE r N d J / rA r t J))
    (hL : 0 < L) {l₀ : ℕ} (hl : l₀ ≤ I) :
    Wt r t N d J * Real.exp (-(2*δ)) * ((1 - Real.exp (-(L*l₀)))/(1 - Real.exp (-L))) ≤ (model n d (N-r*J) J).card := by
  classical
  obtain ⟨r0, J0, e1, m0, e2, p0, e3, g0⟩ := H.facts
  have hJN : r*J ≤ N := (Nat.mul_le_mul_left r (by omega)).trans H.JN
  set P := N - r*J with hP
  have hJ1 := H.J1; have hJd := H.Jd
  have hnP : n - P = t + r*J := by omega
  have hrho : 0 < 1 - Real.exp (-L) := by
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hsub : (range l₀).biUnion (fun l => rk n d P (J-l)) ⊆ model n d P J := by
    intro X hX
    obtain ⟨l, hl, hX⟩ := mem_biUnion.mp hX
    obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
    exact mem_model.mpr ⟨x1, x2, by omega⟩
  have hdis : ((range l₀ : Finset ℕ) : Set ℕ).PairwiseDisjoint fun l => rk n d P (J-l) := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro X h1 h2
    have h1 := (mem_rk.mp h1).2.2; have h2 := (mem_rk.mp h2).2.2
    have hx := mem_range.mp (mem_coe.mp hx); have hy := mem_range.mp (mem_coe.mp hy)
    omega
  have h1 := card_le_card hsub
  rw [card_biUnion hdis] at h1
  have h1 := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h1
  refine le_trans ?_ h1
  have h2 : ∀ l ∈ range l₀, Wt r t N d J * Real.exp (-(2*δ)) * Real.exp (-L)^l ≤ ((rk n d P (J-l)).card : ℝ) := by
    intro l hl'
    have hl' := mem_range.mp hl'
    have hlI : (l:ℝ) ≤ I := by exact_mod_cast (by omega : l ≤ I)
    have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
    have hYr : 0 ≤ Y*r := by positivity
    obtain ⟨c1, c2, c3⟩ := H.inn (t+r*J) (J-l) (by rw [sub_self, abs_zero]; exact hYr) (by
      rw [Nat.cast_sub (by omega), sub_sub_cancel_left, abs_neg, abs_of_nonneg l0]; exact hlI)
    obtain ⟨d1, d2, d3⟩ := H.out P (d-J+l) (by rw [sub_self, abs_zero]; exact hYr) (by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg l0]; exact hlI)
    rw [Nat.cast_sub (by omega), sub_self, zero_mul, sub_zero, sub_sub_cancel_left] at c3
    rw [Nat.cast_add, sub_self, zero_mul, sub_zero, add_sub_cancel_left] at d3
    have hcard : (rk n d P (J-l)).card = (t+r*J).choose (J-l) * P.choose (d-J+l) := by
      have hd : d = (J-l) + (d-J+l) := by omega
      conv_lhs => rw [hd]
      rw [card_rk (by omega), hnP]
    rw [hcard]; push_cast
    rw [← exp_lc c2, ← exp_lc d2]
    unfold Wt
    rw [← hP, ← exp_lc c1, ← exp_lc d1, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have c4 := (abs_le.mp c3).1; have d4 := (abs_le.mp d3).1
    have hL' : L = Real.log ((t+r*J:ℕ)/J) - Real.log ((P:ℝ)/(d-J:ℕ)) := hLd.trans H.log_eq
    rw [hL']
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum h2)
  rw [← mul_sum, geom_sum_eq (by linarith), ← Real.exp_nat_mul, ← neg_div_neg_eq, neg_sub, neg_sub]
  congr 4; ring_nf

end First45
