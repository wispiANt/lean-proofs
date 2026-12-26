module

public import LST.RootStep

@[expose] public section

namespace LST
noncomputable section
variable {p z α : ℝ} {K s i : ℕ}

/-- Only the defining property of nonnegative square roots is needed. -/
structure Radicals where
  R : ℝ → ℝ
  nn : ∀ a, 0 ≤ R a
  sq : ∀ {a}, 0 ≤ a → (R a)^2 = a

namespace Radicals
variable (r : Radicals) {a b : ℝ}

theorem mono (ha : 0 ≤ a) (h : a ≤ b) : r.R a ≤ r.R b := by
  nlinarith [r.sq ha, r.sq (ha.trans h), r.nn a,r.nn b]

theorem mul (ha : 0 ≤ a) (hb : 0 ≤ b) : r.R (a*b) = r.R a * r.R b := by
  have e : (r.R (a*b))^2 = (r.R a*r.R b)^2 := by
    rw [mul_pow,r.sq ha,r.sq hb,r.sq (mul_nonneg ha hb)]
  nlinarith [r.nn (a*b),mul_nonneg (r.nn a) (r.nn b)]

theorem undo (ha : 0 ≤ a) : r.R (a^2) = a := by
  nlinarith [r.sq (sq_nonneg a),r.nn (a^2)]

theorem one : r.R 1 = 1 := by simpa using r.undo (by norm_num : (0:ℝ) ≤ 1)
end Radicals

namespace Bias
variable (h : Bias p z K s) (r : Radicals)
include h

theorem floor_root (i : ℕ) :
    Tseq p z K s 0 * z^i * r.R (Lseq z K s i) ≤
    r.R (Tseq p z K s 0 * Tseq p z K s i) := by
  have hz := h.zpos
  have ht := h.T_pos
  have hl := (h.L_bounds i).1
  have e := mul_le_mul_of_nonneg_left (h.T_ge i) ht.le
  rw [show Tseq p z K s 0 * (Tseq p z K s 0 * (z^2)^i * Lseq z K s i) =
    (Tseq p z K s 0 * z^i)^2 * Lseq z K s i by
      rw [mul_pow,← pow_mul,← pow_mul z i 2,mul_comm 2 i]; ring] at e
  have hh := r.mono (mul_nonneg (sq_nonneg _) hl) e
  rwa [r.mul (sq_nonneg _) hl,r.undo (by positivity)] at hh

theorem diff_root (i : ℕ) :
    r.R (Tseq p z K s 0 * Tseq p z K s i) -
      r.R (Tseq p z K s 0 * Tseq p z K s (i+1)) ≤
    (1+z)/2*(r.R (Qseq K i) - r.R (Qseq K (i+1))) := by
  have hz := h.zpos
  have ht := h.T_pos
  have hl := (h.L_bounds i).1
  have hc := h.cnonneg i
  have hb := (b_bounds K i).1
  have hb' : r.R (bRatio K i) ≤ 1 := (r.mono hb (b_bounds K i).2.le).trans_eq r.one
  rw [Qseq,r.mul (Q_bounds K i).1 hb]
  by_cases hi : i ≤ s
  · have he := h.floor_root r (i+1)
    rw [Lseq,r.mul hl hc] at he
    refine root_step hz ht (r.nn _) (r.mono hl (h.L_bounds i).2) (r.nn _) hb'
      (by rw [r.sq hc]; exact (h.c_le_b i).trans (b_bounds K i).2.le)
      (h.floor_root r i) he ?_ ?_
    · rw [r.sq (mul_nonneg ht.le (h.T_nn i)),r.sq (mul_nonneg ht.le (h.T_nn (i+1))),
        ← mul_sub,h.T_drop,r.sq hl,r.sq hc]
      ring
    · rw [r.sq hc]
      exact h.root_ratio hi (r.nn _) (r.nn _) (r.sq hb) (r.sq hc)
  · have he : Tseq p z K s i = Tseq p z K s (i+1) := by
      simp [Tseq,low,leftAtom,hi,not_le.mpr (by omega : s < i+1)]
    rw [he,sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_of_le_one_right (r.nn _) hb'))

theorem survival (i : ℕ) :
    r.R (Qseq K i) ≤ rho p z K s + r.R (Tseq p z K s 0 * Tseq p z K s i) := by
  have aux (j : ℕ) : Tseq p z K s 0 - r.R (Tseq p z K s 0 * Tseq p z K s j) ≤
      (1+z)/2*(1-r.R (Qseq K j)) := by
    induction j with
    | zero => rw [Qseq,r.one,← sq,r.undo h.T_pos.le]; simp
    | succ j ih => linarith only [ih,h.diff_root r j]
  have he := r.mono (Q_bounds K i).1 (Q_bounds K i).2
  rw [r.one] at he
  linarith only [aux i,h.T_zero,mul_nonneg (sub_nonneg.mpr h.zlt.le) (sub_nonneg.mpr he)]

include r
theorem linear_gap (hα : 0 < α) (i : ℕ) :
    0 ≤ linearGap (rho p z K s) α (Tseq p z K s i) (Qseq K i) := by
  have ht := h.T_pos
  have hρ := h.rhopos
  have hu := h.T_nn i
  let x := r.R (Tseq p z K s i)
  let y := r.R (Tseq p z K s 0)
  have hq := h.survival r i
  rw [r.mul ht.le hu, mul_comm (r.R _)] at hq
  have he := pow_le_pow_left₀ (r.nn _) hq 2
  rw [r.sq (Q_bounds K i).1] at he
  have hx : x^2 = Tseq p z K s i := r.sq hu
  have hy : y^2 = 1-rho p z K s := (r.sq ht.le).trans h.T_zero
  have id : linearGap (rho p z K s) α (Tseq p z K s i) (Qseq K i) =
      rho p z K s * (x-α*y)^2 + α*((rho p z K s + x*y)^2 - Qseq K i) := by
    unfold linearGap
    linear_combination -(rho p z K s + α*(1-rho p z K s))*hx -
      (rho p z K s*α^2+α*x^2)*hy
  rw [id]
  exact add_nonneg (mul_nonneg hρ.le (sq_nonneg _)) (mul_nonneg hα.le (sub_nonneg.mpr he))

theorem cost_knots (hα : 0 < α) (u : ℕ) :
    let g := localGap (rho p z K s) α (low p K s u / low p K s 0)
      (V p z K s u / low p K s 0) ((z^2)^u)
    0 ≤ g ∧ (g = 0 → α = 1) :=
  h.knots (h.linear_gap r hα) u
end Bias
end
end LST
